import Bound.ThreeMiddleBlock

namespace Patrolling

theorem three_agents_through_thirteen_closed (S : Schedule 3) (h : PatrolsThroughClosed S 13) :
    S.L ≤ (∑ i,S.v i)/2 := by
  by_contra! hgain
  obtain ⟨P,Q,R,hPQ,hPR,hQR,rq,qp⟩ := sort3 S.v
  rw [sum3 S.v P Q R hPQ hPR hQR] at hgain
  let e := (2*S.L-(S.v P+S.v Q+S.v R))/6
  have he : 0 < e := by dsimp [e]; linarith
  let v (i : Fin 3) := S.v i + if i=P then 3*e else e
  have raises (i : Fin 3) : S.v i < v i := by dsimp [v]; split_ifs <;> linarith
  let T : Schedule 3 := { S with
    v := v
    speed := fun i s t => (S.speed i s t).trans (mul_le_mul_of_nonneg_right (raises i).le (abs_nonneg _)) }
  have hT : PatrolsThroughClosed T 13 := h
  have hv (i : Fin 3) : 0 < T.v i := (S.v_nonneg i).trans_lt (raises i)
  have f : T.v P=S.v P+3*e := by simp [T,v]
  have m : T.v Q=S.v Q+e := by simp [T,v,hPQ.symm]
  have r : T.v R=S.v R+e := by simp [T,v,hPR.symm]
  have hRQ : T.v R ≤ T.v Q := by linarith
  have hQP : T.v Q ≤ T.v P := by linarith
  have len : T.L=S.L := rfl
  have hb : (T.v P+T.v Q+T.v R)/2 < T.L := by dsimp [e] at f m r; linarith
  have speedup : 4*T.L < 5*T.v P+T.v R := by dsimp [e] at f r; linarith
  have hr : T.L/(T.v P+T.v Q+T.v R) ≤ 2/3 := by
    apply (div_le_iff₀ (by linarith [hv P,hv Q,hv R])).2
    dsimp [e] at f m r; linarith [S.v_nonneg P,S.v_nonneg Q,S.v_nonneg R]
  let q := (T.v P+T.v R)/(2*T.v P)
  have qeq : q*(2*T.v P)=T.v P+T.v R := by exact div_mul_cancel₀ _ (by linarith [hv P])
  have qlo : 1/2 ≤ q := by dsimp [q]; apply (le_div_iff₀ (by linarith [hv P])).2; linarith [hv R]
  have qhi : q ≤ 1 := by dsimp [q]; apply (div_le_iff₀ (by linarith [hv P])).2; linarith
  let D := 5-q
  let A := (13-D)/2
  have width : 4 ≤ D := by dsimp [D]; linarith
  have sym : A+D=13-A := by dsimp [A]; ring
  have margin : 3+T.L/T.v P < A := by
    suffices ratio : T.L/T.v P < A-3 by linarith
    apply (div_lt_iff₀ (hv P)).2
    dsimp [A,D]; nlinarith only [qeq,speedup]
  have lim : A ≤ 9/2 := by dsimp [A,D]; linarith
  have ample : 4 ≤ A := by dsimp [A,D]; linarith
  let δ := (A-3-T.L/T.v P)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have early : 3+T.L/T.v P ≤ A-δ := by dsimp [δ]; linarith
  have forward (U : Schedule 3) (hA : PatrolsThroughClosed U 13) (len : U.L=T.L) (vel : U.v=T.v)
      (x s t : ℝ) (i : Fin 3) (iq : i≠Q) (hx : x=0 ∨ x=T.L) (hs : A ≤ s) (st : s ≤ t)
      (hend : t ≤ 13-A) (hit : U.pos i s=x) (last : U.pos Q t=x) : False := by
    have inside : x ∈ Set.Icc 0 U.L := by rw [len]; rcases hx with rfl | rfl <;> simp [T.L_nonneg P]
    obtain ⟨j,u,w,jq,su,uw,close,wt,ju,qw,_⟩ := finite_arrival_between U hA x inside Q i iq s t
      (by linarith) st (by linarith) hit last
    let V := U.shift δ
    have hD : PatrolsThrough V (13-δ) := hA.shift_strict hδ
    have ju' : V.pos j (u-δ)=x := by change U.pos j (u-δ+δ)=x; rwa [sub_add_cancel]
    have qw' : V.pos Q (w-δ)=x := by change U.pos Q (w-δ+δ)=x; rwa [sub_add_cancel]
    have vD : V.v=T.v := vel
    have lD : V.L=T.L := len
    refine three_agents_fast_or_slow_root_through_precise V hD (vD ▸ hv) P Q R hPQ hPR hQR
      (vD ▸ hRQ) (vD ▸ hQP) (by rwa [vD,lD]) x (u-δ) (w-δ) (by rwa [lD])
      (by rw [lD,vD]; linarith) (by rw [lD,vD]; linarith) (by rw [lD,vD]; linarith)
      (by linarith) (by linarith) ?_ qw'
    by_cases jp : j=P
    · exact Or.inl (jp ▸ ju')
    · exact Or.inr (fin3_third P Q R hPQ hPR.symm hQR.symm j jp jq ▸ ju')
  have gt : (∑ i,T.v i)/2 < T.L := by rwa [sum3 T.v P Q R hPQ hPR hQR]
  obtain ⟨x,t,hx,ht,qhit⟩ := three_middle_visits_seven_halves T hT P Q R hPQ hPR hQR (hv R)
    (hRQ.trans hQP) gt A (by linarith) (by linarith)
  have largest (j : Fin 3) : T.v j ≤ T.v P := by
    by_cases jp : j=P
    · exact jp ▸ le_rfl
    by_cases jq : j=Q
    · exact jq ▸ hQP
    exact fin3_third P Q R hPQ hPR.symm hQR.symm j jp jq ▸ hRQ.trans hQP
  have rem := Fin.sum_univ_succAbove T.v Q
  rw [Fin.sum_univ_two,sum3 T.v P Q R hPQ hPR hQR] at rem
  have cost : max (T.v (Q.succAbove 0)) (T.v (Q.succAbove 1))*(5-D) ≤
      (T.v (Q.succAbove 0)+T.v (Q.succAbove 1))/2 := by
    have low : 0 ≤ q := by linarith
    rw [show 5-D=q by dsimp [D]; ring]
    have bound := mul_le_mul_of_nonneg_right (max_le (largest (Q.succAbove 0)) (largest (Q.succAbove 1))) low
    nlinarith only [bound,qeq,rem]
  have both : ∃ i, i≠Q ∧ ∃ s ∈ Set.Icc A (A+D), T.pos i s=x := by
    rcases hx with left | right
    · rw [left]; exact other_end_visitor_of_pair_budget T hT gt A D (by linarith) (by linarith) Q (by linarith) cost
    · obtain ⟨i,iq,s,hs,eq⟩ := other_end_visitor_of_pair_budget T.reflect hT.reflect gt A D
        (by linarith) (by linarith) Q (by linarith) cost
      exact ⟨i,iq,s,hs,by change T.L-T.pos i s=0 at eq; rw [right]; linarith⟩
  obtain ⟨i,iq,s,hs,hit⟩ := both
  rcases le_total s t with st | ts
  · exact forward T hT rfl rfl x s t i iq hx hs.1 st (by linarith [ht.2]) hit qhit
  · apply forward (T.shift 13).reverseTime hT.reverse_block rfl rfl x (13-s) (13-t) i iq hx
      (by linarith [hs.2]) (by linarith) (by linarith [ht.1])
    · change T.pos i (-(13-s)+13)=x; rwa [show -(13-s)+13=s by ring]
    · change T.pos Q (-(13-t)+13)=x; rwa [show -(13-t)+13=t by ring]

theorem three_agents_through_thirteen (S : Schedule 3) (h : PatrolsThrough S 13) : S.L ≤ (∑ i,S.v i)/2 :=
  three_agents_through_thirteen_closed S h.closed

end Patrolling
