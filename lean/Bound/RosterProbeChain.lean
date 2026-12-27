import Bound.OnePair
import Bound.PairBorder
import Bound.GuardConditions

namespace Patrolling

open Set

private theorem three_time_intervals (s t u B D A : ℝ) (b0 : 0 ≤ B) (d0 : 0 ≤ D) (a0 : 0 ≤ A)
    (st : |s-t| ≤ B+D) (su : |s-u| ≤ B+A) (tu : |t-u| ≤ D+A) :
    ∃ r : ℝ, |r-s|≤B ∧ |r-t|≤D ∧ |r-u|≤A := by
  let z := max (max (s-B) (t-D)) (u-A)
  have ls : s-B≤z := (le_max_left ..).trans (le_max_left ..)
  have lt : t-D≤z := (le_max_right ..).trans (le_max_left ..)
  have lu : u-A≤z := le_max_right ..
  have hi (y : ℝ) (ys : s-B≤y) (yt : t-D≤y) (yu : u-A≤y) : z≤y := max_le (max_le ys yt) yu
  refine ⟨z,abs_le.mpr ⟨by linarith,?_⟩,abs_le.mpr ⟨by linarith,?_⟩,abs_le.mpr ⟨by linarith,?_⟩⟩
  all_goals rw [sub_le_iff_le_add]; apply hi <;>
    linarith [(abs_le.mp st).1,(abs_le.mp st).2,(abs_le.mp su).1,(abs_le.mp su).2,(abs_le.mp tu).1,(abs_le.mp tu).2]

def ChainConditions (U a b c d p B D A : ℝ) : Prop :=
  U<(2-p)*d ∨ U<(1+D)*d ∨ U<(1/2+B)*b+c/2 ∨ U<(1/2+D)*d+c/2 ∨
    U<(1/2+p)*b+(1/2+A)*a+c/2 ∨ U<(3/2-p)*d+(1/2+A)*a+c/2

def FinalChainConditions (U a b c d p B D A F G : ℝ) : Prop :=
  U<(1/2+F)*d ∨ U<(1/2+B)*b+(1/2+G)*c ∨ U<(1/2+D)*d+(1/2+G)*c ∨
    U<(1/2+p)*b+(1/2+A)*a+(1/2+G)*c ∨ U<(3/2-p)*d+(1/2+A)*a+(1/2+G)*c

private theorem close_to_sample (S : Schedule 4) (i : Fin 4) {t u x y r : ℝ}
    (first : S.pos i t=x) (last : S.pos i u=y) (near : |u-t|≤r) : y≤x+r*S.v i := by
  have H := (le_abs_self _).trans ((S.speed i u t).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg i)))
  rw [first,last] at H
  linarith only [H]

theorem final_roster_chain_conditions (S : Schedule 4) (h : Patrols S) (m g o f : Fin 4)
    (all : ∀ i, i=m ∨ i=g ∨ i=o ∨ i=f) (different : g≠f)
    (N U p B D A F G : ℝ) (n0 : 0≤N) (gain : U<S.L) (partition : (∑ i,S.v i)/2<S.L)
    (p0 : 0≤p) (p1 : p≤1) (b0 : 0≤B) (d0 : 0≤D) (a0 : 0≤A)
    (cross : 1≤B+D) (guard : p+1/2≤B+A) (shared : 3/2-p≤D+A)
    (f0 : 0≤F) (g0 : 0≤G) (early : 3/2-p≤F+G) (later : 1/2+D≤F+G)
    (left : ∀ i t, N≤t → S.pos i t=0 → i=g ∨ i=f)
    (right : ∀ i t, N≤t → S.pos i t=S.L → i=o ∨ i=f) :
    FinalChainConditions U (S.v m) (S.v g) (S.v o) (S.v f) p B D A F G := by
  let T := S.shift N
  have hp : Patrols T := h.shift n0
  have cover (i t) (hit : T.pos i t=0) (late : 0≤t) : T.pos g t=0 ∨ T.pos f t=0 := by
    rcases left i (t+N) (by linarith) hit with rfl | rfl <;> tauto
  have visits (i j : Fin 4) (ij : i≠j) (own : ∀ k t, 0≤t → T.pos k t=0 → T.pos i t=0 ∨ T.pos j t=0)
      (M : ℝ) : ∃ t, M≤t ∧ T.pos i t=0 := by
    by_contra! no
    apply lemmaA_of' three_agents_all T hp partition (max 0 M) (le_max_left ..) j
    intro k t ht hit
    exact (own k t ((le_max_left ..).trans ht) hit).resolve_left (no t ((le_max_right ..).trans ht))
  obtain ⟨s₀,sl,s0hit⟩ := visits g f different (fun i t ht hit => cover i t hit ht) (4+B+D+A+F+G)
  obtain ⟨t₀,st₀,t0hit⟩ := visits f g different.symm (fun i t ht hit => (cover i t hit ht).symm) s₀
  obtain ⟨j,hjf,root⟩ :=
    root_to_set T hp g (fun j => j=f) different s₀ (by linarith) s0hit
      ⟨f,t₀,rfl,st₀,t0hit⟩ (fun i t ht hit =>
        (cover i t hit (by linarith)).imp_right (fun e => ⟨f,rfl,e⟩))
  change j=f at hjf
  subst j
  obtain ⟨_,s,t,stime,st,lag,atS,atT,_⟩ := root
  by_contra! fail
  simp only [FinalChainConditions,not_or,not_lt] at fail
  obtain ⟨u1,u2,u3,u4,u5⟩ := fail
  let X := max ((1/2+p)*S.v g) ((3/2-p)*S.v f)
  let Y := max (max ((1/2+B)*S.v g) ((1/2+D)*S.v f)) (X+(1/2+A)*S.v m)
  have CX : X+((1/2+A)*S.v m)+(1/2+G)*S.v o≤U := by dsimp [X]; rw [max_def]; split_ifs <;> linarith
  have CY : Y+(1/2+G)*S.v o≤U := by dsimp [Y]; rw [max_def,max_def]; split_ifs <;> linarith
  have xy : X≤Y := le_trans (by nlinarith only [mul_nonneg (by linarith : 0≤1/2+A) (S.v_nonneg m)] : X≤X+(1/2+A)*S.v m) (le_max_right ..)
  let ε := (S.L-U)/4
  have ep : 0<ε := by dsimp [ε]; linarith
  have x0 : 0≤X := (mul_nonneg (by linarith) (S.v_nonneg g)).trans (le_max_left ..)
  have extra := mul_nonneg (show 0≤1/2+G by linarith) (S.v_nonneg o)
  have yL : Y+2*ε≤S.L := by dsimp [ε]; linarith [S.v_nonneg o]
  let r := s+p*(t-s)
  have ps : |r-s|≤p := by
    dsimp [r]; rw [add_sub_cancel_left,abs_mul,abs_of_nonneg p0,abs_of_nonneg (sub_nonneg.mpr st)]
    nlinarith only [mul_nonneg p0 (show 0≤1-(t-s) by linarith)]
  have pt : |r-t|≤1-p := by
    rw [show r-t= -(1-p)*(t-s) by dsimp [r]; ring,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr p1),abs_of_nonneg (sub_nonneg.mpr st)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr p1) (show 0≤1-(t-s) by linarith)]
  have atRight (u : ℝ) (late : 1≤u) :
      ∃ j : Fin 4, (j=o ∨ j=f) ∧ ∃ w, |w-u|≤1/2 ∧ T.pos j w=T.L := by
    obtain ⟨j,w,hw,eq⟩ := hp T.L ⟨T.L_nonneg f,le_rfl⟩ (u+1/2) (by linarith)
    exact ⟨j,right j (w+N) (by linarith [hw.1]) eq,w,abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩,eq⟩
  have last (x u : ℝ) (al : |u-t|≤F+G) (late : 1+G≤u) (atX : T.pos o u=x)
      (small : x+(1/2+G)*S.v o<S.L) : False := by
    obtain ⟨z,zt,zu,_⟩ := three_time_intervals t u u F G G f0 g0 g0 (by rwa [abs_sub_comm])
      (by rwa [abs_sub_comm]) (by rw [sub_self,abs_zero]; linarith)
    obtain ⟨j,who,w,win,e⟩ := atRight z (by linarith [(abs_le.mp zu).1])
    rcases who with e0 | e0
    · subst j
      have H := close_to_sample T o atX e ((abs_sub_le w z u).trans (add_le_add win zu))
      change S.L≤x+(1/2+G)*S.v o at H; linarith
    · subst j
      have H := close_to_sample T f atT e ((abs_sub_le w z t).trans (add_le_add win zt))
      change S.L≤0+(1/2+F)*S.v f at H; linarith
  obtain ⟨i,u,hu,hit⟩ := hp (X+ε) ⟨by linarith,by change _≤S.L; linarith⟩ (r+1/2)
    (by linarith [(abs_le.mp ps).1])
  have ur : |u-r|≤1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have us := (abs_sub_le u r s).trans (add_le_add ur ps)
  have ut := (abs_sub_le u r t).trans (add_le_add ur pt)
  have who : i=m ∨ i=o := by
    rcases all i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have H := close_to_sample T i atS hit us
      change X+ε≤0+(1/2+p)*S.v i at H
      linarith [show (1/2+p)*S.v i≤X from le_max_left ..]
    · exact Or.inr rfl
    · have H := close_to_sample T i atT hit ut
      change X+ε≤0+(1/2+(1-p))*S.v i at H
      linarith [show (3/2-p)*S.v i≤X from le_max_right ..]
  rcases who with rfl | rfl
  · obtain ⟨z,zs,zt,zu⟩ := three_time_intervals s t u B D A b0 d0 a0
      (by rw [abs_of_nonpos (sub_nonpos.mpr st)]; linarith)
      (by rw [abs_sub_comm]; linarith) (by rw [abs_sub_comm]; linarith)
    obtain ⟨k,w,hw,eq⟩ := hp (Y+2*ε) ⟨by linarith, yL⟩ (z+1/2)
      (by linarith [(abs_le.mp zs).1])
    have wz : |w-z|≤1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    have onlyO : k=o := by
      rcases all k with rfl | rfl | e | rfl
      · have dist := (abs_sub_le w z u).trans (add_le_add wz zu)
        have H := close_to_sample T k hit eq dist
        change Y+2*ε≤X+ε+(1/2+A)*S.v k at H
        linarith [show X+(1/2+A)*S.v k≤Y from le_max_right ..]
      · have H := close_to_sample T k atS eq ((abs_sub_le w z s).trans (add_le_add wz zs))
        change Y+2*ε≤0+(1/2+B)*S.v k at H
        linarith [show (1/2+B)*S.v k≤Y from (le_max_left ..).trans (le_max_left ..)]
      · exact e
      · have H := close_to_sample T k atT eq ((abs_sub_le w z t).trans (add_le_add wz zt))
        change Y+2*ε≤0+(1/2+D)*S.v k at H
        linarith [show (1/2+D)*S.v k≤Y from (le_max_right ..).trans (le_max_left ..)]
    subst k
    exact last _ w (((abs_sub_le w z t).trans (add_le_add wz zt)).trans later)
      (by linarith [(abs_le.mp zs).1,(abs_le.mp wz).1]) eq (by dsimp [ε]; linarith)
  · exact last _ u (by linarith only [ut,early]) (by linarith [(abs_le.mp us).1]) hit (by dsimp [ε]; linarith)

theorem roster_chain_conditions (S : Schedule 4) (h : Patrols S) (m g o f : Fin 4)
    (all : ∀ i, i=m ∨ i=g ∨ i=o ∨ i=f) (different : g≠f)
    (N U p B D A : ℝ) (n0 : 0≤N) (gain : U<S.L) (partition : (∑ i,S.v i)/2<S.L)
    (p0 : 0≤p) (p1 : p≤1) (b0 : 0≤B) (d0 : 0≤D) (a0 : 0≤A)
    (cross : 1≤B+D) (guard : p+1/2≤B+A) (shared : 3/2-p≤D+A)
    (left : ∀ i t, N≤t → S.pos i t=0 → i=g ∨ i=f)
    (right : ∀ i t, N≤t → S.pos i t=S.L → i=o ∨ i=f) :
    ChainConditions U (S.v m) (S.v g) (S.v o) (S.v f) p B D A := by
  let F := max (3/2-p) (1/2+D)
  have f0 : 0≤F := (by linarith : 0≤1/2+D).trans (le_max_right ..)
  have cap := final_roster_chain_conditions S h m g o f all different N U p B D A F 0 n0 gain partition
    p0 p1 b0 d0 a0 cross guard shared f0 le_rfl (by rw [add_zero]; exact le_max_left ..)
    (by rw [add_zero]; exact le_max_right ..) left right
  unfold ChainConditions
  rcases cap with first | second | third | fourth | fifth
  · dsimp [F] at first; rw [max_def] at first; split_ifs at first
    · exact Or.inr (Or.inl (by linarith only [first]))
    · exact Or.inl (by linarith only [first])
  · exact Or.inr (Or.inr (Or.inl (by linarith only [second])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [third]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [fourth])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [fifth])))))

end Patrolling
