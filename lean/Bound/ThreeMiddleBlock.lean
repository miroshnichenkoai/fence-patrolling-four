import Bound.ThreeFiniteArrival
import Bound.FiniteClock
import Bound.TimeReverse

namespace Patrolling

open Set

private theorem third_at_opposite (S : Schedule 3) {H : ℝ} (h : PatrolsThroughClosed S H)
    (P Q R : Fin 3) (pq : P≠Q) (pr : P≠R) (qr : Q≠R) (hr : 0 < S.v R) (order : S.v R ≤ S.v P)
    (wide : (S.v P+S.v R)/2 < S.L) (A B s t : ℝ) (start : 0 ≤ A) (stop : B ≤ H)
    (hs : s ∈ Icc (A+1/2) (B-1/2)) (ht : t ∈ Icc (A+1/2) (B-1/2)) (near : |s-t| ≤ 1)
    (hp : S.pos P s=0) (hR : S.pos R t=0) : ∃ w ∈ Icc A B, S.pos Q w=S.L := by
  let d := (S.v P+S.v R)/(2*S.v P)
  have vp := hr.trans_le order
  have hd : d*(2*S.v P)=S.v P+S.v R := by dsimp [d]; field_simp
  have dlo : 1/2 ≤ d := by dsimp [d]; apply (le_div_iff₀ (by linarith)).2; linarith
  have dhi : d ≤ 1 := by dsimp [d]; apply (div_le_iff₀ (by linarith)).2; linarith
  let c := if s ≤ t then min t (s+d-1/2) else max t (s-d+1/2)
  have limits : A+1/2 ≤ c ∧ c ≤ B-1/2 ∧ |c-s| ≤ d-1/2 ∧ |c-t| ≤ 3/2-d := by
    obtain ⟨mn,mx⟩ := abs_le.mp near
    simp only [c, min_def, max_def, abs_le]
    split_ifs <;> refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hs.1,hs.2,ht.1,ht.2]
  obtain ⟨i,w,hw,hit⟩ := h S.L ⟨S.L_nonneg Q,le_rfl⟩ (c+1/2) ⟨by linarith [limits.1],by linarith [limits.2.1]⟩
  have wc : |w-c| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have ws : |w-s| ≤ d := by linarith [abs_sub_le w c s,limits.2.2.1]
  have wt : |w-t| ≤ 2-d := by linarith [abs_sub_le w c t,limits.2.2.2]
  have p : i≠P := by
    rintro rfl
    have mv := (S.speed i w s).trans (mul_le_mul_of_nonneg_left ws vp.le)
    rw [hit,hp,sub_zero,abs_of_nonneg (S.L_nonneg Q)] at mv
    nlinarith only [mv,wide,hd]
  have r : i≠R := by
    rintro rfl
    have mv := (S.speed i w t).trans (mul_le_mul_of_nonneg_left wt hr.le)
    rw [hit,hR,sub_zero,abs_of_nonneg (S.L_nonneg Q)] at mv
    have prod := mul_le_mul_of_nonneg_left mv vp.le
    have eq : S.v P*(S.v i*(2-d))=2*S.v P*S.v i-(S.v i/2)*(d*(2*S.v P)) := by ring
    rw [eq,hd] at prod
    nlinarith only [prod,sq_nonneg (S.v P-S.v i),mul_lt_mul_of_pos_left wide vp]
  exact ⟨w,⟨by linarith [hw.1,limits.1],by linarith [hw.2,limits.2.1]⟩,
    fin3_third P R Q pr pq.symm qr i p r ▸ hit⟩

private theorem keeper_without_middle (S : Schedule 3) {H : ℝ} (h : PatrolsThroughClosed S H)
    (P Q R : Fin 3) (pq : P≠Q) (pr : P≠R) (qr : Q≠R) (vr : 0 < S.v R) (order : S.v R ≤ S.v P)
    (wide : (S.v P+S.v R)/2 < S.L) (A : ℝ) (start : 0 ≤ A) (stop : A+7/2 ≤ H)
    (absent : ∀ t ∈ Icc A (A+7/2), S.pos Q t ≠ 0 ∧ S.pos Q t ≠ S.L) :
    ∃ i, i≠Q ∧ (∃ u ∈ Icc (A+1) (A+5/2), S.pos i u=0) ∧ ∀ t ∈ Icc (A+1) (A+5/2), S.pos i t ≤ S.v i/2 := by
  let I := Icc (A+1/2) (A+3)
  have extend {t : ℝ} (ht : t ∈ I) : t ∈ Icc A (A+7/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have noPair (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) (near : |s-t| ≤ 1) (p : S.pos P s=0) (r : S.pos R t=0) : False := by
    obtain ⟨u,hu,hit⟩ := third_at_opposite S h P Q R pq pr qr vr order wide A (A+7/2) s t start stop
      ⟨hs.1,by linarith [hs.2]⟩ ⟨ht.1,by linarith [ht.2]⟩ near p r
    exact (absent u hu).2 hit
  have same (i j : Fin 3) (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) (st : s ≤ t)
      (is0 : S.pos i s=0) (jt : S.pos j t=0) : i=j := by
    by_contra diff
    obtain ⟨k,u,v,kj,su,uv,close,vt,ku,jv,_⟩ := finite_arrival_between S h 0 ⟨le_rfl,S.L_nonneg Q⟩ j i diff s t
      (by linarith [hs.1]) st (by linarith [ht.2]) is0 jt
    have hu : u ∈ I := ⟨hs.1.trans su,uv.trans (vt.trans ht.2)⟩
    have hv : v ∈ I := ⟨hu.1.trans uv,vt.trans ht.2⟩
    have kq : k≠Q := fun eq => (absent u (extend hu)).1 (eq ▸ ku)
    have jq : j≠Q := fun eq => (absent v (extend hv)).1 (eq ▸ jv)
    by_cases kp : k=P
    · have jr := fin3_third P Q R pq pr.symm qr.symm j (fun eq => kj (kp.trans eq.symm)) jq
      exact noPair u v hu hv (abs_le.mpr ⟨by linarith,by linarith⟩) (kp ▸ ku) (jr ▸ jv)
    · have kr := fin3_third P Q R pq pr.symm qr.symm k kp kq
      have jp := fin3_third R Q P qr.symm pr pq j (fun eq => kj (kr.trans eq.symm)) jq
      exact noPair v u hv hu (abs_le.mpr ⟨by linarith,by linarith⟩) (jp ▸ jv) (kr ▸ ku)
  obtain ⟨i,s,hs,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg Q⟩ (A+2) ⟨by linarith,by linarith⟩
  have si : s ∈ I := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine ⟨i,fun eq => (absent s (extend si)).1 (eq ▸ hit),⟨s,⟨by linarith [hs.1],by linarith [hs.2]⟩,hit⟩,?_⟩
  intro t ht
  obtain ⟨j,u,hu,ju⟩ := h 0 ⟨le_rfl,S.L_nonneg Q⟩ (t+1/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ui : u ∈ I := ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  have eq : j=i := (le_total u s).elim (fun le => same j i u s ui si le ju hit)
    (fun le => (same i j s u si ui le hit ju).symm)
  subst j
  have du : |t-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have mv := (S.speed i t u).trans (mul_le_mul_of_nonneg_left du (S.v_nonneg i))
  rw [ju,sub_zero,abs_of_nonneg (S.inside i t).1] at mv
  linarith

theorem three_middle_visits_seven_halves (S : Schedule 3) {H : ℝ} (h : PatrolsThroughClosed S H)
    (P Q R : Fin 3) (pq : P≠Q) (pr : P≠R) (qr : Q≠R) (vr : 0 < S.v R) (order : S.v R ≤ S.v P)
    (gain : (∑ i,S.v i)/2 < S.L) (A : ℝ) (start : 0 ≤ A) (stop : A+7/2 ≤ H) :
    ∃ x t : ℝ, (x=0 ∨ x=S.L) ∧ t ∈ Icc A (A+7/2) ∧ S.pos Q t=x := by
  by_contra no
  have miss (t : ℝ) (ht : t ∈ Icc A (A+7/2)) : S.pos Q t≠0 ∧ S.pos Q t≠S.L :=
    ⟨fun hit => no ⟨0,t,Or.inl rfl,ht,hit⟩,fun hit => no ⟨S.L,t,Or.inr rfl,ht,hit⟩⟩
  have wide : (S.v P+S.v R)/2 < S.L := by rw [sum3 S.v P Q R pq pr qr] at gain; linarith [S.v_nonneg Q]
  obtain ⟨i,iq,⟨u,hu,hit⟩,lo⟩ := keeper_without_middle S h P Q R pq pr qr vr order wide A start stop miss
  obtain ⟨j,jq,_,hi⟩ := keeper_without_middle S.reflect h.reflect P Q R pq pr qr vr order wide A start stop (by
    intro t ht
    change S.L-S.pos Q t≠0 ∧ S.L-S.pos Q t≠S.L
    exact ⟨fun eq => (miss t ht).2 (by linarith),fun eq => (miss t ht).1 (by linarith)⟩)
  have right (t : ℝ) (ht : t ∈ Icc (A+1) (A+5/2)) : S.L-S.v j/2 ≤ S.pos j t := by
    have H := hi t ht
    change S.L-S.pos j t ≤ S.v j/2 at H
    linarith
  by_cases same : i=j
  · subst j
    have bound := right u hu
    rw [hit] at bound
    linarith [Finset.single_le_sum (s := Finset.univ) (f := S.v) (fun k _ => S.v_nonneg k) (Finset.mem_univ i)]
  · have total := sum3 S.v i j Q same iq jq
    let ε := (S.L-(∑ k,S.v k)/2)/4
    let x := S.v i/2+ε
    let y := S.L-S.v j/2-ε
    have pos : 0 < ε := by dsimp [ε]; linarith
    have large : S.v Q/2 < y-x := by dsimp [x,y,ε]; linarith
    have force (p : ℝ) (left : x ≤ p) (upper : p ≤ y) (T : ℝ) (hT : T ∈ Icc ((A+1)+1) (A+5/2)) :
        ∃ u ∈ Icc (T-1) T, S.pos Q u=p := by
      obtain ⟨k,u,hu,hit⟩ := h p ⟨by dsimp [x] at left; linarith [S.v_nonneg i],
        by dsimp [y] at upper; linarith [S.v_nonneg j]⟩ T ⟨by linarith [hT.1],by linarith [hT.2]⟩
      have iu : u ∈ Icc (A+1) (A+5/2) := ⟨by linarith [hu.1,hT.1],hu.2.trans hT.2⟩
      have ki : k≠i := by rintro rfl; dsimp [x] at left; linarith [lo u iu]
      have kj : k≠j := by rintro rfl; dsimp [y] at upper; linarith [right u iu]
      exact ⟨u,hu,fin3_third i j Q same iq.symm jq.symm k ki kj ▸ hit⟩
    have xy : x ≤ y := by linarith [S.v_nonneg Q]
    have bound := one_agent_finite_span_closed (S.pos Q) (S.v Q) (S.v_nonneg Q) (fun s t => S.speed Q t s)
      (A+1) (A+5/2) x y (by linarith) large (fun T ht => ⟨force x le_rfl xy T ht,force y xy le_rfl T ht⟩)
    nlinarith only [bound,large]

theorem PatrolsThroughClosed.reverse_block {k : ℕ} {S : Schedule k} {H : ℝ} (h : PatrolsThroughClosed S H) :
    PatrolsThroughClosed (S.shift H).reverseTime H := by
  intro x hx z hz
  obtain ⟨i,u,hu,hit⟩ := h x hx (H-z+1) ⟨by linarith [hz.2],by linarith [hz.1]⟩
  refine ⟨i,H-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
  change S.pos i (-(H-u)+H)=x
  rwa [show -(H-u)+H=u by ring]

end Patrolling
