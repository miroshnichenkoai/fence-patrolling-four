import Bound.ThreeFiniteArrival

namespace Patrolling

open Set

theorem unique_window_owner {k : ℕ} (S : Schedule k) {H : ℝ} (h : PatrolsThroughClosed S H)
    (I J : Fin k) (diff : I≠J)
    (b d T R x y : ℝ) (early : 3/2-R ≤ T) (late : T+(3/2-R) ≤ H)
    (vb : S.v I=b) (vd : S.v J=d) (rn : 0 ≤ R) (rh : R ≤ 1/2)
    (xb : b*(3/2-R) < |x-y|) (yd : d*(1/2+R) < |x-y|)
    (hx : x∈Icc 0 S.L) (hy : y∈Icc 0 S.L)
    (exclusive : ∀ i w, |w-T| ≤ 3/2-R → S.pos i w=x ∨ S.pos i w=y → i=I ∨ i=J) :
    ∃ i : Fin k, (i=I ∨ i=J) ∧ (∃ t, |t-T| ≤ 1/2 ∧ S.pos i t=x) ∧
      ∀ w, |w-T| ≤ 1/2 → |S.pos i w-x| ≤ S.v i/2 := by
  have clash (u v : ℝ) (hu : |u-T| ≤ 1) (hv : |v-T| ≤ 1) (near : |u-v| ≤ 1)
      (one : S.pos I u=x) (two : S.pos J v=x) : False := by
    let r := max (T-(1-R)) (max (u-(1-R)) (v-R))
    have times : |r-T| ≤ 1-R ∧ |r-u| ≤ 1-R ∧ |r-v| ≤ R := by
      rw [abs_le] at hu hv near
      dsimp [r]; simp only [abs_le,max_def]
      split_ifs <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    obtain ⟨i,t,ht,hit⟩ := h y hy (r+1/2) ⟨by linarith [(abs_le.mp times.1).1],by linarith [(abs_le.mp times.1).2]⟩
    have tr : |t-r| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have test := exclusive i t (by linarith only [tr,times.1,abs_sub_le t r T]) (Or.inr hit)
    rcases test with eq | eq <;> subst i
    · have move := (S.speed I t u).trans (mul_le_mul_of_nonneg_left
        (show |t-u| ≤ 3/2-R by linarith only [tr,times.2.1,abs_sub_le t r u]) (S.v_nonneg I))
      rw [hit,one,vb,abs_sub_comm] at move; linarith only [move,xb]
    · have move := (S.speed J t v).trans (mul_le_mul_of_nonneg_left
        (show |t-v| ≤ 1/2+R by linarith only [tr,times.2.2,abs_sub_le t r v]) (S.v_nonneg J))
      rw [hit,two,vd,abs_sub_comm] at move; linarith only [move,yd]
  have same (u v : ℝ) (hu : |u-T| ≤ 1) (hv : |v-T| ≤ 1)
      (one : S.pos I u=x) (two : S.pos J v=x) : False := by
    rw [abs_le] at hu hv
    rcases le_total u v with uv | vu
    · obtain ⟨j,s,t,ne,us,st,close,tv,z,e,_⟩ := finite_arrival_between S h x hx J I diff u v
        (by linarith [hu.1]) uv (by linarith [hv.2]) one two
      have near : |s-T| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hv.2]⟩
      have id := (exclusive j s (by linarith) (Or.inl z)).resolve_right ne
      subst j
      exact clash s t near (abs_le.mpr ⟨by linarith [hu.1],by linarith [hv.2]⟩)
        (abs_le.mpr ⟨by linarith,by linarith⟩) z e
    · obtain ⟨j,s,t,ne,vs,st,close,tu,z,e,_⟩ := finite_arrival_between S h x hx I J diff.symm v u
        (by linarith [hv.1]) vu (by linarith [hu.2]) two one
      have near : |s-T| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1],by linarith [hu.2]⟩
      have id := (exclusive j s (by linarith) (Or.inl z)).resolve_left ne
      subst j
      exact clash t s (abs_le.mpr ⟨by linarith [hv.1],by linarith [hu.2]⟩)
        near (abs_le.mpr ⟨by linarith,by linarith⟩) e z
  obtain ⟨i,u,hu,hit⟩ := h x hx (T+1/2) ⟨by linarith,by linarith⟩
  have ut : |u-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have who := exclusive i u (by linarith) (Or.inl hit)
  refine ⟨i,who,⟨u,ut,hit⟩,?_⟩
  intro w hw
  obtain ⟨j,v,hv,eq⟩ := h x hx (w+1/2) ⟨by linarith [(abs_le.mp hw).1],by linarith [(abs_le.mp hw).2]⟩
  have wv : |w-v| ≤ 1/2 := abs_le.mpr ⟨by linarith [hv.2],by linarith [hv.1]⟩
  have vt : |v-T| ≤ 1 := by linarith only [wv,hw,abs_sub_le v w T,abs_sub_comm w v]
  have other := exclusive j v (by linarith) (Or.inl eq)
  have id : i=j := by
    rcases who with e1 | e1 <;> rcases other with e2 | e2 <;> subst i <;> subst j
    · rfl
    · exact (same u v (by linarith) vt hit eq).elim
    · exact (same v u vt (by linarith) eq hit).elim
    · rfl
  subst j
  have bound := (S.speed i w v).trans (mul_le_mul_of_nonneg_left wv (S.v_nonneg i))
  rwa [eq,mul_one_div] at bound

theorem two_agent_strip {k : ℕ} (S : Schedule k) {H : ℝ} (h : PatrolsThroughClosed S H)
    (I J : Fin k) (diff : I≠J) (b d T R x y : ℝ)
    (early : 3/2-R ≤ T) (late : T+(3/2-R) ≤ H)
    (vb : S.v I=b) (vd : S.v J=d) (rn : 0 ≤ R) (rh : R ≤ 1/2)
    (xn : 0 ≤ x) (yl : y ≤ S.L)
    (exclusive : ∀ i w, |w-T| ≤ 3/2-R → S.pos i w∈Icc x y → i=I ∨ i=J) :
    y-x ≤ max ((b+d)/2) (max (b*(3/2-R)) (d*(1/2+R))) := by
  by_contra! extra
  simp only [max_lt_iff] at extra
  obtain ⟨wide,lo,hi⟩ := extra
  have bn : 0 ≤ b := vb ▸ S.v_nonneg I
  have dn : 0 ≤ d := vd ▸ S.v_nonneg J
  have xy : x ≤ y := by linarith
  have hx : x∈Icc 0 S.L := ⟨xn,xy.trans yl⟩
  have hy : y∈Icc 0 S.L := ⟨xn.trans xy,yl⟩
  obtain ⟨i,who,⟨t,nt,atX⟩,left⟩ := unique_window_owner S h I J diff b d T R x y early late vb vd rn rh
    (by linarith [neg_le_abs (x-y)]) (by linarith [neg_le_abs (x-y)]) hx hy (by
      intro i w hw hit
      apply exclusive i w hw
      rcases hit with e | e <;> rw [e] <;> exact ⟨by linarith,by linarith⟩)
  obtain ⟨j,other,_,right⟩ := unique_window_owner S h I J diff b d T R y x early late vb vd rn rh
    (by linarith [le_abs_self (y-x)]) (by linarith [le_abs_self (y-x)]) hy hx (by
      intro i w hw hit
      apply exclusive i w hw
      rcases hit with e | e <;> rw [e] <;> exact ⟨by linarith,by linarith⟩)
  have ne : i≠j := by
    rintro rfl
    have mv := (abs_le.mp (right t nt)).1
    rcases who with e | e <;> rw [e] at mv atX <;> linarith
  have sum : S.v i+S.v j=b+d ∧ ∀ l, l=I ∨ l=J → l=i ∨ l=j := by
    rcases who with e | e <;> rcases other with f | f <;> subst i <;> subst j
    all_goals first | exact (ne rfl).elim | exact ⟨by linarith,by tauto⟩
  obtain ⟨p,pl,ph⟩ := exists_between (show x+S.v i/2 < y-S.v j/2 by linarith [sum.1])
  have xp : x < p := by linarith [S.v_nonneg i]
  have py : p < y := by linarith [S.v_nonneg j]
  obtain ⟨l,w,hw,hit⟩ := h p ⟨by linarith,by linarith⟩ (T+1/2) ⟨by linarith,by linarith⟩
  have near : |w-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have member := exclusive l w (by linarith) ⟨by linarith,by linarith⟩
  rcases sum.2 l member with eq | eq <;> rw [eq] at hit <;>
    linarith [(abs_le.mp (left w near)).2,(abs_le.mp (right w near)).1]

theorem exclusive_strip_horizon {k : ℕ} (S : Schedule k) {H : ℝ} (h : PatrolsThroughClosed S H)
    (i j : Fin k) (ne : i≠j) (order : S.v i ≤ S.v j) (T x y : ℝ)
    (early : 3/2-S.v i/(2*S.v j) ≤ T) (late : T+(3/2-S.v i/(2*S.v j)) ≤ H)
    (xn : 0 ≤ x) (yl : y ≤ S.L)
    (exclusive : ∀ l w, |w-T| ≤ 3/2-S.v i/(2*S.v j) → S.pos l w∈Icc x y → l=i ∨ l=j) :
    y-x ≤ (S.v i+S.v j)/2 := by
  let R := S.v i/(2*S.v j)
  have rn : 0 ≤ R := div_nonneg (S.v_nonneg i) (mul_nonneg (by norm_num) (S.v_nonneg j))
  rcases (S.v_nonneg j).eq_or_lt with z | pos
  · have zero : S.v i=0 := by linarith [S.v_nonneg i]
    have rh : R ≤ 1/2 := by norm_num [R,zero]
    have bound := two_agent_strip S h i j ne _ _ T R x y early late rfl rfl rn rh xn yl exclusive
    simpa [zero,← z] using bound
  have rh : R ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < 2*S.v j)).mpr (by linarith)
  have eq : S.v j*R=S.v i/2 := by dsimp [R]; field_simp
  have bound := two_agent_strip S h i j ne _ _ T R x y early late rfl rfl rn rh xn yl exclusive
  have low : S.v i*(3/2-R) ≤ (S.v i+S.v j)/2 := by
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [sq_nonneg (S.v i-S.v j),congrArg (fun z : ℝ => S.v i*z) eq]
  exact bound.trans (max_le le_rfl (max_le low (by linarith)))

end Patrolling
