import Bound.EndpointSpeedClass
import Bound.AllowedRoster

namespace Patrolling

theorem four_agents_group_switch (S : Schedule 4) (h : Patrols S) (A : Finset (Fin 4))
    (x y : Fin 4) (hx : x∈A) (hy : y∈A) (xy : x≠y) (w : ℝ) (cap : ∀ i∈A, S.v i≤w)
    (gain : (∑ i, if i∈A then w else S.v i)/2 < S.L) (N : ℝ) :
    ∃ i j, i∈A ∧ j∉A ∧ (RootAt S i j N ∨ RootAt S.reflect i j N) := by
  let v (i : Fin 4) := if i∈A then w else S.v i
  have large (i : Fin 4) : S.v i ≤ v i := by
    by_cases mem : i∈A <;> simp [v,mem,cap]
  let T : Schedule 4 := { S with
    v := v
    speed := fun i s t => (S.speed i s t).trans (mul_le_mul_of_nonneg_right (large i) (abs_nonneg _)) }
  have pat : Patrols T := h
  have size : (∑ i,S.v i)/2 < S.L := lt_of_le_of_lt (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => large i)) (by norm_num)) gain
  let start := max 0 N
  have late : 0 ≤ start := le_max_left ..
  have visit : ∃ a∈A, ∃ t, start≤t ∧ (S.pos a t=0 ∨ S.pos a t=S.L) := by
    by_contra! no
    apply two_off_ends_all S h size x y xy start late
    · intro t ht; exact no x hx t ht
    · intro t ht; exact no y hy t ht
  obtain ⟨a,ha,t,st,hit⟩ := visit
  have find (e : ℝ) (endp : e=0 ∨ e=S.L) : ∃ b, b∉A ∧ ∃ r, t≤r ∧ S.pos b r=e := by
    obtain ⟨b,r,diff,tr,atEnd⟩ := four_agents_other_speed_at_end T pat gain x e endp t
    refine ⟨b,?_,r,tr,atEnd⟩
    intro mem; apply diff; simp [T,v,mem,hx]
  have tn : 0≤t := late.trans st
  have nt : N≤t := (le_max_right ..).trans st
  rcases hit with left | right
  · obtain ⟨b,hb,r,tr,endp⟩ := find 0 (Or.inl rfl)
    obtain ⟨i,j,hi,hj,root⟩ := root_between_teams S h (·∈A) a b ha hb tn tr left endp
    exact ⟨i,j,hi,hj,Or.inl (root.mono nt)⟩
  · obtain ⟨b,hb,r,tr,endp⟩ := find S.L (Or.inr rfl)
    obtain ⟨i,j,hi,hj,root⟩ := root_between_teams S.reflect h.reflect (·∈A) a b ha hb tn tr
      (show S.L-S.pos a t=0 by rw [right,sub_self]) (show S.L-S.pos b r=0 by rw [endp,sub_self])
    exact ⟨i,j,hi,hj,Or.inr (root.mono nt)⟩

theorem four_agents_bound_of_group_cut (S : Schedule 4) (h : Patrols S) (A : Finset (Fin 4))
    (x y : Fin 4) (hx : x∈A) (hy : y∈A) (xy : x≠y) (w W U : ℝ)
    (cap : ∀ i∈A, S.v i≤w) (fast : ∀ i,S.v i≤W)
    (budget : (∑ i, if i∈A then w else S.v i)/2 ≤ U)
    (cut : ∀ i∈A, ∀ j∉A, pairBorderCost S.v W i j ≤ U) : S.L ≤ U := by
  by_contra! better
  obtain ⟨i,j,hi,hj,root⟩ := four_agents_group_switch S h A x y hx hy xy w cap (budget.trans_lt better) 6
  have limit (T : Schedule 4) (hp : Patrols T) (vs : T.v=S.v) (len : T.L=S.L) (switch : RootAt T i j 6) : False := by
    obtain ⟨ne,s,t,late,st,gap,z₁,z₂,_⟩ := switch
    have result := pair_border_bound T hp W (vs ▸ fast) i j ne s t (by norm_num; exact late)
      (abs_le.mpr ⟨by linarith,by linarith⟩) z₁ z₂
    rw [vs,len] at result
    exact better.not_ge (result.trans (cut i hi j hj))
  exact root.elim (limit S h rfl rfl) (limit S.reflect h.reflect rfl rfl)

theorem first_pair_cut (S : Schedule 4) (h : Patrols S) (a b c d U : ℝ)
    (vs : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (gain : U<S.L) :
    U < atlasCosts a b c d 1 ∨ U < atlasCosts a b c d 2 ∨ U < atlasCosts a b c d 3 ∨
    U < atlasCosts a b c d 4 ∨ 2*U < 2*b+c+d := by
  by_contra! no
  obtain ⟨ac,ad,bcost,bd,part⟩ := no
  apply gain.not_ge
  apply four_agents_bound_of_group_cut S h {0,1} 0 1 (by decide) (by decide) (by decide) b d U
  · intro i hi; rw [vs]; fin_cases i <;> simp_all
  · intro i; rw [vs]; fin_cases i <;> simp <;> linarith
  · rw [vs,Fin.sum_univ_four]; norm_num; linarith
  · intro i hi j hj; rw [vs]
    have x := atlas_costs_eq a b c d ab bc cd
    have left : i=0 ∨ i=1 := by simpa using hi
    have right : j=2 ∨ j=3 := by
      rcases fin4_cases j with rfl | rfl | rfl | rfl
      · exact (hj (by decide)).elim
      · exact (hj (by decide)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases left with rfl | rfl <;> rcases right with rfl | rfl
    · exact (x 1).1.le.trans ac
    · exact (x 2).1.le.trans ad
    · exact (x 3).1.le.trans bcost
    · exact (x 4).1.le.trans bd

def FastInterior (S : Schedule 4) : Prop := ∀ t, 6 ≤ t → S.pos 3 t ≠ 0 ∧ S.pos 3 t ≠ S.L

theorem fast_interior_or_edge (S : Schedule 4) (h : Patrols S) (a b c d U : ℝ)
    (vs : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (gain : U<S.L)
    (part : (∑ i,S.v i)/2 < S.L) :
    U < atlasCosts a b c d 2 ∨ U < atlasCosts a b c d 4 ∨ U < atlasCosts a b c d 5 ∨ FastInterior S := by
  by_cases x : U < atlasCosts a b c d 2
  · exact Or.inl x
  by_cases y : U < atlasCosts a b c d 4
  · exact Or.inr (Or.inl y)
  by_cases z : U < atlasCosts a b c d 5
  · exact Or.inr (Or.inr (Or.inl z))
  right; right; right
  have cap (i : Fin 4) : S.v i ≤ d := by rw [vs]; fin_cases i <;> simp <;> linarith
  have limit (i : Fin 4) (ne : i≠3) : pairBorderCost S.v d 3 i ≤ U := by
    rw [vs]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact (atlas_costs_eq a b c d ab bc cd 2).2.le.trans (le_of_not_gt x)
    · exact (atlas_costs_eq a b c d ab bc cd 4).2.le.trans (le_of_not_gt y)
    · exact (atlas_costs_eq a b c d ab bc cd 5).2.le.trans (le_of_not_gt z)
    · contradiction
  have off (T : Schedule 4) (hp : Patrols T) (vel : T.v=S.v) (len : T.L=S.L) :
      ∀ t, 6 ≤ t → T.pos 3 t ≠ 0 := by
    apply absent_of_no_outgoing T hp (by rw [vel,len]; exact part) 3 6 (by norm_num)
    rintro j ne ⟨_,u,v,late,near,gap,left,right,_⟩
    have result := pair_border_bound T hp d (vel ▸ cap) 3 j ne.symm u v (by norm_num; exact late)
      (abs_le.mpr ⟨by linarith,by linarith⟩) left right
    rw [vel,len] at result
    exact gain.not_ge (result.trans (limit j ne))
  intro t late
  exact ⟨off S h rfl rfl t late,fun hit => off S.reflect h.reflect rfl rfl t late (by
    change S.L-S.pos 3 t=0; rw [hit,sub_self])⟩

end Patrolling
