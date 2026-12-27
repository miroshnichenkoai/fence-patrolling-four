import Bound.RenewalBound

namespace Patrolling

theorem four_agents_limit (S : Schedule 4) (h : Patrols S) :
    S.L ≤ 81 / 76 * ((∑ i, S.v i) / 2) :=
  (four_agents_bound_81_152 S h).trans_eq (by ring)

theorem four_agents_lead (S : Schedule 4) (h : Patrols S) :
    ∃ i, ∀ j, j ≠ i → S.L - (∑ k, S.v k) / 2 ≤ (S.v i - S.v j) / 2 := by
  obtain ⟨i, gap⟩ := four_agents_leader_gap S h
  exact ⟨i, fun j hj => by linarith [gap j hj]⟩

theorem four_agents_three_equal_speeds (S : Schedule 4) (h : Patrols S) (j : Fin 4) (b : ℝ)
    (others : ∀ i, i ≠ j → S.v i = b) : S.L ≤ (∑ i, S.v i) / 2 := by
  have total : ∑ i, S.v i = 3 * b + S.v j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi => others i (Finset.ne_of_mem_erase hi)]
    simp
  rw [total]
  exact four_agents_three_equal_any_order S h j b others

theorem four_agents_slow (S : Schedule 4) (h : Patrols S) (i : Fin 4) :
    S.L ≤ (∑ j, S.v j) / 2 + 6 * S.v i :=
  four_agents_small_speed_bound S h i

end Patrolling
