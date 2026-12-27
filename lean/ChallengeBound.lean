import Patrolling.Model

namespace Patrolling

theorem four_agents_limit (S : Schedule 4) (h : Patrols S) :
    S.L ≤ 81 / 76 * ((∑ i, S.v i) / 2) := by
  sorry

theorem four_agents_lead (S : Schedule 4) (h : Patrols S) :
    ∃ i, ∀ j, j ≠ i → S.L - (∑ k, S.v k) / 2 ≤ (S.v i - S.v j) / 2 := by
  sorry

theorem four_agents_three_equal_speeds (S : Schedule 4) (h : Patrols S) (j : Fin 4) (b : ℝ)
    (others : ∀ i, i ≠ j → S.v i = b) : S.L ≤ (∑ i, S.v i) / 2 := by
  sorry

theorem four_agents_slow (S : Schedule 4) (h : Patrols S) (i : Fin 4) :
    S.L ≤ (∑ j, S.v j) / 2 + 6 * S.v i := by
  sorry

end Patrolling
