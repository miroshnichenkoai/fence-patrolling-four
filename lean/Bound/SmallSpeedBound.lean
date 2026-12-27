import Bound.CenteredOmit
import Bound.ThreeFinite

namespace Patrolling

theorem four_agents_bound_of_three_horizon (S : Schedule 4) (h : Patrols S)
    (i : Fin 4) (H : ℝ) (hH : 0 ≤ H)
    (three : ∀ T : Schedule 3, PatrolsThrough T H → T.L ≤ (∑ j, T.v j)/2) :
    2*S.L ≤ (∑ j, S.v j) + (H-1)*S.v i := by
  let B := ∑ j : Fin 3, S.v (i.succAbove j)
  have nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ => S.v_nonneg _
  have bound := turning_omit_bound S h i H B hH nonneg (fun T hp hv => by
    have hu := three T hp
    rw [hv] at hu
    change 2*T.L ≤ ∑ j : Fin 3, S.v (i.succAbove j)
    linarith)
  rw [Fin.sum_univ_succAbove S.v i]
  dsimp [B] at bound
  linarith

theorem four_agents_small_speed_bound (S : Schedule 4) (h : Patrols S) (i : Fin 4) :
    S.L ≤ (∑ j, S.v j)/2 + 6*S.v i := by
  have bound := four_agents_bound_of_three_horizon S h i 13 (by norm_num) three_agents_through_thirteen
  linarith

end Patrolling
