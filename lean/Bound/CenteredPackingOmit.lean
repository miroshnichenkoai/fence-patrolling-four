import Bound.CenteredKnapsack
import Bound.CenteredOmit

namespace Patrolling

theorem centered_packing_omit_bound {k N n : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hN : 0 < N)
    (dead : ∀ s : CenteredState k N, ¬ CenteredSurvives N w n s)
    (S : Schedule (k+1)) (h : Patrols S) (f : Fin (k+1)) (B : ℝ)
    (cap : ∀ c : Fin k → ℕ, (∑ i, c i*w i) ≤ N → (∑ i, (c i : ℝ)*S.v (f.succAbove i)) ≤ B) :
    2*S.L ≤ B + n*S.v f := by
  apply turning_omit_bound S h f n B (Nat.cast_nonneg _) (by simpa using cap (fun _ => 0) (by simp))
  intro T hp hv
  have bound := centered_bound_of_packings_through w hw hN dead T hp (B/2) (by
    intro c hc
    rw [hv]
    linarith only [cap c hc])
  linarith

end Patrolling
