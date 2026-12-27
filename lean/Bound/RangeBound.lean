import Bound.Peeling

namespace Patrolling

open Set

def Schedule.recurrentPositions {k : ℕ} (S : Schedule k) (i : Fin k) : Set ℝ :=
  {x | ∀ t : ℝ, ∃ u, t ≤ u ∧ S.pos i u = x}

end Patrolling
