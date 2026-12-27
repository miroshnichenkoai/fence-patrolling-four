import Bound.OppositeHandoff
import Bound.EndpointSpeedClass
import Bound.OrderedPairs.Bridge
import Bound.OrderedPairs.PathBurst

namespace Patrolling.OrderedPairs

open Set

variable {S : Schedule 4} {f : Fin 4} {m : ℝ → ℝ} {p q : ℝ}

theorem handoffReach_eq (v w : ℝ) :
    handoffReach v w = max (max v w/2) (2*v*w/(v+w)) := by
  unfold handoffReach atlasHarmonic
  rw [←mul_div_assoc,←mul_assoc]

variable {v : ℝ}

end Patrolling.OrderedPairs
