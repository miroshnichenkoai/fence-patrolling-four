import Bound.MetricBoard

namespace Patrolling

theorem metric_lower_cutoff {N : ℕ} (p : Fin (N+1) → ℕ) (order : Monotone p)
    (lo : MetricCell N → ℕ) (w : ℕ)
    (test : ∀ c, 0 < lo c → p (MetricCell.clip N (lo c-1)).upper + w ≤ p c.lower)
    (c e : MetricCell N) (outside : e.val < lo c) : p e.upper+w ≤ p c.lower := by
  apply (Nat.add_le_add_right (order (show e.upper ≤ (MetricCell.clip N (lo c-1)).upper from ?_)) w).trans
    (test c (by omega))
  change (e.val+1)/2 ≤ (min (lo c-1) (2*N)+1)/2
  have bound := e.isLt
  omega

theorem metric_upper_cutoff {N : ℕ} (p : Fin (N+1) → ℕ) (order : Monotone p)
    (hi : MetricCell N → ℕ) (w : ℕ)
    (test : ∀ c, hi c < 2*N → p c.upper+w ≤ p (MetricCell.clip N (hi c+1)).lower)
    (c e : MetricCell N) (outside : hi c < e.val) : p c.upper+w ≤ p e.lower := by
  apply (test c (by have bound := e.isLt; omega)).trans (order ?_)
  change min (hi c+1) (2*N)/2 ≤ e.val/2
  omega

end Patrolling
