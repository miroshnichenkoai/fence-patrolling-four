import Bound.OrderedPairs.Basic

namespace Patrolling.OrderedPairs

theorem exists_last_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∃ t ∈ Set.Icc a b, f t = 0) :
    ∃ u ∈ Set.Icc a b, f u = 0 ∧ ∀ t ∈ Set.Icc a b, f t = 0 → t ≤ u := by
  have hc : IsCompact (Set.Icc a b ∩ f ⁻¹' {0}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨t₀, ht₀, h0⟩ := h
  obtain ⟨u, hu, hmax⟩ := hc.exists_isGreatest ⟨t₀, ht₀, h0⟩
  exact ⟨u, hu.1, hu.2, fun t ht h => hmax ⟨ht, h⟩⟩

theorem exists_first_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∃ t ∈ Set.Icc a b, f t = 0) :
    ∃ u ∈ Set.Icc a b, f u = 0 ∧ ∀ t ∈ Set.Icc a b, f t = 0 → u ≤ t := by
  have hc : IsCompact (Set.Icc a b ∩ f ⁻¹' {0}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨t₀, ht₀, h0⟩ := h
  obtain ⟨u, hu, hmin⟩ := hc.exists_isLeast ⟨t₀, ht₀, h0⟩
  exact ⟨u, hu.1, hu.2, fun t ht h => hmin ⟨ht, h⟩⟩

namespace Pair

variable (X : Pair)

theorem continuous_P : Continuous X.P := by
  have h : LipschitzWith ⟨X.p, X.p_pos.le⟩ X.P := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq]
    exact X.lipP s t
  exact h.continuous

theorem continuous_Q : Continuous X.Q := by
  have h : LipschitzWith ⟨X.q, X.q_pos.le⟩ X.Q := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq]
    exact X.lipQ s t
  exact h.continuous

end Pair

end Patrolling.OrderedPairs
