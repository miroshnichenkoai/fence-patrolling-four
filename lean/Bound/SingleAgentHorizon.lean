import Patrolling.SingleAgentHorizon

namespace Patrolling

open Set

theorem one_agent_finite_span (p : ℝ → ℝ) (V : ℝ) (hV : 0 ≤ V) (lip : ∀ s t, |p t-p s| ≤ V*|t-s|)
    (a b x y : ℝ) (hlen : 1 ≤ b-a) (hwide : V/2 < y-x)
    (serve : ∀ T ∈ Icc (a+1) b,
      (∃ t ∈ Ico (T-1) T, p t=x) ∧ (∃ t ∈ Ico (T-1) T, p t=y)) : y-x ≤ V*(2-(b-a)) := by
  refine one_agent_finite_span_closed p V hV lip a b x y hlen hwide ?_
  intro T hT
  obtain ⟨⟨u,hu,hx⟩,⟨v,hv,hy⟩⟩ := serve T hT
  exact ⟨⟨u,⟨hu.1,hu.2.le⟩,hx⟩,⟨v,⟨hv.1,hv.2.le⟩,hy⟩⟩

end Patrolling
