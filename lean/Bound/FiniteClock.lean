import Patrolling.Tools
import Bound.SingleAgentHorizon

namespace Patrolling

theorem PatrolsThroughClosed.shift_strict {k : ℕ} {S : Schedule k} {H δ : ℝ}
    (h : PatrolsThroughClosed S H) (hδ : 0 < δ) : PatrolsThrough (S.shift δ) (H-δ) := by
  intro x hx T hT
  obtain ⟨hl,hupp⟩ := hT
  by_contra hno
  push Not at hno
  have hcl : IsClosed (⋃ i : Fin k, {u : ℝ | S.pos i u = x}) :=
    isClosed_iUnion_of_finite (fun i => S.isClosed_visits i x)
  have haV : (T - 1 + δ) ∈ (⋃ i : Fin k, {u : ℝ | S.pos i u = x})ᶜ := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact hno i (T - 1) ⟨le_refl _, by linarith⟩ hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (T - 1 + δ) haV
  have hη0 : 0 < min δ (ε / 2) := lt_min hδ (by linarith)
  have hηδ : min δ (ε / 2) ≤ δ := min_le_left _ _
  have hηε : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
  obtain ⟨i, u, hu, hiu⟩ := h x hx (T + δ - min δ (ε / 2)) ⟨by linarith,by linarith⟩
  rcases lt_or_ge u (T - 1 + δ) with hlt | hge
  · have hmem : u ∈ Metric.ball (T - 1 + δ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1]
    exact hball hmem (Set.mem_iUnion.mpr ⟨i, hiu⟩)
  · refine hno i (u - δ) ⟨by linarith, by linarith [hu.2]⟩ ?_
    show S.pos i (u - δ + δ) = x
    rw [sub_add_cancel]; exact hiu

end Patrolling
