import Bound.Peeling

namespace Patrolling

def Schedule.reverseTime {k : ℕ} (S : Schedule k) : Schedule k where
  L := S.L
  v := S.v
  pos i t := S.pos i (-t)
  speed i s t := by
    have hs := S.speed i (-s) (-t)
    rwa [show (-s) - (-t) = -(s - t) by ring, abs_neg] at hs
  inside i t := S.inside i (-t)

theorem Schedule.visit_Ioc_of_future {k : ℕ} (S : Schedule k) {x T : ℝ}
    (h : ∀ U, T ≤ U → ∃ i, ∃ t ∈ Set.Ico (U - 1) U, S.pos i t = x) :
    ∃ i, ∃ t ∈ Set.Ioc (T - 1) T, S.pos i t = x := by
  by_contra hno
  let V := ⋃ i : Fin k, {u : ℝ | S.pos i u = x}
  have hclosed : IsClosed V := isClosed_iUnion_of_finite fun i => S.isClosed_visits i x
  have hfree : T ∈ Vᶜ := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact hno ⟨i, T, ⟨by linarith, le_rfl⟩, hi⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl T hfree
  obtain ⟨i, t, ht, hi⟩ := h (T + ε / 2) (by linarith)
  rcases le_or_gt t T with htT | htT
  · exact hno ⟨i, t, ⟨by linarith [ht.1], htT⟩, hi⟩
  · have hin : t ∈ Metric.ball T ε := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]
    exact hball hin (Set.mem_iUnion.mpr ⟨i, hi⟩)

theorem Patrols.visit_Ioc {k : ℕ} {S : Schedule k} (h : Patrols S) {x T : ℝ} (hx : x ∈ Set.Icc 0 S.L) (hT : 1 ≤ T) :
    ∃ i, ∃ t ∈ Set.Ioc (T - 1) T, S.pos i t = x :=
  S.visit_Ioc_of_future fun U hU => h x hx U (hT.trans hU)

end Patrolling
