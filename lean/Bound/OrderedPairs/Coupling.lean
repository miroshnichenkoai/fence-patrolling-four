import Bound.OrderedPairs.Gaps

namespace Patrolling.OrderedPairs

variable {X Y : Pair} {L : ℝ}

theorem Coupled.symm (h : Coupled X Y L) : Coupled Y X L := by
  intro t ht y y' hy hy'
  have := h t ht y' y hy' hy
  linarith

theorem Coupled.partner_burst (h : Coupled X Y L) {t y : ℝ} (ht : 1 ≤ t) (hX : X.Within t y)
    (hy : Y.c < L - y) : ∃ g ∈ Set.Icc t (t + 1), L - y ≤ Y.Q g := by
  by_contra! hno
  obtain ⟨g₀, hg₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith : t ≤ t + 1))
    Y.continuous_Q.continuousOn
  have hW : Y.Within t (max Y.c (Y.Q g₀)) := fun u hu =>
    ⟨(Y.slow_le_share (by linarith [hu.1])).trans (le_max_left _ _),
      (isMaxOn_iff.1 hmax u hu).trans (le_max_right _ _)⟩
  have hLe := h t (by linarith) y _ hX hW
  have h1 := hno g₀ hg₀
  rcases max_cases Y.c (Y.Q g₀) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hLe <;> linarith

theorem Coupled.exists_not_within (h : Coupled X Y L) {ε : ℝ} (hL : L = X.c + Y.c + ε) (hε : 0 < ε) (N : ℝ) :
    ∃ t, N ≤ t ∧ ¬ X.Within t X.c := by
  by_contra! hall
  have hα : (3 : ℝ) ≤ max N 3 := le_max_right N 3
  have hburst : ∀ t, max N 3 < t → t < max N 3 + 10 → ∃ g ∈ Set.Icc t (t + 1), Y.c + ε ≤ Y.Q g := by
    intro t ht _
    have hN : N ≤ t := (le_max_left N 3).trans ht.le
    obtain ⟨g, hg, hQ⟩ := h.partner_burst (by linarith) (hall t hN) (by rw [hL]; linarith)
    exact ⟨g, hg, by rw [hL] at hQ; linarith⟩
  obtain ⟨g₁, hg₁, hb₁⟩ := hburst (max N 3 + 1) (by linarith) (by linarith)
  obtain ⟨g₂, hg₂, hb₂⟩ := hburst (max N 3 + 5) (by linarith) (by linarith)
  have hc := Y.one_cluster hε hα hburst (by linarith) (by linarith) (by linarith) (by linarith) hg₁ hg₂ hb₁ hb₂
  have hw : Y.w ε < 1 := by
    unfold Pair.w
    have h1 : 0 < (Y.c + ε) / Y.q :=
      div_pos (by have := Y.p_pos; have := Y.q_pos; unfold Pair.c; linarith) Y.q_pos
    have h2 : 0 < ε / Y.p := div_pos hε Y.p_pos
    linarith
  have h3 := (abs_le.1 hc).1
  linarith [hg₁.2, hg₂.1]

end Patrolling.OrderedPairs
