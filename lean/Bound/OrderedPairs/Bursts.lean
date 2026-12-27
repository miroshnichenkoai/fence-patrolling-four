import Bound.OrderedPairs.Continuity

namespace Patrolling.OrderedPairs

namespace Pair

variable (X : Pair)

noncomputable def w (lam : ℝ) : ℝ := 1 - (X.c + lam) / X.q - lam / X.p

theorem burst_handoff {s δ : ℝ} (hs : 3 ≤ s) (hδ : 0 < δ) (hQ : X.Q s = X.c + δ) :
    (∃ z u, X.Q z = 0 ∧ X.P u = 0 ∧ z + (X.c + δ) / X.q ≤ s ∧ s + δ / X.p ≤ u ∧ u ≤ s + 1 / 2 ∧ u ≤ z + 1 ∧
      (∀ r, z < r → r < u → X.P r ≠ 0) ∧ ∀ r, z < r → r ≤ s → X.Q r ≠ 0) ∨
    (∃ u z, X.P u = 0 ∧ X.Q z = 0 ∧ u + δ / X.p ≤ s ∧ s - 1 / 2 ≤ u ∧ s + (X.c + δ) / X.q ≤ z ∧ z ≤ u + 1 ∧
      (∀ r, u < r → r < z → X.P r ≠ 0) ∧ ∀ r, s ≤ r → r < z → X.Q r ≠ 0) := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hc : X.c = (X.p + X.q) / 2 := rfl

  generalize hd : δ / X.p = d
  generalize he : (X.c + δ) / X.q = e
  have hpd : X.p * d = δ := by
    have h := (div_eq_iff hp.ne').1 hd
    linarith
  have hqe : X.q * e = X.c + δ := by
    have h := (div_eq_iff hq.ne').1 he
    linarith
  have hd0 : 0 < d := by
    rw [← hd]
    exact div_pos hδ hp
  have he2 : 1 / 2 < e := by
    have h : X.q * (1 / 2) < X.q * e := by linarith
    exact lt_of_mul_lt_mul_left h hq.le

  have farQ : ∀ y, X.Q y = 0 → e ≤ |s - y| := by
    intro y hy
    have h := X.Q_le_of_zero hy s
    have h2 : X.q * e ≤ X.q * |s - y| := by linarith
    exact le_of_mul_le_mul_left h2 hq

  obtain ⟨r₁, hr₁, w₁, hw₁, hrw⟩ := X.meet (s - 1 / 2) (by linarith)
  have hr₁' : r₁ ≤ s + 1 / 2 := by linarith [hr₁.2]
  have hPr₁ : X.p * (1 / 2 + d) ≤ X.P r₁ := by
    have dw : |s - w₁| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩
    have h := X.lipQ s w₁
    have h2 := mul_le_mul_of_nonneg_left dw hq.le
    have h3 := le_abs_self (X.Q s - X.Q w₁)
    linarith

  have farP : ∀ y, X.P y = 0 → 1 / 2 + d ≤ |r₁ - y| := by
    intro y hy
    have h := X.P_le_of_zero hy r₁
    have h2 : X.p * (1 / 2 + d) ≤ X.p * |r₁ - y| := by linarith
    exact le_of_mul_le_mul_left h2 hp

  obtain ⟨u₀, hu₀, hzero⟩ := X.home (s - 1 / 2) (by linarith)
  have hPu₀ : X.P u₀ = 0 := by
    rcases hzero with h | h
    · exact h
    · exfalso
      have h1 := farQ u₀ h
      have h2 : |s - u₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
      linarith
  rcases le_abs.1 (farP u₀ hPu₀) with hcase | hcase
  ·
    right
    obtain ⟨u, hu, hPu, hlastP⟩ := exists_last_zero X.continuous_P
      (a := s - 1 / 2) (b := r₁) ⟨u₀, ⟨hu₀.1, by linarith⟩, hPu₀⟩
    have hu1 : u + (1 / 2 + d) ≤ r₁ := by
      rcases le_abs.1 (farP u hPu) with h | h
      · linarith
      · linarith [hu.2]
    have hus : u + d ≤ s := by linarith
    have hsu : s - 1 / 2 ≤ u := hu.1

    have noP : ∀ r, u < r → r < u + 1 + 2 * d → X.P r ≠ 0 := by
      intro r hr1 hr2 hPr
      rcases le_abs.1 (farP r hPr) with h | h
      · have h3 := hlastP r ⟨by linarith, by linarith⟩ hPr
        linarith
      · linarith

    have win : ∀ η, 0 < η → η ≤ d → η ≤ 1 / 2 → ∃ y, X.Q y = 0 ∧ y ≤ u + 1 + η ∧ s ≤ y ∧ y ≤ s + 2 := by
      intro η h0 h1 h2
      obtain ⟨y, hy, hyz⟩ := X.home (u + η) (by linarith)
      rcases hyz with hPy | hQy
      · exact absurd hPy (noP y (by linarith [hy.1]) (by linarith [hy.2]))
      · refine ⟨y, hQy, by linarith [hy.2], ?_, by linarith [hy.2]⟩
        rcases le_abs.1 (farQ y hQy) with h | h
        · linarith [hy.1]
        · linarith
    obtain ⟨η₀, hη₀, hη₀d, hη₀2⟩ : ∃ η, 0 < η ∧ η ≤ d ∧ η ≤ 1 / 2 :=
      ⟨min d (1 / 2), lt_min hd0 (by norm_num), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨y₀, hQy₀, -, hy₀s, hy₀2⟩ := win η₀ hη₀ hη₀d hη₀2
    obtain ⟨z, hz, hQz, hfirstQ⟩ := exists_first_zero X.continuous_Q
      (a := s) (b := s + 2) ⟨y₀, ⟨hy₀s, hy₀2⟩, hQy₀⟩
    have hze : s + e ≤ z := by
      rcases le_abs.1 (farQ z hQz) with h | h
      · linarith [hz.1]
      · linarith
    have hzu : z ≤ u + 1 := by
      by_contra! hcon
      obtain ⟨η, h0, h1, h2, h3⟩ : ∃ η, 0 < η ∧ η ≤ d ∧ η ≤ 1 / 2 ∧ η ≤ (z - u - 1) / 2 :=
        ⟨min ((z - u - 1) / 2) (min d (1 / 2)), lt_min (by linarith) (lt_min hd0 (by norm_num)),
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
          min_le_left _ _⟩
      obtain ⟨y, hQy, hy1, hys, hy2⟩ := win η h0 h1 h2
      have h4 := hfirstQ y ⟨hys, hy2⟩ hQy
      linarith
    refine ⟨u, z, hPu, hQz, hus, hsu, hze, hzu, ?_, ?_⟩
    · intro r hr1 hr2
      exact noP r hr1 (by linarith)
    · intro r hr1 hr2 hQr
      have h4 := hfirstQ r ⟨hr1, by linarith [hz.2]⟩ hQr
      linarith
  ·
    left
    obtain ⟨u, hu, hPu, hfirstP⟩ := exists_first_zero X.continuous_P
      (a := r₁) (b := s + 1 / 2) ⟨u₀, ⟨by linarith, by linarith [hu₀.2]⟩, hPu₀⟩
    have hu1 : r₁ + (1 / 2 + d) ≤ u := by
      rcases le_abs.1 (farP u hPu) with h | h
      · linarith [hu.1]
      · linarith
    have hsu : s + d ≤ u := by linarith [hr₁.1]
    have hus : u ≤ s + 1 / 2 := hu.2

    have noP : ∀ r, u - 1 - 2 * d < r → r < u → X.P r ≠ 0 := by
      intro r hr1 hr2 hPr
      rcases le_abs.1 (farP r hPr) with h | h
      · linarith
      · have h3 := hfirstP r ⟨by linarith, by linarith⟩ hPr
        linarith

    have win : ∀ η, 0 < η → η ≤ d → η ≤ 1 / 2 → ∃ y, X.Q y = 0 ∧ u - 1 - η ≤ y ∧ y ≤ s ∧ s - 2 ≤ y := by
      intro η h0 h1 h2
      obtain ⟨y, hy, hyz⟩ := X.home (u - 1 - η) (by linarith)
      rcases hyz with hPy | hQy
      · exact absurd hPy (noP y (by linarith [hy.1]) (by linarith [hy.2]))
      · refine ⟨y, hQy, hy.1, ?_, by linarith [hy.1]⟩
        rcases le_abs.1 (farQ y hQy) with h | h
        · linarith
        · linarith [hy.2]
    obtain ⟨η₀, hη₀, hη₀d, hη₀2⟩ : ∃ η, 0 < η ∧ η ≤ d ∧ η ≤ 1 / 2 :=
      ⟨min d (1 / 2), lt_min hd0 (by norm_num), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨y₀, hQy₀, -, hy₀s, hy₀2⟩ := win η₀ hη₀ hη₀d hη₀2
    obtain ⟨z, hz, hQz, hlastQ⟩ := exists_last_zero X.continuous_Q
      (a := s - 2) (b := s) ⟨y₀, ⟨hy₀2, hy₀s⟩, hQy₀⟩
    have hze : z + e ≤ s := by
      rcases le_abs.1 (farQ z hQz) with h | h
      · linarith
      · linarith [hz.2]
    have huz : u ≤ z + 1 := by
      by_contra! hcon
      obtain ⟨η, h0, h1, h2, h3⟩ : ∃ η, 0 < η ∧ η ≤ d ∧ η ≤ 1 / 2 ∧ η ≤ (u - z - 1) / 2 :=
        ⟨min ((u - z - 1) / 2) (min d (1 / 2)), lt_min (by linarith) (lt_min hd0 (by norm_num)),
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
          min_le_left _ _⟩
      obtain ⟨y, hQy, hy1, hys, hy2⟩ := win η h0 h1 h2
      have h4 := hlastQ y ⟨hy2, hys⟩ hQy
      linarith
    refine ⟨z, u, hQz, hPu, hze, hsu, hus, huz, ?_, ?_⟩
    · intro r hr1 hr2
      exact noP r (by linarith) hr2
    · intro r hr1 hr2 hQr
      have h4 := hlastQ r ⟨by linarith [hz.1], hr2⟩ hQr
      linarith

theorem burst_le_b {s : ℝ} (hs : 3 ≤ s) : X.Q s ≤ X.c + X.b := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hb : 0 ≤ X.b := div_nonneg (mul_nonneg hp.le (by linarith)) (by linarith)
  by_cases hle : X.Q s ≤ X.c
  · linarith
  · obtain ⟨δ, hδ, hQ⟩ : ∃ δ, 0 < δ ∧ X.Q s = X.c + δ := ⟨X.Q s - X.c, by linarith, by ring⟩

    have key : (X.c + δ) / X.q + δ / X.p ≤ 1 := by
      rcases X.burst_handoff hs hδ hQ with ⟨z, u, -, -, h1, h2, -, h3, -, -⟩ | ⟨u, z, -, -, h1, -, h2, h3, -, -⟩
      · linarith
      · linarith
    rw [div_add_div _ _ hq.ne' hp.ne', div_le_one (mul_pos hq hp)] at key
    have hc : X.c = (X.p + X.q) / 2 := rfl
    rw [hc] at key
    have hδb : δ ≤ X.b := by
      unfold b
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith

end Pair

end Patrolling.OrderedPairs
