import Bound.OrderedPairs.Coupling
import Bound.OrderedPairs.Local

namespace Patrolling.OrderedPairs

structure Block (X : Pair) where
  u : ℝ
  u₁ : ℝ
  z₃ : ℝ
  z₅ : ℝ
  late : 4 ≤ u
  Pu : X.P u = 0
  Pu₁ : X.P u₁ = 0
  Qz₃ : X.Q z₃ = 0
  Qz₅ : X.Q z₅ = 0
  u_le : u ≤ z₃
  z_le : z₃ ≤ z₅
  le_u₁ : z₅ ≤ u₁
  near₃ : z₃ ≤ u + 1
  near₅ : u₁ ≤ z₅ + 1
  low : ∀ s ∈ Set.Icc z₃ z₅, X.Q s ≤ X.q / 2

private theorem ratio_bounds (X : Pair) : 1 / 2 < X.c / X.q ∧ X.c / X.q ≤ 1 ∧ X.c / X.q * X.q = X.c := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hc : X.c = (X.p + X.q) / 2 := rfl
  have hne : X.q ≠ 0 := hq.ne'
  have h3 : X.c / X.q * X.q = X.c := by field_simp
  generalize X.c / X.q = r at h3 ⊢
  refine ⟨?_, ?_, h3⟩
  · by_contra! h
    have := mul_le_mul_of_nonneg_right h hq.le
    linarith
  · by_contra! h
    have := mul_lt_mul_of_pos_right h hq
    linarith

private theorem exists_pos_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ η : ℝ, 0 < η ∧ η < a ∧ η < b := by
  have hm := lt_min ha hb
  refine ⟨min a b / 2, by linarith, ?_, ?_⟩
  · have := min_le_left a b
    linarith
  · have := min_le_right a b
    linarith

namespace Block

variable {X Y : Pair} {L ε : ℝ} (B : Block X)

theorem zone {t : ℝ} (h1 : B.z₃ - X.c / X.q < t) (h2 : t < B.z₅ + X.c / X.q - 1) : X.Within t X.c := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hc : X.c = (X.p + X.q) / 2 := rfl
  have hlate := B.late
  have hu := B.u_le
  obtain ⟨-, hr2, hr3⟩ := ratio_bounds X
  generalize X.c / X.q = r at h1 h2 hr2 hr3
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨X.slow_le_share (by linarith), ?_⟩
  rcases le_total s B.z₃ with h3 | h3
  ·
    have g := X.Q_le_of_zero B.Qz₃ s
    rw [abs_of_nonpos (by linarith : s - B.z₃ ≤ 0)] at g
    have e := mul_le_mul_of_nonneg_left (show -(s - B.z₃) ≤ r by linarith) hq.le
    linarith
  · rcases le_total B.z₅ s with h5 | h5
    ·
      have g := X.Q_le_of_zero B.Qz₅ s
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - B.z₅)] at g
      have e := mul_le_mul_of_nonneg_left (show s - B.z₅ ≤ r by linarith) hq.le
      linarith
    · have g := B.low s ⟨h3, h5⟩
      linarith

private theorem zone_burst (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) {t : ℝ}
    (h1 : B.z₃ - X.c / X.q < t) (h2 : t < B.z₅ + X.c / X.q - 1) :
    ∃ g ∈ Set.Icc t (t + 1), Y.c + ε ≤ Y.Q g := by
  obtain ⟨-, hr2, -⟩ := ratio_bounds X
  have hlate := B.late
  have hu := B.u_le
  obtain ⟨g, hg, hQ⟩ := hC.partner_burst (show 1 ≤ t by linarith) (B.zone h1 h2) (by linarith)
  exact ⟨g, hg, by linarith⟩

theorem cluster (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) {t₁ t₂ g₁ g₂ : ℝ}
    (h1 : B.z₃ - X.c / X.q < t₁) (h1' : t₁ < B.z₅ + X.c / X.q - 1)
    (h2 : B.z₃ - X.c / X.q < t₂) (h2' : t₂ < B.z₅ + X.c / X.q - 1)
    (hg₁ : g₁ ∈ Set.Icc t₁ (t₁ + 1)) (hg₂ : g₂ ∈ Set.Icc t₂ (t₂ + 1))
    (hb₁ : Y.c + ε ≤ Y.Q g₁) (hb₂ : Y.c + ε ≤ Y.Q g₂) : |g₁ - g₂| ≤ Y.w ε := by
  obtain ⟨-, hr2, -⟩ := ratio_bounds X
  have hα : 3 ≤ B.z₃ - X.c / X.q := by linarith [B.late, B.u_le]
  exact Y.one_cluster hε hα (fun t ht ht' => zone_burst B hC hL hε ht ht') h1 h1' h2 h2' hg₁ hg₂ hb₁ hb₂

end Block

variable {X Y : Pair} {L ε : ℝ}

private theorem exists_late_zero_P (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) (N : ℝ) :
    ∃ u, N ≤ u ∧ X.P u = 0 := by
  by_contra! hno
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hc : X.c = (X.p + X.q) / 2 := rfl
  obtain ⟨t, ht, hnot⟩ := hC.exists_not_within hL hε (max N 1 + 1)
  apply hnot
  intro s hs
  have hN : N ≤ max N 1 := le_max_left N 1
  have h1 : (1 : ℝ) ≤ max N 1 := le_max_right N 1
  have hs1 := hs.1
  refine ⟨X.slow_le_share (by linarith), ?_⟩
  obtain ⟨r, hr, hzero⟩ := X.home (s - 1 / 2) (by linarith)
  obtain ⟨hr1, hr2⟩ := hr
  rcases hzero with hP | hQ
  · exact absurd hP (hno r (by linarith))
  · have g := X.Q_le_of_zero hQ s
    have d : |s - r| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have e := mul_le_mul_of_nonneg_left d hq.le
    linarith

private theorem exists_late_zero_Q (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) (N : ℝ) :
    ∃ z, N ≤ z ∧ X.Q z = 0 := by
  by_contra! hno
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hc : X.c = (X.p + X.q) / 2 := rfl
  obtain ⟨t, ht, hnot⟩ := hC.exists_not_within hL hε (max N 3 + 2)
  apply hnot
  intro s hs
  have hN : N ≤ max N 3 := le_max_left N 3
  have h3 : (3 : ℝ) ≤ max N 3 := le_max_right N 3
  have hs1 := hs.1
  refine ⟨X.slow_le_share (by linarith), ?_⟩
  by_contra! hbig
  have hδ : 0 < X.Q s - X.c := by linarith
  have hQ : X.Q s = X.c + (X.Q s - X.c) := by ring
  rcases X.burst_handoff (show 3 ≤ s by linarith) hδ hQ with
    ⟨z, u, hz, hu, e1, e2, e3, e4, -, -⟩ | ⟨u, z, hu, hz, e1, e2, e3, e4, -, -⟩
  · have hd : 0 < (X.Q s - X.c) / X.p := div_pos hδ hp
    exact hno z (by linarith) hz
  · have hd : 0 < (X.c + (X.Q s - X.c)) / X.q := div_pos (by linarith) hq
    exact hno z (by linarith) hz

theorem short_or_long (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) :
    (∃ t, 3 ≤ t ∧ X.Within t (X.c - X.D)) ∨
    ∃ B : Block X, ∃ x, 0 ≤ x ∧ x < X.D ∧ x + ε ≤ Y.b ∧
      1 - 2 * x / X.q ≤ B.z₅ - B.z₃ ∧ 2 * (X.c - x) / X.p - 2 ≤ B.z₅ - B.z₃ := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hc : X.c = (X.p + X.q) / 2 := rfl
  have hDp : X.D ≤ X.p / 2 := by
    unfold Pair.D
    exact min_le_right _ _
  have hDK : X.D ≤ X.K := by
    unfold Pair.D
    exact min_le_left _ _

  obtain ⟨u₀, hu₀, hPu₀⟩ := exists_late_zero_P hC hL hε 5
  obtain ⟨z, hz, hQz⟩ := exists_late_zero_Q hC hL hε u₀
  obtain ⟨u₂, hu₂, hPu₂⟩ := exists_late_zero_P hC hL hε z
  obtain ⟨u, hu, hPu, hulast⟩ :=
    exists_last_zero X.continuous_P (a := u₀) (b := z) ⟨u₀, ⟨le_rfl, hz⟩, hPu₀⟩
  obtain ⟨u₁, hu₁, hPu₁, hu₁first⟩ :=
    exists_first_zero X.continuous_P (a := z) (b := u₂) ⟨u₂, ⟨hu₂, le_rfl⟩, hPu₂⟩
  obtain ⟨hu0, huz⟩ := hu
  obtain ⟨hzu₁, hu₁2⟩ := hu₁

  have hnoP : ∀ r, u < r → r < u₁ → X.P r ≠ 0 := by
    intro r h1 h2 h0
    rcases le_total r z with hrz | hrz
    · have := hulast r ⟨by linarith, hrz⟩ h0
      linarith
    · have := hu₁first r ⟨hrz, by linarith⟩ h0
      linarith
  by_cases hshort : u₁ - u ≤ 1
  ·
    left
    refine ⟨z - 1 / 2, by linarith, ?_⟩
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    have hPs : X.P s ≤ X.p / 2 := by
      have g := X.P_le_of_zero hPu s
      have g₁ := X.P_le_of_zero hPu₁ s
      rcases le_total s u with hsu | hsu
      · rw [abs_of_nonpos (by linarith : s - u ≤ 0)] at g
        have e := mul_le_mul_of_nonneg_left (show -(s - u) ≤ 1 / 2 by linarith) hp.le
        linarith
      · rcases le_total u₁ s with hsu₁ | hsu₁
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u₁)] at g₁
          have e := mul_le_mul_of_nonneg_left (show s - u₁ ≤ 1 / 2 by linarith) hp.le
          linarith
        · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u)] at g
          rw [abs_of_nonpos (by linarith : s - u₁ ≤ 0)] at g₁
          have e := mul_le_mul_of_nonneg_left hshort hp.le
          linarith
    have hQs : X.Q s ≤ X.q / 2 := by
      have g := X.Q_le_of_zero hQz s
      have d : |s - z| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have e := mul_le_mul_of_nonneg_left d hq.le
      linarith
    exact ⟨by linarith, by linarith⟩
  ·
    have hlong : 1 < u₁ - u := not_le.1 hshort
    obtain ⟨z₃, hz₃, hQz₃, hz₃first⟩ :=
      exists_first_zero X.continuous_Q (a := u) (b := u₁) ⟨z, ⟨huz, hzu₁⟩, hQz⟩
    obtain ⟨z₅, hz₅, hQz₅, hz₅last⟩ :=
      exists_last_zero X.continuous_Q (a := u) (b := u₁) ⟨z, ⟨huz, hzu₁⟩, hQz⟩
    obtain ⟨huz₃, hz₃u₁⟩ := hz₃
    obtain ⟨huz₅, hz₅u₁⟩ := hz₅
    have hz₃₅ : z₃ ≤ z₅ := hz₅last z₃ ⟨huz₃, hz₃u₁⟩ hQz₃
    have hnear₃ : z₃ ≤ u + 1 := by
      by_contra! hfar
      obtain ⟨η, hη0, hη1, hη2⟩ := exists_pos_lt (show 0 < z₃ - u - 1 by linarith)
        (show 0 < u₁ - u - 1 by linarith)
      obtain ⟨r, hr, hzero⟩ := X.home (u + η) (by linarith)
      obtain ⟨hr1, hr2⟩ := hr
      rcases hzero with hP | hQ
      · exact hnoP r (by linarith) (by linarith) hP
      · have := hz₃first r ⟨by linarith, by linarith⟩ hQ
        linarith
    have hnear₅ : u₁ ≤ z₅ + 1 := by
      by_contra! hfar
      obtain ⟨η, hη0, hη1, hη2⟩ := exists_pos_lt (show 0 < u₁ - z₅ - 1 by linarith)
        (show 0 < u₁ - u - 1 by linarith)
      obtain ⟨r, hr, hzero⟩ := X.home (u₁ - η - 1) (by linarith)
      obtain ⟨hr1, hr2⟩ := hr
      rcases hzero with hP | hQ
      · exact hnoP r (by linarith) (by linarith) hP
      · have := hz₅last r ⟨by linarith, by linarith⟩ hQ
        linarith
    have hlow : ∀ s ∈ Set.Icc z₃ z₅, X.Q s ≤ X.q / 2 := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨r, hr, hzero⟩ := X.home (s - 1 / 2) (by linarith)
      obtain ⟨hr1, hr2⟩ := hr
      rcases hzero with hP | hQ
      · by_cases hru : r ≤ u
        · have g := X.Q_le_of_zero hQz₃ s
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - z₃)] at g
          have e := mul_le_mul_of_nonneg_left (show s - z₃ ≤ 1 / 2 by linarith) hq.le
          linarith
        · have hru₁ : u₁ ≤ r := by
            by_contra! hlt
            exact hnoP r (not_le.1 hru) hlt hP
          have g := X.Q_le_of_zero hQz₅ s
          rw [abs_of_nonpos (by linarith : s - z₅ ≤ 0)] at g
          have e := mul_le_mul_of_nonneg_left (show -(s - z₅) ≤ 1 / 2 by linarith) hq.le
          linarith
      · have g := X.Q_le_of_zero hQ s
        have d : |s - r| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        have e := mul_le_mul_of_nonneg_left d hq.le
        linarith

    obtain ⟨sh, hsh, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : z₃ - 1 / 2 ≤ z₃ - 1 / 2 + 1)) X.continuous_P.continuousOn
    obtain ⟨hsh1, hsh2⟩ := hsh
    have hmax' : ∀ s ∈ Set.Icc (z₃ - 1 / 2) (z₃ - 1 / 2 + 1), X.P s ≤ X.P sh :=
      fun s hs => isMaxOn_iff.1 hmax s hs
    have hQlow : ∀ s ∈ Set.Icc (z₃ - 1 / 2) (z₃ - 1 / 2 + 1), X.Q s ≤ X.q / 2 := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hs
      have g := X.Q_le_of_zero hQz₃ s
      have d : |s - z₃| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have e := mul_le_mul_of_nonneg_left d hq.le
      linarith
    have hx0 : 0 ≤ X.c - X.P sh := by
      have := X.slow_le_share (show 1 ≤ sh by linarith)
      linarith
    by_cases hD : X.D ≤ X.c - X.P sh
    ·
      left
      refine ⟨z₃ - 1 / 2, by linarith, fun s hs => ⟨?_, ?_⟩⟩
      · have := hmax' s hs
        linarith
      · have := hQlow s hs
        linarith
    ·
      have hD' : X.c - X.P sh < X.D := not_le.1 hD
      right
      have hW : X.Within (z₃ - 1 / 2) (X.c - (X.c - X.P sh)) := fun s hs =>
        ⟨by have := hmax' s hs; linarith, by have := hQlow s hs; linarith⟩
      obtain ⟨g, hg, hQg⟩ := hC.partner_burst (show 1 ≤ z₃ - 1 / 2 by linarith) hW (by linarith)
      have hb := Y.burst_le_b (show 3 ≤ g by linarith [hg.1])

      have hus : u ≤ sh := by
        by_contra! hlt
        have g' := X.P_le_of_zero hPu sh
        rw [abs_of_nonpos (by linarith : sh - u ≤ 0)] at g'
        have e := mul_le_mul_of_nonneg_left (show -(sh - u) ≤ 1 / 2 by linarith) hp.le
        linarith
      have hsu : sh ≤ u₁ := by
        by_contra! hlt
        have g' := X.P_le_of_zero hPu₁ sh
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ sh - u₁)] at g'
        have e := mul_le_mul_of_nonneg_left (show sh - u₁ ≤ 1 / 2 by linarith) hp.le
        linarith
      have hduty := X.duty_of_high_slow hPu hPu₁ hQz₃ hQz₅ hnear₃ hnear₅ (show 1 ≤ sh by linarith) hus hsu
        (lt_of_lt_of_le hD' hDK) (show X.P sh = X.c - (X.c - X.P sh) by ring)
      exact ⟨⟨u, u₁, z₃, z₅, by linarith, hPu, hPu₁, hQz₃, hQz₅, huz₃, hz₃₅, hz₅u₁, hnear₃, hnear₅, hlow⟩,
        X.c - X.P sh, hx0, hD', by linarith, hduty.1, hduty.2⟩

end Patrolling.OrderedPairs
