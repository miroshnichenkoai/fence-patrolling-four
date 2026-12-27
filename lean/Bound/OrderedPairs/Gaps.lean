import Bound.OrderedPairs.Bursts

namespace Patrolling.OrderedPairs

namespace Pair

variable (X : Pair)

private theorem zero_far {lam s y : ℝ} (h : X.c + lam ≤ X.Q s) (hy : X.Q y = 0) :
    (X.c + lam) / X.q ≤ |s - y| := by
  have hq : 0 < X.q := X.q_pos
  have hq0 : X.q ≠ 0 := hq.ne'
  have hle := X.Q_le_of_zero hy s
  by_contra! hlt
  have h1 : X.q * |s - y| < X.q * ((X.c + lam) / X.q) := mul_lt_mul_of_pos_left hlt hq
  have h2 : X.q * ((X.c + lam) / X.q) = X.c + lam := by field_simp
  linarith

private theorem zero_far_left {lam s y : ℝ} (h : X.c + lam ≤ X.Q s) (hy : X.Q y = 0) (hys : y ≤ s) :
    y + (X.c + lam) / X.q ≤ s := by
  have h1 := X.zero_far h hy
  rw [abs_of_nonneg (by linarith)] at h1
  linarith

private theorem zero_far_right {lam s y : ℝ} (h : X.c + lam ≤ X.Q s) (hy : X.Q y = 0) (hsy : s ≤ y) :
    s + (X.c + lam) / X.q ≤ y := by
  have h1 := X.zero_far h hy
  rw [abs_of_nonpos (by linarith)] at h1
  linarith

private theorem low_far {lam s r : ℝ} (h : X.c + lam ≤ X.Q s) (hr : X.Q r ≤ X.p / 2) :
    1 / 2 + lam / X.q ≤ |s - r| := by
  have hq : 0 < X.q := X.q_pos
  have hq0 : X.q ≠ 0 := hq.ne'
  have hlip := X.lipQ s r
  have habs := le_abs_self (X.Q s - X.Q r)
  have hc : X.c = (X.p + X.q) / 2 := rfl
  by_contra! hlt
  have h1 : X.q * |s - r| < X.q * (1 / 2 + lam / X.q) := mul_lt_mul_of_pos_left hlt hq
  have h2 : X.q * (lam / X.q) = lam := by field_simp
  have h3 : X.q * (1 / 2 + lam / X.q) = X.q / 2 + X.q * (lam / X.q) := by ring
  linarith

private theorem handoff_level {lam s : ℝ} (hlam : 0 < lam) (hs : 3 ≤ s) (h : X.c + lam ≤ X.Q s) :
    (∃ z u, X.Q z = 0 ∧ X.P u = 0 ∧ z + (X.c + lam) / X.q ≤ s ∧ s + lam / X.p ≤ u ∧ u ≤ s + 1 / 2 ∧ u ≤ z + 1 ∧
      (∀ r, z < r → r < u → X.P r ≠ 0) ∧ ∀ r, z < r → r ≤ s → X.Q r ≠ 0) ∨
    (∃ u z, X.P u = 0 ∧ X.Q z = 0 ∧ u + lam / X.p ≤ s ∧ s - 1 / 2 ≤ u ∧ s + (X.c + lam) / X.q ≤ z ∧ z ≤ u + 1 ∧
      (∀ r, u < r → r < z → X.P r ≠ 0) ∧ ∀ r, s ≤ r → r < z → X.Q r ≠ 0) := by
  have hq : 0 < X.q := X.q_pos
  have hp : 0 < X.p := X.p_pos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = X.Q s - X.c := ⟨_, rfl⟩
  have hδlam : lam ≤ δ := by linarith
  have hQ : X.Q s = X.c + δ := by linarith
  have e1 : (X.c + δ) / X.q = (X.c + lam) / X.q + (δ - lam) / X.q := by ring
  have e2 : δ / X.p = lam / X.p + (δ - lam) / X.p := by ring
  have n1 : 0 ≤ (δ - lam) / X.q := div_nonneg (by linarith) hq.le
  have n2 : 0 ≤ (δ - lam) / X.p := div_nonneg (by linarith) hp.le
  rcases X.burst_handoff hs (by linarith) hQ with
    ⟨z, u, hz, hu, k1, k2, k3, k4, k5, k6⟩ | ⟨u, z, hu, hz, k1, k2, k3, k4, k5, k6⟩
  · exact Or.inl ⟨z, u, hz, hu, by linarith, by linarith, k3, k4, k5, k6⟩
  · exact Or.inr ⟨u, z, hu, hz, by linarith, k2, by linarith, k4, k5, k6⟩

theorem burst_gap {lam s₁ s₂ : ℝ} (hlam : 0 < lam) (hs : 3 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h₁ : X.c + lam ≤ X.Q s₁) (h₂ : X.c + lam ≤ X.Q s₂) :
    s₂ - s₁ ≤ X.w lam ∨ 1 + 2 * lam / X.q ≤ s₂ - s₁ := by
  have hq : 0 < X.q := X.q_pos
  have hp : 0 < X.p := X.p_pos
  have hq0 : X.q ≠ 0 := hq.ne'
  have hw : X.w lam = 1 - (X.c + lam) / X.q - lam / X.p := rfl
  have hf2 : 2 * lam / X.q = 2 * (lam / X.q) := by ring
  have hc : X.c = (X.p + X.q) / 2 := rfl
  have ha : (X.c + lam) / X.q = 1 / 2 + X.p / (2 * X.q) + lam / X.q := by
    rw [hc]
    field_simp
    ring
  have hpq : 0 < X.p / (2 * X.q) := div_pos hp (by linarith)
  have he : 0 < lam / X.p := div_pos hlam hp
  have hf : 0 < lam / X.q := div_pos hlam hq
  rw [hw, hf2]
  by_cases hzero : ∃ y, s₁ ≤ y ∧ y ≤ s₂ ∧ X.Q y = 0
  ·
    obtain ⟨y, hy1, hy2, hy⟩ := hzero
    right
    have k1 := X.zero_far_right h₁ hy hy1
    have k2 := X.zero_far_left h₂ hy hy2
    linarith
  · replace hzero : ∀ y, s₁ ≤ y → y ≤ s₂ → X.Q y ≠ 0 := fun y h1 h2 h0 => hzero ⟨y, h1, h2, h0⟩
    rcases X.handoff_level hlam hs h₁ with
      ⟨z₁, u₁, hz₁, hu₁, a1, a2, a3, a4, a5, a6⟩ | ⟨u₁, z₁, hu₁, hz₁, a1, a2, a3, a4, a5, a6⟩
    · rcases X.handoff_level hlam (hs.trans h12) h₂ with
        ⟨z₂, u₂, hz₂, hu₂, b1, b2, b3, b4, b5, b6⟩ | ⟨u₂, z₂, hu₂, hz₂, b1, b2, b3, b4, b5, b6⟩
      ·
        left
        have hz21 : z₂ ≤ z₁ := by
          by_contra! hlt
          have hz2s : z₂ ≤ s₁ := by
            by_contra! hgt
            exact hzero z₂ hgt.le (by linarith) hz₂
          exact a6 z₂ hlt hz2s hz₂
        linarith
      ·
        right
        have hu12 : u₁ ≤ u₂ := by
          by_contra! hlt
          exact a5 u₂ (by linarith) hlt hu₂
        obtain ⟨u, hu, v, hv, huv⟩ := X.meet (u₁ - 1 / 2) (by linarith)
        have hPu : X.P u ≤ X.p / 2 := by
          have k := X.P_le_of_zero hu₁ u
          have d : |u - u₁| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have k2 := mul_le_mul_of_nonneg_left d hp.le
          linarith
        have hQv : X.Q v ≤ X.p / 2 := by
          rw [← huv]
          exact hPu
        have f1 := X.low_far h₁ hQv
        have f2 := X.low_far h₂ hQv
        have g1 : s₁ + (1 / 2 + lam / X.q) ≤ v := by
          rcases le_abs.1 f1 with k | k
          · exfalso
            linarith [hv.1]
          · linarith
        have g2 : v + (1 / 2 + lam / X.q) ≤ s₂ := by
          rcases le_abs.1 f2 with k | k
          · linarith
          · exfalso
            linarith [hv.2]
        linarith
    · rcases X.handoff_level hlam (hs.trans h12) h₂ with
        ⟨z₂, u₂, hz₂, hu₂, b1, b2, b3, b4, b5, b6⟩ | ⟨u₂, z₂, hu₂, hz₂, b1, b2, b3, b4, b5, b6⟩
      ·
        exfalso
        have hz2s : z₂ ≤ s₁ := by
          by_contra! hgt
          exact hzero z₂ hgt.le (by linarith) hz₂
        have k := X.zero_far_left h₁ hz₂ hz2s
        exact b5 u₁ (by linarith) (by linarith) hu₁
      ·
        left
        have hz21 : z₂ ≤ z₁ := by
          by_contra! hlt
          have hsz : s₂ ≤ z₁ := by
            by_contra! hgt
            exact hzero z₁ (by linarith) hgt.le hz₁
          exact b6 z₁ hsz hlt hz₁
        linarith

private theorem w_nonneg {lam s : ℝ} (hs : 3 ≤ s) (h : X.c + lam ≤ X.Q s) : 0 ≤ X.w lam := by
  have hq : 0 < X.q := X.q_pos
  have hp : 0 < X.p := X.p_pos
  have hq0 : X.q ≠ 0 := hq.ne'
  have hp0 : X.p ≠ 0 := hp.ne'
  have hpq0 : X.p + X.q ≠ 0 := (by linarith : (0 : ℝ) < X.p + X.q).ne'
  have hb := X.burst_le_b hs
  have hlamb : lam ≤ X.b := by linarith
  have hbdef : X.b = X.p * (X.q - X.p) / (2 * (X.p + X.q)) := rfl
  have hbmul : X.b * (2 * (X.p + X.q)) = X.p * (X.q - X.p) := by
    rw [hbdef]
    field_simp
  have hmul : lam * (2 * (X.p + X.q)) ≤ X.p * (X.q - X.p) := by
    rw [← hbmul]
    exact mul_le_mul_of_nonneg_right hlamb (by linarith)
  have hA : (X.c + lam) / X.q * X.q = X.c + lam := by field_simp
  have hE : lam / X.p * X.p = lam := by field_simp
  have hc : X.c = (X.p + X.q) / 2 := rfl
  have hw : X.w lam = 1 - (X.c + lam) / X.q - lam / X.p := rfl
  rw [hw]
  by_contra! hneg
  have hpq : 0 < X.p * X.q := mul_pos hp hq
  have h3 := mul_lt_mul_of_pos_right hneg hpq
  have h4 : (1 - (X.c + lam) / X.q - lam / X.p) * (X.p * X.q)
      = X.p * X.q - (X.c + lam) / X.q * X.q * X.p - lam / X.p * X.p * X.q := by ring
  rw [h4, hA, hE, hc] at h3
  nlinarith

private theorem one_cluster_aux {lam α β : ℝ} (hlam : 0 < lam) (hα : 3 ≤ α)
    (hI : ∀ t, α < t → t < β → ∃ g ∈ Set.Icc t (t + 1), X.c + lam ≤ X.Q g)
    {t₁ t₂ g g' : ℝ} (ht₁ : α < t₁) (ht₂ : t₂ < β) (hg : t₁ ≤ g) (hg' : g' ≤ t₂ + 1)
    (hb : X.c + lam ≤ X.Q g) (hb' : X.c + lam ≤ X.Q g') : g' - g ≤ X.w lam := by
  have hq : 0 < X.q := X.q_pos
  have hp : 0 < X.p := X.p_pos
  have hq0 : X.q ≠ 0 := hq.ne'
  have h3g : 3 ≤ g := by linarith
  have hw0 : 0 ≤ X.w lam := X.w_nonneg h3g hb
  have hf : 0 < lam / X.q := div_pos hlam hq
  have hf2 : 2 * lam / X.q = 2 * (lam / X.q) := by ring
  have hwhalf : X.w lam < 1 / 2 := by
    have hw : X.w lam = 1 - (X.c + lam) / X.q - lam / X.p := rfl
    have hc : X.c = (X.p + X.q) / 2 := rfl
    have ha : (X.c + lam) / X.q = 1 / 2 + X.p / (2 * X.q) + lam / X.q := by
      rw [hc]
      field_simp
      ring
    have hpq : 0 < X.p / (2 * X.q) := div_pos hp (by linarith)
    have he : 0 < lam / X.p := div_pos hlam hp
    linarith
  by_contra! hgap
  have hgg : g ≤ g' := by linarith
  have hfar : 1 + 2 * (lam / X.q) ≤ g' - g := by
    rcases X.burst_gap hlam h3g hgg hb hb' with k | k
    · linarith
    · rw [hf2] at k
      exact k

  have hc1 : IsCompact (Set.Icc g (g + X.w lam) ∩ X.Q ⁻¹' Set.Ici (X.c + lam)) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage X.continuous_Q)
  obtain ⟨m₁, hm₁, hmax⟩ := hc1.exists_isGreatest ⟨g, ⟨le_refl g, by linarith⟩, hb⟩

  have hc2 : IsCompact (Set.Icc (g + (1 + 2 * (lam / X.q))) g' ∩ X.Q ⁻¹' Set.Ici (X.c + lam)) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage X.continuous_Q)
  obtain ⟨m₂, hm₂, hmin⟩ := hc2.exists_isLeast ⟨g', ⟨by linarith, le_refl g'⟩, hb'⟩
  have hm₁b : X.c + lam ≤ X.Q m₁ := hm₁.2
  have hm₂b : X.c + lam ≤ X.Q m₂ := hm₂.2
  have hm₁l : g ≤ m₁ := hm₁.1.1
  have hm₁r : m₁ ≤ g + X.w lam := hm₁.1.2
  have hm₂l : g + (1 + 2 * (lam / X.q)) ≤ m₂ := hm₂.1.1
  have hm₂r : m₂ ≤ g' := hm₂.1.2

  have hnone : ∀ r, m₁ < r → r < m₂ → X.Q r < X.c + lam := by
    intro r hr1 hr2
    by_contra! hbr
    have hgr : g ≤ r := by linarith
    have hwr : X.w lam < r - g := by
      by_contra! hle
      have hx : r ∈ Set.Icc g (g + X.w lam) ∩ X.Q ⁻¹' Set.Ici (X.c + lam) := ⟨⟨hgr, by linarith⟩, hbr⟩
      have := hmax hx
      linarith
    have hfarr : 1 + 2 * (lam / X.q) ≤ r - g := by
      rcases X.burst_gap hlam h3g hgr hb hbr with k | k
      · linarith
      · rw [hf2] at k
        exact k
    have hx : r ∈ Set.Icc (g + (1 + 2 * (lam / X.q))) g' ∩ X.Q ⁻¹' Set.Ici (X.c + lam) :=
      ⟨⟨by linarith, by linarith⟩, hbr⟩
    have := hmin hx
    linarith

  have hm12 : 1 < m₂ - m₁ := by
    rcases X.burst_gap hlam (by linarith) (by linarith) hm₁b hm₂b with k | k
    · linarith
    · rw [hf2] at k
      linarith

  obtain ⟨r, hr, hbr⟩ := hI ((m₁ + m₂ - 1) / 2) (by linarith) (by linarith)
  have := hnone r (by linarith [hr.1]) (by linarith [hr.2])
  linarith

theorem one_cluster {lam α β : ℝ} (hlam : 0 < lam) (hα : 3 ≤ α)
    (hI : ∀ t, α < t → t < β → ∃ g ∈ Set.Icc t (t + 1), X.c + lam ≤ X.Q g)
    {t₁ t₂ g₁ g₂ : ℝ} (ht₁ : α < t₁) (ht₁' : t₁ < β) (ht₂ : α < t₂) (ht₂' : t₂ < β)
    (hg₁ : g₁ ∈ Set.Icc t₁ (t₁ + 1)) (hg₂ : g₂ ∈ Set.Icc t₂ (t₂ + 1))
    (hb₁ : X.c + lam ≤ X.Q g₁) (hb₂ : X.c + lam ≤ X.Q g₂) : |g₁ - g₂| ≤ X.w lam := by
  rcases le_total g₁ g₂ with h | h
  · rw [abs_of_nonpos (by linarith)]
    have := X.one_cluster_aux hlam hα hI ht₁ ht₂' hg₁.1 hg₂.2 hb₁ hb₂
    linarith
  · rw [abs_of_nonneg (by linarith)]
    exact X.one_cluster_aux hlam hα hI ht₂ ht₁' hg₂.1 hg₁.2 hb₂ hb₁

end Pair

end Patrolling.OrderedPairs
