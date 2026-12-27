import Bound.OrderedPairs.Blocks

namespace Patrolling.OrderedPairs

variable {X Y : Pair} {L ε : ℝ}

private theorem Pair.b_mul (X : Pair) : X.b * (2 * (X.p + X.q)) = X.p * (X.q - X.p) := by
  have hsum : 0 < X.p + X.q := by linarith [X.p_pos, X.q_pos]
  unfold Pair.b
  field_simp

private theorem Pair.K_mul (X : Pair) : X.K * (2 * (X.p + X.q)) = X.q * (X.q - X.p) := by
  have hsum : 0 < X.p + X.q := by linarith [X.p_pos, X.q_pos]
  unfold Pair.K
  field_simp

private theorem Pair.lt_of_b_pos (X : Pair) (h : 0 < X.b) : X.p < X.q := by
  have hp := X.p_pos
  have hq := X.q_pos
  have h1 : 0 < X.b * (2 * (X.p + X.q)) := mul_pos h (by linarith)
  rw [Pair.b_mul X] at h1
  have h2 : X.p * 0 < X.p * (X.q - X.p) := by linarith
  have h3 := lt_of_mul_lt_mul_left h2 hp.le
  linarith

private theorem Pair.w_mul_b (X : Pair) (lam : ℝ) :
    X.w lam * X.b = (1 / 2 - X.p / (2 * X.q)) * (X.b - lam) := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hsum : 0 < X.p + X.q := by linarith
  unfold Pair.w Pair.c Pair.b
  field_simp
  ring

theorem Pair.D_nonneg (X : Pair) : 0 ≤ X.D := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hK : 0 ≤ X.K := by
    have h : 0 * (2 * (X.p + X.q)) ≤ X.K * (2 * (X.p + X.q)) := by
      rw [Pair.K_mul X, zero_mul]
      exact mul_nonneg hq.le (by linarith)
    exact le_of_mul_le_mul_right h (by linarith)
  unfold Pair.D
  exact le_min hK (by linarith)

theorem Pair.b_le_D (X : Pair) : X.b ≤ X.D := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hsum : 0 < 2 * (X.p + X.q) := by linarith
  have hb := Pair.b_mul X
  unfold Pair.D
  refine le_min ?_ ?_
  · refine le_of_mul_le_mul_right ?_ hsum
    rw [hb, Pair.K_mul X]
    exact mul_le_mul_of_nonneg_right hpq (by linarith)
  · refine le_of_mul_le_mul_right ?_ hsum
    rw [hb]
    have h := mul_pos hp hp
    linarith

theorem short_bound (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) {t : ℝ} (ht : 3 ≤ t)
    (hS : X.Within t (X.c - X.D)) : X.D + ε ≤ Y.b := by
  have hD := X.D_nonneg
  obtain ⟨g, hg, hQ⟩ := hC.partner_burst (by linarith) hS (by linarith)
  have hb := Y.burst_le_b (show 3 ≤ g by linarith [hg.1])
  linarith

private theorem dip_shift {p q h a T : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hhp : h ≤ p) (hh : (q - p) / 2 ≤ h)
    (ha : a * (p + q) = q - h) (hT : T * (p + q) = q * (p + h)) :
    q - p ≤ a * (p + q) ∧ a ≤ 1 / 2 ∧ T = q * (1 - a) := by
  have hsum : 0 < p + q := by linarith
  refine ⟨by rw [ha]; linarith, ?_, ?_⟩
  · exact le_of_mul_le_mul_right (by rw [ha]; linarith) hsum
  · exact mul_right_cancel₀ hsum.ne' (by rw [hT]; linear_combination q * ha)

private theorem shift_lower {p q a : ℝ} (hp : 0 < p) (hpq : p < q) (ha : q - p ≤ a * (p + q)) :
    0 < a ∧ (q - p) / 2 < q * a := by
  have hsum : 0 < p + q := by linarith
  have hq : 0 < q := by linarith
  have ha0 : 0 < a := lt_of_mul_lt_mul_right (show 0 * (p + q) < a * (p + q) by linarith) hsum.le
  refine ⟨ha0, ?_⟩
  have h1 : q * (q - p) ≤ q * (a * (p + q)) := mul_le_mul_of_nonneg_left ha hq.le
  have h2 : 0 < (q - p) * (q - p) := mul_pos (by linarith) (by linarith)
  have h3 : (q - p) / 2 * (p + q) < q * a * (p + q) := by linarith
  exact lt_of_mul_lt_mul_right h3 hsum.le

private theorem dip_arith {p q b a₁ a₂ ρ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hb : b * (2 * (p + q)) = p * (q - p)) (ha₁ : q - p ≤ a₁ * (p + q))
    (hμ₁ : q * a₁ - (q - p) / 2 < b) (hμ₂ : q * a₂ - (q - p) / 2 < b) (hρ : q - 2 * b < q * ρ) :
    b * (1 - 2 * (ρ - a₁ - a₂)) < q * a₁ - (q - p) / 2 := by
  have hq : 0 < q := by linarith
  have hsum : 0 < p + q := by linarith
  have hne : p + q ≠ 0 := hsum.ne'
  obtain ⟨e, he⟩ : ∃ e, e * (p + q) = q - p := ⟨(q - p) / (p + q), by field_simp⟩
  have he0 : 0 < e := lt_of_mul_lt_mul_right (show 0 * (p + q) < e * (p + q) by linarith) hsum.le
  have he1 : e < 1 := lt_of_mul_lt_mul_right (show e * (p + q) < 1 * (p + q) by linarith) hsum.le
  have hea : e ≤ a₁ := le_of_mul_le_mul_right (by rw [he]; exact ha₁) hsum
  have hbe : b = p * e / 2 :=
    mul_right_cancel₀ (mul_pos two_pos hsum).ne' (by rw [hb]; linear_combination (-p) * he)
  subst hbe
  have hb0 : 0 < p * e / 2 := by linarith [mul_pos hp he0]

  have hqe : q * e ≤ q * a₁ := mul_le_mul_of_nonneg_left hea hq.le
  have h2p : 0 < 2 * p - q := lt_of_mul_lt_mul_left (show e * 0 < e * (2 * p - q) by linarith) he0.le

  have F1 := mul_lt_mul_of_pos_left hρ hb0
  have F2 := mul_lt_mul_of_pos_left hμ₂ hb0
  have hpe : p * e < p * 1 := mul_lt_mul_of_pos_left he1 hp
  have F3 : 0 ≤ (a₁ - e) * (q * (q - p * e)) :=
    mul_nonneg (sub_nonneg.2 hea) (mul_pos hq (by linarith)).le
  have c1 : 0 < p * p * (2 * p - q) := mul_pos (mul_pos hp hp) h2p
  have c2 : 0 < p * ((q - p) * (q - p)) := mul_pos hp (mul_pos (by linarith) (by linarith))
  have c3 : 0 < (q - p) * (q - p) * (q - p) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have he2 : p * (2 * q + 3 * p) * (e * (p + q)) = p * (2 * q + 3 * p) * (q - p) := by rw [he]
  have hQ : 0 < q ^ 2 - p * (q - p) - p * e * (2 * q + 3 * p) :=
    lt_of_mul_lt_mul_left
      (show (p + q) * 0 < (p + q) * (q ^ 2 - p * (q - p) - p * e * (2 * q + 3 * p)) by linarith) hsum.le
  have F4 := mul_pos he0 hQ
  have he3 : q * (e * (p + q)) = q * (q - p) := by rw [he]
  have key : q * (p * e / 2 * (1 - 2 * (ρ - a₁ - a₂))) < q * (q * a₁ - (q - p) / 2) := by linarith
  exact lt_of_mul_lt_mul_left key hq.le

private theorem high_at_visit (hC : Coupled Y X L) (hL : L = Y.c + X.c + ε) (hε : 0 < ε) (hb : X.b ≤ Y.b)
    {z : ℝ} (hz : 4 ≤ z) (hQ : Y.Q z = 0) : (Y.q - Y.p) / 2 ≤ Y.P z := by
  by_contra! hlow
  have hW := Y.dip_centre hQ hlow.le
  have hcY : Y.c = (Y.p + Y.q) / 2 := rfl
  have hp := Y.p_pos
  obtain ⟨g, hg, hg'⟩ := hC.partner_burst (by linarith) hW (by linarith)
  have hbX := X.burst_le_b (show 3 ≤ g by linarith [hg.1])
  have hbY : Y.b ≤ Y.p / 2 := by
    have h := Y.b_le_D
    unfold Pair.D at h
    exact h.trans (min_le_right _ _)
  linarith

private theorem burst_of_dip (hC : Coupled Y X L) (hL : L = Y.c + X.c + ε) (hε : 0 < ε) {t a : ℝ} (ht : 1 ≤ t)
    (ha : Y.q - Y.p ≤ a * (Y.p + Y.q)) (hW : Y.Within t (Y.q * (1 - a))) :
    ∃ g ∈ Set.Icc t (t + 1), X.c + (ε + (Y.q * a - (Y.q - Y.p) / 2)) ≤ X.Q g := by
  have hp := Y.p_pos
  have hq := Y.q_pos
  have hpq := Y.p_le_q
  have hcY : Y.c = (Y.p + Y.q) / 2 := rfl
  have h1 : Y.q * (Y.q - Y.p) ≤ Y.q * (a * (Y.p + Y.q)) := mul_le_mul_of_nonneg_left ha hq.le
  have h2 : 0 ≤ (Y.q - Y.p) * (Y.q - Y.p) := mul_self_nonneg _
  have h3 : (Y.q - Y.p) / 2 * (Y.p + Y.q) ≤ Y.q * a * (Y.p + Y.q) := by linarith
  have h4 : (Y.q - Y.p) / 2 ≤ Y.q * a := le_of_mul_le_mul_right h3 (by linarith)
  obtain ⟨g, hg, hg'⟩ := hC.partner_burst ht hW (by linarith)
  exact ⟨g, hg, by linarith⟩

private theorem end_after (hC : Coupled Y X L) (hL : L = Y.c + X.c + ε) (hε : 0 < ε) (hb : X.b ≤ Y.b)
    {z u₁ : ℝ} (hz : 4 ≤ z) (hQ : Y.Q z = 0) (hP : Y.P u₁ = 0) (h1 : z ≤ u₁) (h2 : u₁ ≤ z + 1) :
    ∃ a g, Y.q - Y.p ≤ a * (Y.p + Y.q) ∧ a ≤ 1 / 2 ∧ g ∈ Set.Icc (z - a) (z - a + 1) ∧
      X.c + (ε + (Y.q * a - (Y.q - Y.p) / 2)) ≤ X.Q g := by
  have hp := Y.p_pos
  have hq := Y.q_pos
  have hpq := Y.p_le_q
  have hsum : 0 < Y.p + Y.q := by linarith
  have hne : Y.p + Y.q ≠ 0 := hsum.ne'
  have hh := high_at_visit hC hL hε hb hz hQ
  have hhp : Y.P z ≤ Y.p := by
    have h := Y.P_le_of_zero hP z
    rw [abs_of_nonpos (by linarith : z - u₁ ≤ 0)] at h
    have e := mul_le_mul_of_nonneg_left (show -(z - u₁) ≤ 1 by linarith) hp.le
    linarith
  have hW := Y.dip_after hQ hP h1 h2 hh
  have ha : (Y.q - Y.P z) / (Y.p + Y.q) * (Y.p + Y.q) = Y.q - Y.P z := by field_simp
  have hT : Y.q * (Y.p + Y.P z) / (Y.p + Y.q) * (Y.p + Y.q) = Y.q * (Y.p + Y.P z) := by field_simp
  generalize (Y.q - Y.P z) / (Y.p + Y.q) = a at ha hW
  generalize Y.q * (Y.p + Y.P z) / (Y.p + Y.q) = T at hT hW
  obtain ⟨ha1, ha2, hTa⟩ := dip_shift hp hpq hhp hh ha hT
  rw [hTa] at hW
  obtain ⟨g, hg, hg'⟩ := burst_of_dip hC hL hε (show 1 ≤ z - a by linarith) ha1 hW
  exact ⟨a, g, ha1, ha2, hg, hg'⟩

private theorem end_before (hC : Coupled Y X L) (hL : L = Y.c + X.c + ε) (hε : 0 < ε) (hb : X.b ≤ Y.b)
    {z u : ℝ} (hz : 4 ≤ z) (hQ : Y.Q z = 0) (hP : Y.P u = 0) (h1 : u ≤ z) (h2 : z ≤ u + 1) :
    ∃ a g, Y.q - Y.p ≤ a * (Y.p + Y.q) ∧ a ≤ 1 / 2 ∧ g ∈ Set.Icc (z + a - 1) (z + a - 1 + 1) ∧
      X.c + (ε + (Y.q * a - (Y.q - Y.p) / 2)) ≤ X.Q g := by
  have hp := Y.p_pos
  have hq := Y.q_pos
  have hpq := Y.p_le_q
  have hsum : 0 < Y.p + Y.q := by linarith
  have hne : Y.p + Y.q ≠ 0 := hsum.ne'
  have hh := high_at_visit hC hL hε hb hz hQ
  have hhp : Y.P z ≤ Y.p := by
    have h := Y.P_le_of_zero hP z
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ z - u)] at h
    have e := mul_le_mul_of_nonneg_left (show z - u ≤ 1 by linarith) hp.le
    linarith
  have hW := Y.dip_before hQ hP h1 h2 hh
  have ha : (Y.q - Y.P z) / (Y.p + Y.q) * (Y.p + Y.q) = Y.q - Y.P z := by field_simp
  have hT : Y.q * (Y.p + Y.P z) / (Y.p + Y.q) * (Y.p + Y.q) = Y.q * (Y.p + Y.P z) := by field_simp
  generalize (Y.q - Y.P z) / (Y.p + Y.q) = a at ha hW
  generalize Y.q * (Y.p + Y.P z) / (Y.p + Y.q) = T at hT hW
  obtain ⟨ha1, ha2, hTa⟩ := dip_shift hp hpq hhp hh ha hT
  rw [hTa] at hW
  have ha0 : 0 ≤ a := le_of_mul_le_mul_right (show 0 * (Y.p + Y.q) ≤ a * (Y.p + Y.q) by linarith) hsum
  obtain ⟨g, hg, hg'⟩ := burst_of_dip hC hL hε (show 1 ≤ z + a - 1 by linarith) ha1 hW
  exact ⟨a, g, ha1, ha2, hg, hg'⟩

theorem no_short_long (hC : Coupled X Y L) (hL : L = X.c + Y.c + ε) (hε : 0 < ε) (hb : X.b ≤ Y.b)
    (B : Block Y) {x : ℝ} (hx : 0 ≤ x) (hxb : x + ε ≤ X.b) (hρ : 1 - 2 * x / Y.q ≤ B.z₅ - B.z₃) : False := by
  have hC' := hC.symm
  have hL' : L = Y.c + X.c + ε := by linarith
  have hp := X.p_pos
  have hq := X.q_pos
  have hp' := Y.p_pos
  have hq' := Y.q_pos
  have hcY : Y.c = (Y.p + Y.q) / 2 := rfl
  have hXb : 0 < X.b := by linarith
  have hYb : 0 < Y.b := by linarith
  have hpq' : Y.p < Y.q := Pair.lt_of_b_pos Y hYb
  have hz₃ : 4 ≤ B.z₃ := by linarith [B.late, B.u_le]
  have hz₅ : 4 ≤ B.z₅ := by linarith [B.z_le]

  obtain ⟨a₁, g₁, ha₁, ha₁', hg₁, hb₁⟩ := end_before hC' hL' hε hb hz₃ B.Qz₃ B.Pu B.u_le B.near₃
  obtain ⟨a₂, g₂, ha₂, ha₂', hg₂, hb₂⟩ := end_after hC' hL' hε hb hz₅ B.Qz₅ B.Pu₁ B.le_u₁ B.near₅
  obtain ⟨ha₁0, hqa₁⟩ := shift_lower hp' hpq' ha₁
  obtain ⟨ha₂0, hqa₂⟩ := shift_lower hp' hpq' ha₂
  have hg₁3 : 3 ≤ g₁ := by linarith [hg₁.1]
  have hg₂3 : 3 ≤ g₂ := by linarith [hg₂.1]
  have hl₁ := X.burst_le_b hg₁3
  have hl₂ := X.burst_le_b hg₂3

  obtain ⟨μ₁, hμ₁⟩ : ∃ μ, μ = Y.q * a₁ - (Y.q - Y.p) / 2 := ⟨_, rfl⟩
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ, μ = Y.q * a₂ - (Y.q - Y.p) / 2 := ⟨_, rfl⟩
  have hμ₁0 : 0 < μ₁ := by linarith
  have hμ₂0 : 0 < μ₂ := by linarith

  have hγ : Y.c / Y.q * Y.q = Y.c := by field_simp
  have hγ2 : 1 / 2 < Y.c / Y.q := by
    rw [lt_div_iff₀ hq']
    linarith
  have hzone : ∀ a : ℝ, (Y.q - Y.p) / 2 < Y.q * a → 1 - Y.c / Y.q < a := by
    intro a ha
    have e : (1 - Y.c / Y.q) * Y.q = Y.q - Y.c / Y.q * Y.q := by ring
    refine lt_of_mul_lt_mul_right ?_ hq'.le
    rw [e, hγ]
    linarith
  have hcl := B.cluster hC' hL' hε (t₁ := B.z₃ + a₁ - 1) (t₂ := B.z₅ - a₂)
    (by linarith [hzone a₁ hqa₁]) (by linarith [B.z_le]) (by linarith [B.z_le])
    (by linarith [hzone a₂ hqa₂]) hg₁ hg₂ (by linarith) (by linarith)
  have hwε : X.w ε < 1 / 2 := by
    unfold Pair.w
    have hcX : X.c = (X.p + X.q) / 2 := rfl
    have h1 : 1 / 2 < (X.c + ε) / X.q := by
      rw [lt_div_iff₀ hq]
      linarith
    have h2 : 0 < ε / X.p := div_pos hε hp
    linarith

  obtain ⟨m, hm1, hm2, hmc⟩ : ∃ m, m ≤ μ₁ ∧ m ≤ μ₂ ∧ (m = μ₁ ∨ m = μ₂) :=
    ⟨min μ₁ μ₂, min_le_left _ _, min_le_right _ _, min_choice _ _⟩
  have hm0 : 0 < m := by rcases hmc with h | h <;> linarith
  have hgap : g₂ - g₁ ≤ X.w (ε + m) := by
    have habs := abs_le.1 hcl
    have hfar : 0 < 2 * (ε + m) / X.q := div_pos (by linarith) hq
    rcases le_total g₁ g₂ with h | h
    · rcases X.burst_gap (lam := ε + m) (by linarith) hg₁3 h (by linarith) (by linarith) with h' | h'
      · exact h'
      · linarith [habs.1]
    · rcases X.burst_gap (lam := ε + m) (by linarith) hg₂3 h (by linarith) (by linarith) with h' | h'
      · linarith
      · linarith [habs.2]
  have hρa : B.z₅ - B.z₃ - a₁ - a₂ ≤ X.w (ε + m) := by linarith [hg₁.2, hg₂.1]

  have hwb := Pair.w_mul_b X (ε + m)
  have hA : 0 < X.p / (2 * X.q) := div_pos hp (by linarith)
  generalize X.w (ε + m) = W at hwb hρa
  generalize X.p / (2 * X.q) = A at hwb hA
  have k1 : 0 ≤ A * (X.b - (ε + m)) := mul_nonneg hA.le (by linarith)
  have k2 : ε + m ≤ X.b * (1 - 2 * W) := by linarith
  have k3 : 0 < 1 - 2 * W := lt_of_mul_lt_mul_left (show X.b * 0 < X.b * (1 - 2 * W) by linarith) hXb.le
  have k4 : 0 ≤ (Y.b - X.b) * (1 - 2 * W) := mul_nonneg (by linarith) k3.le
  have hf : m < Y.b * (1 - 2 * W) := by linarith

  have hE : 2 * x / Y.q * Y.q = 2 * x := by field_simp
  have hρ' : Y.q - 2 * Y.b < Y.q * (B.z₅ - B.z₃) := by
    have h := mul_le_mul_of_nonneg_left hρ hq'.le
    have e : Y.q * (1 - 2 * x / Y.q) = Y.q - 2 * x / Y.q * Y.q := by ring
    rw [e, hE] at h
    linarith
  have hmono : Y.b * (1 - 2 * W) ≤ Y.b * (1 - 2 * (B.z₅ - B.z₃ - a₁ - a₂)) :=
    mul_le_mul_of_nonneg_left (by linarith) hYb.le
  have hμ₁b : Y.q * a₁ - (Y.q - Y.p) / 2 < Y.b := by linarith
  have hμ₂b : Y.q * a₂ - (Y.q - Y.p) / 2 < Y.b := by linarith
  rcases hmc with h | h
  · have hg := dip_arith hp' hpq' (Pair.b_mul Y) ha₁ hμ₁b hμ₂b hρ'
    linarith
  · have hg := dip_arith hp' hpq' (Pair.b_mul Y) ha₂ hμ₂b hμ₁b hρ'
    have e : B.z₅ - B.z₃ - a₂ - a₁ = B.z₅ - B.z₃ - a₁ - a₂ := by ring
    rw [e] at hg
    linarith

theorem pairs_bound (X Y : Pair) (L : ℝ) (hC : Coupled X Y L) : L ≤ X.c + Y.c := by
  by_contra! hlt
  obtain ⟨ε, hε, hL⟩ : ∃ ε, 0 < ε ∧ L = X.c + Y.c + ε := ⟨L - X.c - Y.c, by linarith, by ring⟩
  have hL' : L = Y.c + X.c + ε := by linarith

  rcases le_total X.b Y.b with hb | hb
  · rcases short_or_long hC.symm hL' hε with ⟨t, ht, hS⟩ | ⟨B, x, hx, -, hxb, h1, -⟩
    · have hSY := short_bound hC.symm hL' hε ht hS
      linarith [Y.b_le_D]
    · exact no_short_long hC hL hε hb B hx hxb h1
  · rcases short_or_long hC hL hε with ⟨t, ht, hS⟩ | ⟨B, x, hx, -, hxb, h1, -⟩
    · have hSX := short_bound hC hL hε ht hS
      linarith [X.b_le_D]
    · exact no_short_long hC.symm hL' hε hb B hx hxb h1

end Patrolling.OrderedPairs
