import Bound.OrderedPairs.Basic

namespace Patrolling.OrderedPairs

namespace Pair

variable (X : Pair)

private theorem dip_params {p q h a T : ℝ} (hp : 0 < p) (hpq : p ≤ q) (h0 : 0 ≤ h) (hhp : h ≤ p)
    (hh : (q - p) / 2 ≤ h) (ha : a * (p + q) = q - h) (hT : T * (p + q) = q * (p + h)) :
    0 ≤ a ∧ a ≤ 1 / 2 ∧ T = q * (1 - a) ∧ T = h + p * a ∧ (p + h) / 2 ≤ T := by
  have hsum : 0 < p + q := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_of_mul_le_mul_right (by rw [ha]; linarith) hsum
  · exact le_of_mul_le_mul_right (by rw [ha]; linarith) hsum
  · exact mul_right_cancel₀ hsum.ne' (by rw [hT]; linear_combination q * ha)
  · exact mul_right_cancel₀ hsum.ne' (by rw [hT]; linear_combination (-p) * ha)
  · refine le_of_mul_le_mul_right ?_ hsum
    rw [hT]
    nlinarith [mul_nonneg (add_nonneg hp.le h0) (sub_nonneg.2 hpq)]

theorem dip_after {z u₁ : ℝ} (hQ : X.Q z = 0) (hP : X.P u₁ = 0) (h1 : z ≤ u₁) (h2 : u₁ ≤ z + 1)
    (hh : (X.q - X.p) / 2 ≤ X.P z) :
    X.Within (z - (X.q - X.P z) / (X.p + X.q)) (X.q * (X.p + X.P z) / (X.p + X.q)) := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hne : X.p + X.q ≠ 0 := by linarith
  have hz : X.P z ≤ X.p * (u₁ - z) := by
    have h := X.P_le_of_zero hP z
    rwa [abs_of_nonpos (by linarith : z - u₁ ≤ 0), neg_sub] at h
  have hzp : X.P z ≤ X.p := by
    have e := mul_le_mul_of_nonneg_left (show u₁ - z ≤ 1 by linarith) hp.le
    linarith
  have ha : (X.q - X.P z) / (X.p + X.q) * (X.p + X.q) = X.q - X.P z := by field_simp
  have hT : X.q * (X.p + X.P z) / (X.p + X.q) * (X.p + X.q) = X.q * (X.p + X.P z) := by field_simp
  generalize (X.q - X.P z) / (X.p + X.q) = a at ha ⊢
  generalize X.q * (X.p + X.P z) / (X.p + X.q) = T at hT ⊢
  obtain ⟨ha0, ha2, hT1, hT2, hT3⟩ := dip_params hp hpq (X.P_nonneg z) hzp hh ha hT
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  constructor
  · rcases le_total s z with hsz | hsz
    ·
      have h := X.lipP s z
      have d : |s - z| ≤ a := abs_le.2 ⟨by linarith, by linarith⟩
      have e := mul_le_mul_of_nonneg_left d hp.le
      linarith [le_abs_self (X.P s - X.P z)]
    · rcases le_total s u₁ with hsu | hsu
      ·
        have h := X.lipP s z
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - z)] at h
        have g := X.P_le_of_zero hP s
        rw [abs_of_nonpos (by linarith : s - u₁ ≤ 0)] at g
        have e := mul_le_mul_of_nonneg_left (show u₁ - z ≤ 1 by linarith) hp.le
        linarith [le_abs_self (X.P s - X.P z)]
      ·
        have g := X.P_le_of_zero hP s
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u₁)] at g
        have e1 := mul_le_mul_of_nonneg_left (show s - u₁ ≤ 1 - a - (u₁ - z) by linarith) hp.le
        have e2 := mul_nonneg (sub_nonneg.2 hpq) (show (0 : ℝ) ≤ 1 - a by linarith)
        linarith [X.P_nonneg z]
  · have h := X.Q_le_of_zero hQ s
    have d : |s - z| ≤ 1 - a := abs_le.2 ⟨by linarith, by linarith⟩
    have e := mul_le_mul_of_nonneg_left d hq.le
    linarith

theorem dip_before {z u : ℝ} (hQ : X.Q z = 0) (hP : X.P u = 0) (h1 : u ≤ z) (h2 : z ≤ u + 1)
    (hh : (X.q - X.p) / 2 ≤ X.P z) :
    X.Within (z + (X.q - X.P z) / (X.p + X.q) - 1) (X.q * (X.p + X.P z) / (X.p + X.q)) := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hpq := X.p_le_q
  have hne : X.p + X.q ≠ 0 := by linarith
  have hz : X.P z ≤ X.p * (z - u) := by
    have h := X.P_le_of_zero hP z
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ z - u)] at h
  have hzp : X.P z ≤ X.p := by
    have e := mul_le_mul_of_nonneg_left (show z - u ≤ 1 by linarith) hp.le
    linarith
  have ha : (X.q - X.P z) / (X.p + X.q) * (X.p + X.q) = X.q - X.P z := by field_simp
  have hT : X.q * (X.p + X.P z) / (X.p + X.q) * (X.p + X.q) = X.q * (X.p + X.P z) := by field_simp
  generalize (X.q - X.P z) / (X.p + X.q) = a at ha ⊢
  generalize X.q * (X.p + X.P z) / (X.p + X.q) = T at hT ⊢
  obtain ⟨ha0, ha2, hT1, hT2, hT3⟩ := dip_params hp hpq (X.P_nonneg z) hzp hh ha hT
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  constructor
  · rcases le_total z s with hsz | hsz
    ·
      have h := X.lipP s z
      have d : |s - z| ≤ a := abs_le.2 ⟨by linarith, by linarith⟩
      have e := mul_le_mul_of_nonneg_left d hp.le
      linarith [le_abs_self (X.P s - X.P z)]
    · rcases le_total u s with hsu | hsu
      ·
        have h := X.lipP s z
        rw [abs_of_nonpos (by linarith : s - z ≤ 0)] at h
        have g := X.P_le_of_zero hP s
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u)] at g
        have e := mul_le_mul_of_nonneg_left (show z - u ≤ 1 by linarith) hp.le
        linarith [le_abs_self (X.P s - X.P z)]
      ·
        have g := X.P_le_of_zero hP s
        rw [abs_of_nonpos (by linarith : s - u ≤ 0)] at g
        have e1 := mul_le_mul_of_nonneg_left (show u - s ≤ 1 - a - (z - u) by linarith) hp.le
        have e2 := mul_nonneg (sub_nonneg.2 hpq) (show (0 : ℝ) ≤ 1 - a by linarith)
        linarith [X.P_nonneg z]
  · have h := X.Q_le_of_zero hQ s
    have d : |s - z| ≤ 1 - a := abs_le.2 ⟨by linarith, by linarith⟩
    have e := mul_le_mul_of_nonneg_left d hq.le
    linarith

theorem dip_centre {z : ℝ} (hQ : X.Q z = 0) (hh : X.P z ≤ (X.q - X.p) / 2) : X.Within (z - 1 / 2) (X.q / 2) := by
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  have d : |s - z| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  constructor
  · have h := X.lipP s z
    have e := mul_le_mul_of_nonneg_left d X.p_pos.le
    linarith [le_abs_self (X.P s - X.P z)]
  · have h := X.Q_le_of_zero hQ s
    have e := mul_le_mul_of_nonneg_left d X.q_pos.le
    linarith

theorem duty_of_high_slow {u u₁ z₃ z₅ s x : ℝ} (hu : X.P u = 0) (hu₁ : X.P u₁ = 0) (hz₃ : X.Q z₃ = 0)
    (hz₅ : X.Q z₅ = 0) (h3 : z₃ ≤ u + 1) (h5 : u₁ ≤ z₅ + 1) (hs : 1 ≤ s) (hus : u ≤ s) (hsu : s ≤ u₁)
    (hx : x < X.K) (hP : X.P s = X.c - x) :
    1 - 2 * x / X.q ≤ z₅ - z₃ ∧ 2 * (X.c - x) / X.p - 2 ≤ z₅ - z₃ := by
  have hp := X.p_pos
  have hq := X.q_pos
  have hsum : 0 < X.p + X.q := by linarith
  have hc : X.c = (X.p + X.q) / 2 := rfl
  have hK : X.K * (2 * (X.p + X.q)) = X.q * (X.q - X.p) := by
    unfold K
    field_simp
  have hE : 2 * x / X.q * X.q = 2 * x := by field_simp
  have hG : 2 * (X.c - x) / X.p * X.p = 2 * (X.c - x) := by field_simp
  generalize 2 * x / X.q = E at hE ⊢
  generalize 2 * (X.c - x) / X.p = G at hG ⊢

  have gu := X.P_le_of_zero hu s
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - u)] at gu
  have gu₁ := X.P_le_of_zero hu₁ s
  rw [abs_of_nonpos (by linarith : s - u₁ ≤ 0)] at gu₁
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, w, hw, hrw⟩ := X.meet (s - 1 / 2) (by linarith)
    have dr : |s - r| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hPr : X.P s - X.p * (1 / 2) ≤ X.P r := by
      have h := X.lipP s r
      have e := mul_le_mul_of_nonneg_left dr hp.le
      linarith [le_abs_self (X.P s - X.P r)]

    have hQw : X.q * ((1 - E) / 2) ≤ X.Q w := by linarith
    have g3 := X.Q_le_of_zero hz₃ w
    have g5 := X.Q_le_of_zero hz₅ w

    have key : ¬ (X.p + X.q) / 2 - x ≤ X.p * (1 + E / 2) := by
      intro bound
      have t1 := mul_le_mul_of_nonneg_left bound hq.le
      have t2 := mul_pos (sub_pos.2 hx) hsum
      have hE' : X.p * (E * X.q) = X.p * (2 * x) := by rw [hE]
      linarith
    by_cases hw3 : w ≤ z₃
    · exfalso
      rw [abs_of_nonpos (by linarith : w - z₃ ≤ 0)] at g3
      have t : (1 - E) / 2 ≤ -(w - z₃) := le_of_mul_le_mul_left (hQw.trans g3) hq
      have e := mul_le_mul_of_nonneg_left (show s - u ≤ 1 + E / 2 by linarith [hw.1]) hp.le
      exact key (by linarith)
    · have hw3' : z₃ < w := not_le.1 hw3
      by_cases hw5 : z₅ ≤ w
      · exfalso
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w - z₅)] at g5
        have t : (1 - E) / 2 ≤ w - z₅ := le_of_mul_le_mul_left (hQw.trans g5) hq
        have e := mul_le_mul_of_nonneg_left (show -(s - u₁) ≤ 1 + E / 2 by linarith [hw.2]) hp.le
        exact key (by linarith)
      · have hw5' : w < z₅ := not_le.1 hw5
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ w - z₃)] at g3
        rw [abs_of_nonpos (by linarith : w - z₅ ≤ 0)] at g5
        have t3 : (1 - E) / 2 ≤ w - z₃ := le_of_mul_le_mul_left (hQw.trans g3) hq
        have t5 : (1 - E) / 2 ≤ -(w - z₅) := le_of_mul_le_mul_left (hQw.trans g5) hq
        linarith
  · have hGle : G ≤ u₁ - u := le_of_mul_le_mul_right (by linarith) hp
    linarith

end Pair

end Patrolling.OrderedPairs
