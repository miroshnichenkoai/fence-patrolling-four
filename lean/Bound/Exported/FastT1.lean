import Bound.OneOdd

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace Patrolling

theorem fastT1_neg_0 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-6) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (1 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_1 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 0 * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (0 + 0 * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_2 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-3) * u + (-1) * w) * d
      = 2 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (2 + (-4) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_3 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 3 * u + (-1) * w) * d
      = 0 * d + (-2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (0 + (-2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_4 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-6) * u + 0 * w) * d
      = 1 * d + 0 * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (1 + 0 * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_5 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (2 + (-3) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_6 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-3) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-3) * c + 3 * u + 0 * w) * d
      = 0 * d + (-3) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (0 + (-3) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_7 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + 0 * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (1 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_8 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + 0 * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (1 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_9 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_10 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_11 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_12 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_13 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_14 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 1 * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 1 * c + 3 * u + (-1) * w) * d
      = (1 / 2) * d + 1 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((1 / 2) + 1 * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_15 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 1 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 1 * c + (-3) * u + (-1) * w) * d
      = (3 / 2) * d + 1 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((3 / 2) + 1 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_16 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_17 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + (-3) * u + 0 * w) * d
      = (1 / 2) * d + 0 * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((1 / 2) + 0 * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_neg_18 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-4) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + (-4) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_19 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + 0 * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : (1 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastT1_neg_20 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-1) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-1) * c + 3 * u + (-1) * w) * d
      = (3 / 2) * d + (-1) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 3) := by linarith
  have y2 : 0 ≤ (1 / 3) - d := by linarith
  have key : ((3 / 2) + (-1) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastT1_root01 (S : Schedule 4) (h : Patrols S) (A0 A1 A2 A3 : Fin 4)
    (hall : ∀ i : Fin 4, A0 = i ∨ A1 = i ∨ A2 = i ∨ A3 = i) (c d u w : ℝ)
    (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d) (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3))
    (hu : u = c * d) (hw : w = c / d) (hL : S.L = 1 * c + 3 * u)
    (hv0 : S.v A0 = 1) (hv1 : S.v A1 = d) (hv2 : S.v A2 = d) (hv3 : S.v A3 = d) (N0 : ℝ)
    (hN0 : 0 ≤ N0) (t0 t1 : ℝ) (hl0 : N0 + (3 + 0 * c + 0 * u + 0 * w) ≤ t0) (h01 : t0 ≤ t1) (h10 : t1 ≤ t0 + 1)
    (hp0' : S.pos A0 t0 = 0) (hp1' : S.pos A1 t1 = 0) (hq : ∀ c u, t0 < u → u < t1 → S.pos c u ≠ 0) :
    False := by
  have hu0 : 0 < u := by rw [hu]; exact mul_pos (by linarith) hd0
  have hu1 : u ≤ (1 / 3) * c := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ (1 / 3) - d)]
  have hu2 : (1 / 3) * c ≤ u := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ d - (1 / 3))]
  have hw1 : 0 < w := by rw [hw]; exact div_pos (by linarith) hd0
  have hp0 : S.pos A0 t0 = 0 * c + 0 * u := by rw [hp0']; ring
  have hp1 : S.pos A1 t1 = 0 * c + 0 * u := by rw [hp1']; ring
  have hl1 : N0 + (3 + 0 * c + 0 * u + 0 * w) ≤ t1 := by linarith only [hl0, h01]
  obtain ⟨i, t2, ⟨hw2a, hw2b⟩, hp2⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
  have hl2 : N0 + (2 + 1 * c + 3 * u + 0 * w) ≤ t2 := by linarith only [hw2a, hl0]
  rcases hall i with hi | hi | hi | hi <;> subst hi
  · rcases le_total t2 t0 with ho2x | ho2p
    · linarith only [S.tr1 hv0 hp2 hp0 ho2x, hw2a, fastT1_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [S.tr2 hv0 hp0 hp2 ho2p, hw2b, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
  · rcases le_total t2 t1 with ho2x | ho2p
    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp2 hp1 ho2x, fastT1_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [h01, hw2b, S.tr2s hv1 hd0 hu hw hp1 hp2 ho2p, fastT1_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (2 + 0 * c + 3 * u + 0 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastT1_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastT1_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastT1_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv2 hd0 hu hw hp3 hp2 ho3x, fastT1_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastT1_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((5 / 2) + 0 * c + 0 * u + 0 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastT1_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [S.tr2 hv0 hp0 hp4 ho4p, hw4b, fastT1_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · linarith only [h10, S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x, hw4a, fastT1_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastT1_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · have hv4x := S.tr2s hv2 hd0 hu hw hp4 hp2 ho4x
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t4 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl4, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + ((3 / 2) + 1 * c + 0 * u + 0 * w) ≤ t5 := by linarith only [hw5a, hl4]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · linarith only [hw4a, S.tr1 hv0 hp5 hp0 ho5x, hw5a, fastT1_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw4b, hw5b, S.tr2 hv0 hp0 hp5 ho5p, fastT1_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · linarith only [hw5a, hw4a, h10, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, fastT1_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, h01, hw4b, fastT1_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t4 with ho5x | ho5p
            · linarith only [hw5a, S.tr1s hv2 hd0 hu hw hp5 hp4 ho5x, fastT1_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t2 with ho5x | ho5p
              · linarith only [hw5b, S.tr2s hv2 hd0 hu hw hp4 hp5 ho5p, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4x, hw5b, S.tr2s hv2 hd0 hu hw hp2 hp5 ho5p, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw5a, hw4a, hw3b, S.tr1s hv3 hd0 hu hw hp5 hp3 ho5x, fastT1_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw5b, S.tr2s hv3 hd0 hu hw hp3 hp5 ho5p, hw3a, hw4b, fastT1_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp2 hp4 ho4p, hw2a, fastT1_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr1s hv3 hd0 hu hw hp4 hp3 ho4x, hw4a, fastT1_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv3 hd0 hu hw hp3 hp4 ho4p, hw3a, fastT1_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (2 + 0 * c + 3 * u + 0 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastT1_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastT1_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastT1_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((5 / 2) + 0 * c + 0 * u + 0 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastT1_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [S.tr2 hv0 hp0 hp4 ho4p, hw4b, fastT1_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · linarith only [h10, S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x, hw4a, fastT1_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastT1_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr1s hv2 hd0 hu hw hp4 hp3 ho4x, hw4a, fastT1_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv2 hd0 hu hw hp3 hp4 ho4p, hw3a, fastT1_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · have hv4x := S.tr2s hv3 hd0 hu hw hp4 hp2 ho4x
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t4 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl4, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + ((3 / 2) + 1 * c + 0 * u + 0 * w) ≤ t5 := by linarith only [hw5a, hl4]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · linarith only [hw4a, S.tr1 hv0 hp5 hp0 ho5x, hw5a, fastT1_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw4b, hw5b, S.tr2 hv0 hp0 hp5 ho5p, fastT1_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · linarith only [hw5a, hw4a, h10, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, fastT1_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, h01, hw4b, fastT1_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw5a, hw4a, hw3b, S.tr1s hv2 hd0 hu hw hp5 hp3 ho5x, fastT1_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw5b, S.tr2s hv2 hd0 hu hw hp3 hp5 ho5p, hw3a, hw4b, fastT1_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t4 with ho5x | ho5p
            · linarith only [hw5a, S.tr1s hv3 hd0 hu hw hp5 hp4 ho5x, fastT1_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t2 with ho5x | ho5p
              · linarith only [hw5b, S.tr2s hv3 hd0 hu hw hp4 hp5 ho5p, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4x, hw5b, S.tr2s hv3 hd0 hu hw hp2 hp5 ho5p, fastT1_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp2 hp4 ho4p, hw2a, fastT1_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv3 hd0 hu hw hp3 hp2 ho3x, fastT1_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastT1_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]

theorem fastT1_noRoot (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1 / 3) ≤ d) (hd1 : d ≤ (1 / 3))
    (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d) (hv3 : S.v 3 = d)
    (hL1 : (1 + 3 * d) / 2 < S.L) (hL2 : S.L ≤ (51 / 100) * (1 + 3 * d)) (j : Fin 4) (hj : j ≠ 0) : NoRoot S 0 j := by
  have hs : (0 : ℝ) < 1 + 3 * d := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = S.L / (1 + 3 * d) := ⟨_, rfl⟩
  have hmul : c * (1 + 3 * d) = S.L := by rw [hcdef]; field_simp
  have hc0 : 1 / 2 < c := by rw [hcdef, lt_div_iff₀ hs]; linarith
  have hc1 : c ≤ (51 / 100) := by rw [hcdef, div_le_iff₀ hs]; exact hL2
  have hL : S.L = 1 * c + 3 * (c * d) := by linear_combination (-1 : ℝ) * hmul
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastT1_root01 S h 0 1 2 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv1 hv2 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastT1_root01 S h 0 2 1 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv2 hv1 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastT1_root01 S h 0 3 1 2 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv3 hv1 hv2 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩

end Patrolling
