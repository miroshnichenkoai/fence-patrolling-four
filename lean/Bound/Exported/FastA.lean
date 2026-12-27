import Bound.OneOdd

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace Patrolling

theorem fastA_neg_0 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-6) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_1 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 0 * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + 0 * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_2 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-3) * u + (-1) * w) * d
      = 2 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-4) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_3 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 3 * u + (-1) * w) * d
      = 0 * d + (-2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_4 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + 0 * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_5 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 0 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-1) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_6 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 1 * c + 0 * u + (-1) * w) * d
      = 0 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_7 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + 3 * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-3) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_8 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-3) * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-3) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_9 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_10 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-7 / 2) * c + 3 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-7 / 2) * c + 3 * u + 0 * w) * d
      = (5 / 4) * d + (-7 / 2) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 4) + (-7 / 2) * c + 3 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_11 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-5 / 2) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-5 / 2) * c + (-3) * u + 0 * w) * d
      = (3 / 4) * d + (-5 / 2) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 4) + (-5 / 2) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_12 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + 6 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + 6 * u + (-1) * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + 6 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + 6 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_13 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-1 / 2) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-1 / 2) * c + (-6) * u + (-1) * w) * d
      = (7 / 4) * d + (-1 / 2) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((7 / 4) + (-1 / 2) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_14 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (7 / 2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (7 / 2) * c + 3 * u + (-1) * w) * d
      = (1 / 4) * d + (7 / 2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 4) + (7 / 2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_15 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (5 / 2) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (5 / 2) * c + (-3) * u + (-1) * w) * d
      = (7 / 4) * d + (5 / 2) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((7 / 4) + (5 / 2) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_16 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + 2 * c + 3 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 2 * c + 3 * u + (-1) * w) * d
      = 2 * d + 2 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + 2 * c + 3 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_17 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + 4 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 4 * c + (-3) * u + (-1) * w) * d
      = 0 * d + 4 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + 4 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_18 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-6) * c + 6 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-6) * c + 6 * u + 0 * w) * d
      = 1 * d + (-6) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-6) * c + 6 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_19 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-6) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-6) * c + (-6) * u + 0 * w) * d
      = 1 * d + (-6) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-6) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_20 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_21 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_22 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_23 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_24 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_25 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_26 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + 0 * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + (-1) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_27 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-3) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-3) * c + 0 * u + 0 * w) * d
      = (3 / 2) * d + (-3) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 2) + (-3) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_28 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_29 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-4) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + (-4) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_30 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 5 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_31 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-2) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + 0 * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_32 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-6) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + 0 * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_33 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + (-1) * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-1) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_34 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-3) * c + 7 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-3) * c + 7 * u + (-1) * w) * d
      = (5 / 2) * d + (-3) * (c * d) + 7 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 2) + (-3) * c + 7 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_35 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_36 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-4) * u + (-1) * w) * d
      = 1 * d + (-3) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-3) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_37 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + 0 * c + 7 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 0 * c + 7 * u + (-1) * w) * d
      = 2 * d + 0 * (c * d) + 7 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + 0 * c + 7 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_38 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-1) * u + (-1) * w) * d
      = 1 * d + 0 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + 0 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_39 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-2) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_40 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-3) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-3) * c + (-3) * u + 0 * w) * d
      = 0 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-3) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_41 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 2 * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 2 * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + 2 * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + 2 * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_42 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + (-6) * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-1) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_43 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + 2 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + 2 * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + 2 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 2) + 2 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_44 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + (-3) * u + (-1) * w) * d
      = 1 * d + 2 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + 2 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_45 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-6) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_46 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 3 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_47 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 6 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 6 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-2) * c + 6 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_48 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + 0 * u + 0 * w) * d
      = (5 / 2) * d + (-5) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 2) + (-5) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_49 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-5) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-5) * c + (-1) * u + 0 * w) * d
      = 1 * d + (-5) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-5) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_50 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-6) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-6) * c + 0 * u + 0 * w) * d
      = 0 * d + (-6) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-6) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_51 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-6) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-6) * c + (-1) * u + 0 * w) * d
      = (5 / 2) * d + (-6) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 2) + (-6) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_52 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 0 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_53 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-4) * c + 6 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-4) * c + 6 * u + (-1) * w) * d
      = (5 / 2) * d + (-4) * (c * d) + 6 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((5 / 2) + (-4) * c + 6 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_54 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_55 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-3) * u + (-1) * w) * d
      = 1 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-4) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_56 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 6 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 6 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 6 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-1) * c + 6 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_57 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + 0 * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_58 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-6) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-4) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_59 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-6) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-6) * c + (-3) * u + (-1) * w) * d
      = 3 * d + (-6) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (3 + (-6) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_60 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-5) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_61 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 6 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 6 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (1 + (-4) * c + 6 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_62 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-5) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_63 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + 0 * u + (-1) * w) * d
      = 2 * d + (-3) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (2 + (-3) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastA_neg_64 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 0 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 0 * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + 0 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 2) + 0 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_65 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    0 + 3 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 3 * c + 0 * u + (-1) * w) * d
      = 0 * d + 3 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : (0 + 3 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_neg_66 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 4 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 4 * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + 4 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - 0 := by linarith
  have y2 : 0 ≤ (1 / 7) - d := by linarith
  have key : ((3 / 2) + 4 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastA_root01 (S : Schedule 4) (h : Patrols S) (A0 A1 A2 A3 : Fin 4)
    (hall : ∀ i : Fin 4, A0 = i ∨ A1 = i ∨ A2 = i ∨ A3 = i) (c d u w : ℝ)
    (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d) (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7))
    (hu : u = c * d) (hw : w = c / d) (hL : S.L = 1 * c + 3 * u)
    (hv0 : S.v A0 = 1) (hv1 : S.v A1 = d) (hv2 : S.v A2 = d) (hv3 : S.v A3 = d) (N0 : ℝ)
    (hN0 : 0 ≤ N0) (t0 t1 : ℝ) (hl0 : N0 + (3 + 0 * c + 0 * u + 0 * w) ≤ t0) (h01 : t0 ≤ t1) (h10 : t1 ≤ t0 + 1)
    (hp0' : S.pos A0 t0 = 0) (hp1' : S.pos A1 t1 = 0) (hq : ∀ c u, t0 < u → u < t1 → S.pos c u ≠ 0) :
    False := by
  have hu0 : 0 < u := by rw [hu]; exact mul_pos (by linarith) hd0
  have hu1 : u ≤ (1 / 7) * c := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ (1 / 7) - d)]
  have hu2 : 0 * c ≤ u := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ d - 0)]
  have hw1 : 0 < w := by rw [hw]; exact div_pos (by linarith) hd0
  have hp0 : S.pos A0 t0 = 0 * c + 0 * u := by rw [hp0']; ring
  have hp1 : S.pos A1 t1 = 0 * c + 0 * u := by rw [hp1']; ring
  have hl1 : N0 + (3 + 0 * c + 0 * u + 0 * w) ≤ t1 := by linarith only [hl0, h01]
  obtain ⟨i, t2, ⟨hw2a, hw2b⟩, hp2⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
  have hl2 : N0 + (2 + 1 * c + 3 * u + 0 * w) ≤ t2 := by linarith only [hw2a, hl0]
  rcases hall i with hi | hi | hi | hi <;> subst hi
  · rcases le_total t2 t0 with ho2x | ho2p
    · linarith only [S.tr1 hv0 hp2 hp0 ho2x, hw2a, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [S.tr2 hv0 hp0 hp2 ho2p, hw2b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
  · rcases le_total t2 t1 with ho2x | ho2p
    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp2 hp1 ho2x, fastA_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [h01, hw2b, S.tr2s hv1 hd0 hu hw hp1 hp2 ho2p, fastA_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (2 + 1 * c + 0 * u + 0 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastA_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastA_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv2 hd0 hu hw hp3 hp2 ho3x, fastA_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastA_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((11 / 4) + (1 / 2) * c + (-3) * u + 0 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastA_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · have hv4p := S.tr2 hv0 hp0 hp4 ho4p
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-3) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + (2 + 1 * c + (-3) * u + 0 * w) ≤ t5 := by linarith only [hw5a, hl0]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · have hv5x := S.tr1 hv0 hp5 hp0 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((5 / 2) + 0 * c + 0 * u + 0 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1 hv0 hp6 hp5 ho6x, hw6a, hv5x, fastA_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t0 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp0 ho6x, S.tr2 hv0 hp5 hp6 ho6p, hw5a, fastA_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t6 t4 with ho6x | ho6p
                    · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastA_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw6b, fastA_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, h10, fastA_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw6b, fastA_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · have hv6x := S.tr2s hv2 hd0 hu hw hp6 hp2 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((3 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · have hv7x := S.tr1 hv0 hp7 hp5 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + (-4) * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + (1 + 2 * c + (-7) * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl5]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [hw8a, hv7x, S.tr2 hv0 hp8 hp7 ho8x, fastA_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t5 with ho8x | ho8p
                          · linarith only [hw7a, hw6a, hv5x, S.tr2 hv0 hp8 hp5 ho8x, S.tr1 hv0 hp7 hp8 ho8p, fastA_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [S.tr1 hv0 hp5 hp8 ho8p, hw8b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t4 with ho8x | ho8p
                              · linarith only [hv5x, hw8b, S.tr2 hv0 hp0 hp8 ho8p, fastA_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1 hv0 hp4 hp8 ho8p, hv4p, hv5x, hw8b, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t1 with ho8x | ho8p
                        · have hv8x := S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + ((1 / 2) + 2 * c + 0 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl7]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [hw9a, S.tr2 hv0 hp9 hp7 ho9x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t5 with ho9x | ho9p
                              · linarith only [hw9b, S.tr1 hv0 hp7 hp9 ho9p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t0 with ho9x | ho9p
                                · linarith only [S.tr1 hv0 hp5 hp9 ho9p, hv7x, hw9b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hv5x, hv7x, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv4p, hv5x, hv7x, hw9b, S.tr2 hv0 hp4 hp9 ho9p, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · have hv9x := S.tr1s hv1 hd0 hu hw hp9 hp8 ho9x
                              obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + (-3) * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                              have hl10 : N0 + (1 + 2 * c + (-6) * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl5]
                              rcases hall i with hi | hi | hi | hi <;> subst hi
                              · rcases le_total t10 t7 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hv7x, S.tr2 hv0 hp10 hp7 ho10x, hw10a, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr2 hv0 hp10 hp7 ho10x, hs10, h01, hv5x, hv7x, fastA_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t5 with ho10x | ho10p
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hw7a, hw6a, hv5x, S.tr2 hv0 hp10 hp5 ho10x, S.tr1 hv0 hp7 hp10 ho10p, fastA_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [h01, hv5x, S.tr2 hv0 hp10 hp5 ho10x, hs10, fastA_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t0 with ho10x | ho10p
                                    · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                      · linarith only [S.tr1 hv0 hp5 hp10 ho10p, hw10b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [S.tr1 hv0 hp5 hp10 ho10p, hw10b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t4 with ho10x | ho10p
                                      · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                        · linarith only [hw10b, S.tr2 hv0 hp0 hp10 ho10p, hv5x, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv5x, hw10b, hs10, hv8x, hv9x, hw9a, hw7a, hw6a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                        · linarith only [hv5x, hw10b, S.tr1 hv0 hp4 hp10 ho10p, hv4p, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv5x, hw10b, S.tr1 hv0 hp4 hp10 ho10p, hv4p, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t10 t9 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hw8b, hv9x, S.tr2s hv1 hd0 hu hw hp10 hp9 ho10x, hw10a, fastA_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv8x, hv9x, S.tr2s hv1 hd0 hu hw hp10 hp9 ho10x, hs10, fastA_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hw6a, hv5x, hw8b, S.tr2s hv1 hd0 hu hw hp10 hp8 ho10x, S.tr1s hv1 hd0 hu hw hp9 hp10 ho10p, hw9a, hw7a, fastA_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv8x, S.tr2s hv1 hd0 hu hw hp10 hp8 ho10x, hs10, fastA_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                      · linarith only [hw6a, hv5x, hw10b, S.tr1s hv1 hd0 hu hw hp8 hp10 ho10p, hv9x, hw9a, hw7a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw6a, hv5x, hw10b, S.tr1s hv1 hd0 hu hw hp8 hp10 ho10p, hv9x, hw9a, hw7a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                      · linarith only [hv5x, hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, hv8x, hv9x, hw9a, hw7a, hw6a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hv5x, hw10b, hs10, hv8x, hv9x, hw9a, hw7a, hw6a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t10 t6 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hw5a, hw6b, S.tr2s hv2 hd0 hu hw hp10 hp6 ho10x, hw10a, fastA_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr2s hv2 hd0 hu hw hp10 hp6 ho10x, hs10, h01, hw2b, hv6x, fastA_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t2 with ho10x | ho10p
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp6 hp10 ho10p, fastA_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp6 hp10 ho10p, fastA_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hv5x, hw10b, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, fastA_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv5x, hw10b, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, fastA_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t10 t3 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, hw10a, hw5a, fastA_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [h01, hw3b, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, hs10, fastA_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hv5x, hw10b, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hw3a, fastA_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv5x, hw10b, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hw3a, fastA_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [hw9b, S.tr2s hv1 hd0 hu hw hp8 hp9 ho9p, hw8a, hv7x, fastA_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [h01, hv5x, hv7x, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastA_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hw7a, S.tr2s hv2 hd0 hu hw hp9 hp6 ho9x, fastA_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp6 hp9 ho9p, hw6a, fastA_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw2a, hv5x, hv7x, hw9b, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, fastA_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · linarith only [hw7a, hw6a, hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hw9a, fastA_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw3a, hv5x, hv7x, hw9b, S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, fastA_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, hv5x, hw8b, fastA_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp6 ho8x, hw8a, hw5a, hw6b, fastA_neg_34 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, S.tr1s hv2 hd0 hu hw hp6 hp8 ho8p, hw6a, hw2b, fastA_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp8 ho8p, hw2a, hv5x, hw8b, fastA_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, hw5a, hw3b, fastA_neg_37 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, hv5x, hw8b, fastA_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp5 hp7 ho7p, hw5a, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastA_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2 hv0 hp4 hp7 ho7p, hv4p, hw2b, hv6x, hw7b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw6a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, fastA_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hv6x, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, hw2b, fastA_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [hw7a, S.tr1s hv2 hd0 hu hw hp7 hp6 ho7x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp6 hp7 ho7p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp2 hp7 ho7p, hv6x, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw6a, hw3b, S.tr1s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv3 hd0 hu hw hp3 hp7 ho7p, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                · have hv6p := S.tr1s hv2 hd0 hu hw hp2 hp6 ho6p
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((3 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [hw2a, hv5x, S.tr1 hv0 hp7 hp5 ho7x, hw7a, hv6p, fastA_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw7a, hv6p, hw2a, S.tr1 hv0 hp7 hp0 ho7x, fastA_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, hw4b, fastA_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                        · have hv7p := S.tr2 hv0 hp4 hp7 ho7p
                          obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl8 : N0 + ((1 / 2) + 2 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t8 t5 with ho8x | ho8p
                            · linarith only [hv4p, hv5x, S.tr2 hv0 hp8 hp5 ho8x, hw8a, hv7p, fastA_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t0 with ho8x | ho8p
                              · linarith only [hw8a, hv7p, hv4p, S.tr1 hv0 hp8 hp0 ho8x, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t8 t4 with ho8x | ho8p
                                · linarith only [hw8a, hv7p, S.tr2 hv0 hp8 hp4 ho8x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t8 t7 with ho8x | ho8p
                                  · linarith only [S.tr2 hv0 hp8 hp7 ho8x, hw8a, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1 hv0 hp7 hp8 ho8p, hw8b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, hw8a, fastA_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw6b, hw7b, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastA_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t2 with ho8x | ho8p
                            · linarith only [hw8a, hw7a, hv6p, S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, fastA_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t6 with ho8x | ho8p
                              · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp6 ho8x, S.tr1s hv2 hd0 hu hw hp2 hp8 ho8p, hw2a, hw6b, fastA_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw7b, hw8b, S.tr1s hv2 hd0 hu hw hp6 hp8 ho8p, fastA_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t3 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, hw3b, S.tr2s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, fastA_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw6b, hw7b, hw8b, S.tr1s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, fastA_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, hv6p, fastA_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [h01, hw6b, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, fastA_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t2 with ho7x | ho7p
                    · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp2 ho7x, hw7a, hv6p, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t6 with ho7x | ho7p
                      · linarith only [hw7a, S.tr1s hv2 hd0 hu hw hp7 hp6 ho7x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp6 hp7 ho7p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw3b, S.tr1s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, hv6p, hw2a, fastA_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv3 hd0 hu hw hp3 hp7 ho7p, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastA_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t4 with ho5x | ho5p
              · linarith only [hw5b, S.tr2 hv0 hp0 hp5 ho5p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4p, hw5b, S.tr2 hv0 hp4 hp5 ho5p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · linarith only [h10, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, hw5a, fastA_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [h01, hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastA_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp5 hp2 ho5x, hw5a, fastA_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw2a, hw5b, S.tr1s hv2 hd0 hu hw hp2 hp5 ho5p, fastA_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp5 hp3 ho5x, hw5a, fastA_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw3a, hw5b, S.tr1s hv3 hd0 hu hw hp3 hp5 ho5p, fastA_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · linarith only [h10, S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x, hw4a, fastA_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastA_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp4 hp2 ho4x, hw4a, fastA_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp2 hp4 ho4p, hw2a, fastA_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp4 hp3 ho4x, hw4a, fastA_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp3 hp4 ho4p, hw3a, fastA_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (2 + 1 * c + 0 * u + 0 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastA_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastA_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((11 / 4) + (1 / 2) * c + (-3) * u + 0 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastA_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · have hv4p := S.tr2 hv0 hp0 hp4 ho4p
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-3) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + (2 + 1 * c + (-3) * u + 0 * w) ≤ t5 := by linarith only [hw5a, hl0]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · have hv5x := S.tr1 hv0 hp5 hp0 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((5 / 2) + 0 * c + 0 * u + 0 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1 hv0 hp6 hp5 ho6x, hw6a, hv5x, fastA_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t0 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp0 ho6x, S.tr2 hv0 hp5 hp6 ho6p, hw5a, fastA_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t6 t4 with ho6x | ho6p
                    · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastA_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw6b, fastA_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, h10, fastA_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw6b, fastA_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastA_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · have hv6x := S.tr2s hv3 hd0 hu hw hp6 hp2 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((3 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · have hv7x := S.tr1 hv0 hp7 hp5 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + (-4) * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + (1 + 2 * c + (-7) * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl5]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [hw8a, hv7x, S.tr2 hv0 hp8 hp7 ho8x, fastA_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t5 with ho8x | ho8p
                          · linarith only [hw7a, hw6a, hv5x, S.tr2 hv0 hp8 hp5 ho8x, S.tr1 hv0 hp7 hp8 ho8p, fastA_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [S.tr1 hv0 hp5 hp8 ho8p, hw8b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t4 with ho8x | ho8p
                              · linarith only [hv5x, hw8b, S.tr2 hv0 hp0 hp8 ho8p, fastA_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1 hv0 hp4 hp8 ho8p, hv4p, hv5x, hw8b, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t1 with ho8x | ho8p
                        · have hv8x := S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + ((1 / 2) + 2 * c + 0 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl7]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [hw9a, S.tr2 hv0 hp9 hp7 ho9x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t5 with ho9x | ho9p
                              · linarith only [hw9b, S.tr1 hv0 hp7 hp9 ho9p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t0 with ho9x | ho9p
                                · linarith only [S.tr1 hv0 hp5 hp9 ho9p, hv7x, hw9b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hv5x, hv7x, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv4p, hv5x, hv7x, hw9b, S.tr2 hv0 hp4 hp9 ho9p, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · have hv9x := S.tr1s hv1 hd0 hu hw hp9 hp8 ho9x
                              obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + (-3) * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                              have hl10 : N0 + (1 + 2 * c + (-6) * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl5]
                              rcases hall i with hi | hi | hi | hi <;> subst hi
                              · rcases le_total t10 t7 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hv7x, S.tr2 hv0 hp10 hp7 ho10x, hw10a, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr2 hv0 hp10 hp7 ho10x, hs10, h01, hv5x, hv7x, fastA_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t5 with ho10x | ho10p
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hw7a, hw6a, hv5x, S.tr2 hv0 hp10 hp5 ho10x, S.tr1 hv0 hp7 hp10 ho10p, fastA_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [h01, hv5x, S.tr2 hv0 hp10 hp5 ho10x, hs10, fastA_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t0 with ho10x | ho10p
                                    · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                      · linarith only [S.tr1 hv0 hp5 hp10 ho10p, hw10b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [S.tr1 hv0 hp5 hp10 ho10p, hw10b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t4 with ho10x | ho10p
                                      · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                        · linarith only [hw10b, S.tr2 hv0 hp0 hp10 ho10p, hv5x, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv5x, hw10b, hs10, hv8x, hv9x, hw9a, hw7a, hw6a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                        · linarith only [hv5x, hw10b, S.tr1 hv0 hp4 hp10 ho10p, hv4p, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv5x, hw10b, S.tr1 hv0 hp4 hp10 ho10p, hv4p, fastA_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t10 t9 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hw8b, hv9x, S.tr2s hv1 hd0 hu hw hp10 hp9 ho10x, hw10a, fastA_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv8x, hv9x, S.tr2s hv1 hd0 hu hw hp10 hp9 ho10x, hs10, fastA_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hw6a, hv5x, hw8b, S.tr2s hv1 hd0 hu hw hp10 hp8 ho10x, S.tr1s hv1 hd0 hu hw hp9 hp10 ho10p, hw9a, hw7a, fastA_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv8x, S.tr2s hv1 hd0 hu hw hp10 hp8 ho10x, hs10, fastA_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                      · linarith only [hw6a, hv5x, hw10b, S.tr1s hv1 hd0 hu hw hp8 hp10 ho10p, hv9x, hw9a, hw7a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw6a, hv5x, hw10b, S.tr1s hv1 hd0 hu hw hp8 hp10 ho10p, hv9x, hw9a, hw7a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                      · linarith only [hv5x, hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, hv8x, hv9x, hw9a, hw7a, hw6a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hv5x, hw10b, hs10, hv8x, hv9x, hw9a, hw7a, hw6a, fastA_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t10 t3 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, hw10a, hw5a, fastA_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [h01, hw3b, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, hs10, fastA_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hv5x, hw10b, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hw3a, fastA_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv5x, hw10b, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hw3a, fastA_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t10 t6 with ho10x | ho10p
                                · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                  · linarith only [hw5a, hw6b, S.tr2s hv3 hd0 hu hw hp10 hp6 ho10x, hw10a, fastA_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr2s hv3 hd0 hu hw hp10 hp6 ho10x, hs10, h01, hw2b, hv6x, fastA_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t2 with ho10x | ho10p
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp6 hp10 ho10p, fastA_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp6 hp10 ho10p, fastA_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases quiet_side S hq (hp10.trans (by ring)) with hs10 | hs10
                                    · linarith only [hv5x, hw10b, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, fastA_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv5x, hw10b, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, fastA_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [hw9b, S.tr2s hv1 hd0 hu hw hp8 hp9 ho9p, hw8a, hv7x, fastA_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [h01, hv5x, hv7x, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastA_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · linarith only [hw7a, hw6a, hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hw9a, fastA_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw3a, hv5x, hv7x, hw9b, S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, fastA_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hw7a, S.tr2s hv3 hd0 hu hw hp9 hp6 ho9x, fastA_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp6 hp9 ho9p, hw6a, fastA_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw2a, hv5x, hv7x, hw9b, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, fastA_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, hv5x, hw8b, fastA_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, hw5a, hw3b, fastA_neg_37 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, hv5x, hw8b, fastA_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp6 ho8x, hw8a, hw5a, hw6b, fastA_neg_34 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, S.tr1s hv3 hd0 hu hw hp6 hp8 ho8p, hw6a, hw2b, fastA_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp8 ho8p, hw2a, hv5x, hw8b, fastA_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp5 hp7 ho7p, hw5a, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastA_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2 hv0 hp4 hp7 ho7p, hv4p, hw2b, hv6x, hw7b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw6a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, fastA_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hv6x, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, hw2b, fastA_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw6a, hw3b, S.tr1s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv2 hd0 hu hw hp3 hp7 ho7p, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [hw7a, S.tr1s hv3 hd0 hu hw hp7 hp6 ho7x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp6 hp7 ho7p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp2 hp7 ho7p, hv6x, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                · have hv6p := S.tr1s hv3 hd0 hu hw hp2 hp6 ho6p
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((3 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [hw2a, hv5x, S.tr1 hv0 hp7 hp5 ho7x, hw7a, hv6p, fastA_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw7a, hv6p, hw2a, S.tr1 hv0 hp7 hp0 ho7x, fastA_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, hw4b, fastA_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                        · have hv7p := S.tr2 hv0 hp4 hp7 ho7p
                          obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl8 : N0 + ((1 / 2) + 2 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t8 t5 with ho8x | ho8p
                            · linarith only [hv4p, hv5x, S.tr2 hv0 hp8 hp5 ho8x, hw8a, hv7p, fastA_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t0 with ho8x | ho8p
                              · linarith only [hw8a, hv7p, hv4p, S.tr1 hv0 hp8 hp0 ho8x, fastA_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t8 t4 with ho8x | ho8p
                                · linarith only [hw8a, hv7p, S.tr2 hv0 hp8 hp4 ho8x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t8 t7 with ho8x | ho8p
                                  · linarith only [S.tr2 hv0 hp8 hp7 ho8x, hw8a, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1 hv0 hp7 hp8 ho8p, hw8b, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, hw8a, fastA_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw6b, hw7b, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastA_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t3 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, hw3b, S.tr2s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, fastA_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw6b, hw7b, hw8b, S.tr1s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, fastA_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t2 with ho8x | ho8p
                            · linarith only [hw8a, hw7a, hv6p, S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, fastA_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t6 with ho8x | ho8p
                              · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp6 ho8x, S.tr1s hv3 hd0 hu hw hp2 hp8 ho8p, hw2a, hw6b, fastA_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw7b, hw8b, S.tr1s hv3 hd0 hu hw hp6 hp8 ho8p, fastA_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, hv6p, fastA_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [h01, hw6b, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, fastA_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw3b, S.tr1s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, hv6p, hw2a, fastA_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv2 hd0 hu hw hp3 hp7 ho7p, fastA_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t2 with ho7x | ho7p
                    · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp2 ho7x, hw7a, hv6p, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t6 with ho7x | ho7p
                      · linarith only [hw7a, S.tr1s hv3 hd0 hu hw hp7 hp6 ho7x, fastA_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp6 hp7 ho7p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t4 with ho5x | ho5p
              · linarith only [hw5b, S.tr2 hv0 hp0 hp5 ho5p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4p, hw5b, S.tr2 hv0 hp4 hp5 ho5p, fastA_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · linarith only [h10, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, hw5a, fastA_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [h01, hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastA_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp5 hp3 ho5x, hw5a, fastA_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw3a, hw5b, S.tr1s hv2 hd0 hu hw hp3 hp5 ho5p, fastA_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp5 hp2 ho5x, hw5a, fastA_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw2a, hw5b, S.tr1s hv3 hd0 hu hw hp2 hp5 ho5p, fastA_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · linarith only [h10, S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x, hw4a, fastA_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastA_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp4 hp3 ho4x, hw4a, fastA_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp3 hp4 ho4p, hw3a, fastA_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp4 hp2 ho4x, hw4a, fastA_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp2 hp4 ho4p, hw2a, fastA_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv3 hd0 hu hw hp3 hp2 ho3x, fastA_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastA_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]

theorem fastA_noRoot (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : 0 ≤ d) (hd1 : d ≤ (1 / 7))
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
      exact fastA_root01 S h 0 1 2 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv1 hv2 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastA_root01 S h 0 2 1 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv2 hv1 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastA_root01 S h 0 3 1 2 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv3 hv1 hv2 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩

end Patrolling
