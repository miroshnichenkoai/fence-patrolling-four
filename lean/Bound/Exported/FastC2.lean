import Bound.OneOdd

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace Patrolling

theorem fastC2_neg_0 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-6) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_1 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 0 * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_2 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-3) * u + (-1) * w) * d
      = 2 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-4) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_3 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 3 * u + (-1) * w) * d
      = 0 * d + (-2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_4 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + 0 * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_5 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 0 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_6 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 1 * c + 0 * u + (-1) * w) * d
      = 0 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_7 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + 3 * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-3) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_8 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-3) * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-3) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_9 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_10 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (7 / 2) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (7 / 2) * c + (-3) * u + (-1) * w) * d
      = (5 / 4) * d + (7 / 2) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (7 / 2) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_11 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (5 / 2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (5 / 2) * c + 3 * u + (-1) * w) * d
      = (3 / 4) * d + (5 / 2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (5 / 2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_12 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-9 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-9 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-9 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-9 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_13 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-15 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-15 / 2) * c + 0 * u + 0 * w) * d
      = (7 / 4) * d + (-15 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-15 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_14 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-3 / 2) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-3 / 2) * c + (-3) * u + 0 * w) * d
      = (1 / 4) * d + (-3 / 2) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-3 / 2) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_15 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-9 / 2) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-9 / 2) * c + 3 * u + 0 * w) * d
      = (7 / 4) * d + (-9 / 2) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-9 / 2) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_16 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 8 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 8 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 8 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 8 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_17 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + 1 * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-1) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_18 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + 2 * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-1) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_19 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-2) * u + (-1) * w) * d
      = 1 * d + (-3) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-3) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_20 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + (-1) * u + (-1) * w) * d
      = 1 * d + 2 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 2 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_21 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + 1 * u + (-1) * w) * d
      = 1 * d + 0 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 0 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_22 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_23 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_24 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_25 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_26 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_27 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_28 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + 0 * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-1) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_29 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-3) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-3) * c + 0 * u + 0 * w) * d
      = (3 / 2) * d + (-3) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-3) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_30 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_31 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-4) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + (-4) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_32 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-2) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_33 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 6 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 6 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 6 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_34 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + (-1) * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-1) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_35 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-2) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-2) * u + (-1) * w) * d
      = 2 * d + (-3) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-3) * c + (-2) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_36 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_37 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-4) * u + (-1) * w) * d
      = 1 * d + (-3) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-3) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_38 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + 0 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + 0 * c + (-2) * u + (-1) * w) * d
      = (5 / 2) * d + 0 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + 0 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_39 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-1) * u + (-1) * w) * d
      = 1 * d + 0 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 0 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_40 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-7) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-7) * u + 0 * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-7) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-7) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_41 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_42 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-7) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-7) * c + (-2) * u + 0 * w) * d
      = (7 / 2) * d + (-7) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 2) + (-7) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_43 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-3) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-3) * c + 3 * u + 0 * w) * d
      = 0 * d + (-3) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-3) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_44 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-6) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-6) * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + (-6) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_45 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 2 * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 2 * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + 2 * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + 2 * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_46 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + 0 * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_47 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 4 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 4 * c + (-3) * u + (-1) * w) * d
      = 1 * d + 4 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 4 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_48 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + 3 * u + (-1) * w) * d
      = 1 * d + 2 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 2 * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_49 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + (-4) * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_50 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 1 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 1 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 1 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_51 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_52 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-2) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_53 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + 0 * u + (-1) * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_54 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-3) * c + (-2) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-3) * c + (-2) * u + (-2) * w) * d
      = (7 / 2) * d + (-3) * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 2) + (-3) * c + (-2) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_55 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-1) * u + (-1) * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_56 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + (-2) * u + 0 * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_57 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_58 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-7 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-7 / 2) * c + (-4) * u + 0 * w) * d
      = (7 / 4) * d + (-7 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-7 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_59 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 5 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_60 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + 0 * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_61 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + 1 * c + (-2) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + 1 * c + (-2) * u + (-2) * w) * d
      = (7 / 2) * d + 1 * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 2) + 1 * c + (-2) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_62 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 2 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 2 * c + (-1) * u + (-1) * w) * d
      = 0 * d + 2 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 2 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_63 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 4 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 4 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 4 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 4 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_64 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-6) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-6) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-6) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-6) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_65 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_66 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + 1 * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-3) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_67 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-3 / 2) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-3 / 2) * c + 1 * u + 0 * w) * d
      = (1 / 4) * d + (-3 / 2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-3 / 2) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_68 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_69 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + (-4) * u + 0 * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_70 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + 0 * u + 0 * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_71 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-2) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_72 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 6 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 6 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 6 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_73 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 2 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 2 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 2 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_74 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-2) * c + (-1) * u + (-1) * w) * d
      = 2 * d + (-2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_75 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-3) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-3) * c + 0 * u + (-1) * w) * d
      = 3 * d + (-3) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (3 + (-3) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_76 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (9 / 4) + (-9 / 2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((9 / 4) + (-9 / 2) * c + (-2) * u + 0 * w) * d
      = (9 / 4) * d + (-9 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((9 / 4) + (-9 / 2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_77 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-4) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_78 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-6) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_79 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-2) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_80 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-2) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_81 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-3) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-3) * c + (-3) * u + 0 * w) * d
      = 0 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-3) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_82 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + (-6) * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-1) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_83 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + 0 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + 0 * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + 0 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + 0 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_84 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (13 / 2) * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (13 / 2) * c + 1 * u + (-2) * w) * d
      = (1 / 4) * d + (13 / 2) * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (13 / 2) * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_85 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + (-3) * u + (-1) * w) * d
      = 1 * d + 2 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 2 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_86 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-6) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_87 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-1) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_88 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 2 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 2 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 2 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_89 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-6) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_90 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-2) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_91 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + 0 * u + 0 * w) * d
      = (5 / 2) * d + (-5) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-5) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_92 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-5) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-5) * c + (-1) * u + 0 * w) * d
      = 1 * d + (-5) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-5) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_93 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-6) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-6) * c + 0 * u + 0 * w) * d
      = 0 * d + (-6) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-6) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_94 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 2 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_95 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 0 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_96 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-2) * c + (-2) * u + (-1) * w) * d
      = (5 / 2) * d + (-2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_97 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_98 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-3) * u + (-1) * w) * d
      = 1 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_99 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (11 / 4) + (-3 / 2) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((11 / 4) + (-3 / 2) * c + (-3) * u + (-1) * w) * d
      = (11 / 4) * d + (-3 / 2) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((11 / 4) + (-3 / 2) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_100 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + 0 * u + (-1) * w) * d
      = 0 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_101 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_102 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + 1 * u + (-2) * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_103 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-7 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d
      = (7 / 4) * d + (-7 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_104 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-1) * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-3) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_105 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-6) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-4) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_106 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + 0 * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-4) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_107 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 8 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 8 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 8 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 8 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_108 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 4 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 4 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 4 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 4 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_109 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + 0 * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_110 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (9 / 4) + (-1 / 2) * c + 1 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((9 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d
      = (9 / 4) * d + (-1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((9 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_111 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (1 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (1 / 2) * c + (-1) * u + (-1) * w) * d
      = (3 / 4) * d + (1 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (1 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_112 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-7) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-7) * c + (-3) * u + 0 * w) * d
      = 3 * d + (-7) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (3 + (-7) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_113 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_114 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-5 / 2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-5 / 2) * c + (-6) * u + 0 * w) * d
      = (1 / 4) * d + (-5 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-5 / 2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_115 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-5 / 2) * c + 2 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-5 / 2) * c + 2 * u + 0 * w) * d
      = (1 / 4) * d + (-5 / 2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-5 / 2) * c + 2 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_116 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-5 / 2) * c + 4 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-5 / 2) * c + 4 * u + 0 * w) * d
      = (1 / 4) * d + (-5 / 2) * (c * d) + 4 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-5 / 2) * c + 4 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_117 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + (-2) * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_118 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (3 / 2) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (3 / 2) * c + 1 * u + (-1) * w) * d
      = (1 / 4) * d + (3 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (3 / 2) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_119 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (1 / 2) * c + 2 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (1 / 2) * c + 2 * u + (-1) * w) * d
      = (5 / 4) * d + (1 / 2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (1 / 2) * c + 2 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_120 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 3 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 3 * c + (-3) * u + (-1) * w) * d
      = (3 / 2) * d + 3 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 3 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_121 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-11 / 2) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-11 / 2) * c + 2 * u + 0 * w) * d
      = (3 / 4) * d + (-11 / 2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-11 / 2) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_122 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-8) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-8) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-8) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-8) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_123 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + (-6) * u + 0 * w) * d
      = (5 / 2) * d + (-5) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-5) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_124 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-5) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-5) * c + 1 * u + 0 * w) * d
      = 1 * d + (-5) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-5) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_125 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-13 / 2) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-13 / 2) * c + (-1) * u + 0 * w) * d
      = (7 / 4) * d + (-13 / 2) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-13 / 2) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_126 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 3 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_127 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 0 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_128 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-2) * c + (-1) * u + (-1) * w) * d
      = 2 * d + (-2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_129 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + 0 * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + 0 * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_130 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-5) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-5) * u + (-1) * w) * d
      = 1 * d + (-2) * (c * d) + (-5) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-5) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_131 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (13 / 4) + (-3 / 2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((13 / 4) + (-3 / 2) * c + (-2) * u + (-1) * w) * d
      = (13 / 4) * d + (-3 / 2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((13 / 4) + (-3 / 2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_132 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (3 / 2) * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (3 / 2) * c + (-1) * u + (-2) * w) * d
      = (7 / 4) * d + (3 / 2) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (3 / 2) * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_133 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (3 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d
      = (1 / 4) * d + (3 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_134 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-7 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d
      = (3 / 4) * d + (-7 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_135 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-7 / 2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-7 / 2) * c + (-6) * u + 0 * w) * d
      = (3 / 4) * d + (-7 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-7 / 2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_136 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-3 / 2) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-3 / 2) * c + 5 * u + 0 * w) * d
      = (1 / 4) * d + (-3 / 2) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-3 / 2) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_137 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-4) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-4) * c + 0 * u + 0 * w) * d
      = 0 * d + (-4) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-4) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_138 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + 3 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + 3 * u + (-1) * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + 3 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_139 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-11 / 2) * c + (-9) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-11 / 2) * c + (-9) * u + (-1) * w) * d
      = (7 / 4) * d + (-11 / 2) * (c * d) + (-9) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-11 / 2) * c + (-9) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_140 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-2) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-2) * c + 2 * u + (-1) * w) * d
      = (5 / 2) * d + (-2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-2) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_141 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-5 / 2) * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-5 / 2) * c + (-1) * u + (-2) * w) * d
      = (7 / 4) * d + (-5 / 2) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-5 / 2) * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_142 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-7) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-7) * u + (-1) * w) * d
      = 1 * d + 0 * (c * d) + (-7) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 0 * c + (-7) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_143 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + (-2) * u + 0 * w) * d
      = (5 / 2) * d + (-5) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-5) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_144 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (11 / 4) + (-7 / 2) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((11 / 4) + (-7 / 2) * c + 1 * u + (-1) * w) * d
      = (11 / 4) * d + (-7 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((11 / 4) + (-7 / 2) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_145 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_146 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-6) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-6) * c + (-3) * u + (-1) * w) * d
      = 3 * d + (-6) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (3 + (-6) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_147 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_148 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-12) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-12) * u + 0 * w) * d
      = 1 * d + 0 * (c * d) + (-12) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 0 * c + (-12) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_149 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_150 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + 0 * u + (-1) * w) * d
      = 2 * d + (-3) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-3) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_151 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 0 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 0 * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + 0 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 0 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_152 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 3 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 3 * c + 0 * u + (-1) * w) * d
      = 0 * d + 3 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 3 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_153 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + (-11) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + (-11) * u + 0 * w) * d
      = (1 / 2) * d + 0 * (c * d) + (-11) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + 0 * c + (-11) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_154 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 1 * u + (-1) * w) * d
      = 0 * d + 0 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_155 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_156 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_157 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 2 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 2 * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + 2 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 2 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_158 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 5 * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 5 * c + 1 * u + (-2) * w) * d
      = 1 * d + 5 * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 5 * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_159 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + (-7) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + (-7) * u + 0 * w) * d
      = (1 / 2) * d + 0 * (c * d) + (-7) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + 0 * c + (-7) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_160 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (3 / 2) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (3 / 2) * c + (-4) * u + (-1) * w) * d
      = (7 / 4) * d + (3 / 2) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (3 / 2) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_161 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (3 / 2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d
      = (5 / 4) * d + (3 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_162 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (1 / 2) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (1 / 2) * c + 1 * u + (-1) * w) * d
      = (3 / 4) * d + (1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (1 / 2) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_163 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-9 / 2) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-9 / 2) * c + (-1) * u + 0 * w) * d
      = (3 / 4) * d + (-9 / 2) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-9 / 2) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_164 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-8) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-8) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-8) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-8) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_165 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-1 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-1 / 2) * c + 0 * u + (-1) * w) * d
      = (7 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-1 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_166 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (5 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (5 / 2) * c + (-1) * u + (-1) * w) * d
      = (3 / 4) * d + (5 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (5 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_167 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 1 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 1 * c + (-1) * u + (-1) * w) * d
      = (3 / 2) * d + 1 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 1 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_168 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (9 / 2) * c + 0 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (9 / 2) * c + 0 * u + (-2) * w) * d
      = (7 / 4) * d + (9 / 2) * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (9 / 2) * c + 0 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_169 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-4) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-4) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_170 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-4) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-4) * c + (-3) * u + (-1) * w) * d
      = 3 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (3 + (-4) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_171 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + 0 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + 0 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_172 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 0 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_173 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + 1 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + 1 * c + (-3) * u + (-1) * w) * d
      = (5 / 2) * d + 1 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + 1 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_174 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 4 * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 4 * c + (-1) * u + (-2) * w) * d
      = (3 / 2) * d + 4 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 4 * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_175 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-8) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-8) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-8) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-8) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_176 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 2 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 2 * c + (-2) * u + (-1) * w) * d
      = (3 / 2) * d + 2 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 2 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_177 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 0 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 0 * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + 0 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 0 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_178 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 2 * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 2 * c + (-1) * u + (-2) * w) * d
      = (3 / 2) * d + 2 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 2 * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_179 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + 1 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + 1 * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + 1 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_180 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-8) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-8) * u + (-1) * w) * d
      = 1 * d + 3 * (c * d) + (-8) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 3 * c + (-8) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_181 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + 2 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + 2 * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 1 * c + 2 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_182 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 3 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 3 * c + (-2) * u + (-1) * w) * d
      = 0 * d + 3 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 3 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_183 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-7) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-7) * c + 2 * u + 0 * w) * d
      = (3 / 2) * d + (-7) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-7) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_184 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-10) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-10) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-10) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-10) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_185 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-3) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-3) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-3) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-3) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_186 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 0 * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 0 * c + 2 * u + (-1) * w) * d
      = (3 / 2) * d + 0 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 0 * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_187 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-1) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-1) * c + (-1) * u + (-1) * w) * d
      = (3 / 2) * d + (-1) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-1) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_188 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 7 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 7 * c + (-3) * u + (-2) * w) * d
      = 1 * d + 7 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 7 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_189 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-6) * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_190 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 2 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_191 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + (-4) * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 1 * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_192 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    3 + 0 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + 0 * c + (-3) * u + (-1) * w) * d
      = 3 * d + 0 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (3 + 0 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_193 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-2) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-2) * u + (-1) * w) * d
      = 2 * d + (-5) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + (-2) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_194 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_195 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 1 * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 1 * c + 2 * u + (-1) * w) * d
      = 0 * d + 1 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 1 * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_196 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + (-2) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + (-2) * u + (-2) * w) * d
      = 1 * d + 2 * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 2 * c + (-2) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_197 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 4 * c + (-2) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 4 * c + (-2) * u + (-2) * w) * d
      = 1 * d + 4 * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 4 * c + (-2) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_198 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 1 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 1 * c + 1 * u + (-1) * w) * d
      = (3 / 2) * d + 1 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + 1 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_199 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + (-14) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + (-14) * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + (-14) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 1 * c + (-14) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_200 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + (-6) * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 1 * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_201 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-4) * u + (-1) * w) * d
      = 1 * d + 3 * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 3 * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_202 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 9 * c + 2 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 9 * c + 2 * u + (-2) * w) * d
      = (1 / 2) * d + 9 * (c * d) + 2 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + 9 * c + 2 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_203 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + (-7) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + (-7) * u + (-1) * w) * d
      = (5 / 2) * d + (-5) * (c * d) + (-7) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-5) * c + (-7) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_204 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-12) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-12) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-12) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-12) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_205 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-4) * c + 6 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-4) * c + 6 * u + 0 * w) * d
      = 0 * d + (-4) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-4) * c + 6 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_206 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + (-6) * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 1 * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_207 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-9) * c + (-1) * u + 1 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-9) * c + (-1) * u + 1 * w) * d
      = (3 / 2) * d + (-9) * (c * d) + (-1) * (c * d * d) + 1 * c := by
    rw [hu]; linear_combination 1 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-9) * c + (-1) * u + 1 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_208 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_209 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-8) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-8) * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + (-8) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + (-8) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_210 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-4) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_211 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 0 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_212 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 6 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 6 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 6 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + (-2) * c + 6 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_213 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + (-4) * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 1 * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_214 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + 4 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + 4 * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + 4 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 1 * c + 4 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_215 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 6 * c + 0 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 6 * c + 0 * u + (-2) * w) * d
      = 0 * d + 6 * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 6 * c + 0 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_216 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 7 * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 7 * c + 1 * u + (-2) * w) * d
      = 1 * d + 7 * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 7 * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_217 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-3) * c + (-4) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-3) * c + (-4) * u + (-2) * w) * d
      = (5 / 2) * d + (-3) * (c * d) + (-4) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-3) * c + (-4) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_218 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_219 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-6) * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-6) * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + (-6) * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-6) * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_220 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_221 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 3 * u + (-1) * w) * d
      = 0 * d + 0 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 0 * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_222 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + (-3) * u + (-2) * w) * d
      = 1 * d + 1 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 1 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_223 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-1) * u + (-1) * w) * d
      = 1 * d + (-2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_224 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-3) * u + (-2) * w) * d
      = 1 * d + 3 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 3 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_225 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_226 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-1) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-1) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + (-1) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_227 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + 1 * u + (-1) * w) * d
      = (1 / 2) * d + (-1) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-1) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_228 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-1) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-1) * u + (-2) * w) * d
      = 2 * d + (-3) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-3) * c + (-1) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_229 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-3) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-3) * c + 1 * u + (-1) * w) * d
      = (3 / 2) * d + (-3) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-3) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_230 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-1) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-1) * u + (-2) * w) * d
      = 2 * d + (-5) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + (-1) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_231 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-5 / 2) * c + (-7) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-5 / 2) * c + (-7) * u + 0 * w) * d
      = (7 / 4) * d + (-5 / 2) * (c * d) + (-7) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-5 / 2) * c + (-7) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_232 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (1 / 2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (1 / 2) * c + 3 * u + (-1) * w) * d
      = (7 / 4) * d + (1 / 2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (1 / 2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_233 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-5 / 2) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-5 / 2) * c + (-6) * u + (-1) * w) * d
      = (7 / 4) * d + (-5 / 2) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (-5 / 2) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_234 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (5 / 2) * c + (-9) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (5 / 2) * c + (-9) * u + (-1) * w) * d
      = (7 / 4) * d + (5 / 2) * (c * d) + (-9) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (5 / 2) * c + (-9) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_235 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (13 / 2) * c + 4 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (13 / 2) * c + 4 * u + (-2) * w) * d
      = (7 / 4) * d + (13 / 2) * (c * d) + 4 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((7 / 4) + (13 / 2) * c + 4 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_236 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + 2 * u + (-1) * w) * d
      = 1 * d + 3 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 3 * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_237 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 2 * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 2 * c + 3 * u + (-1) * w) * d
      = 0 * d + 2 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 2 * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_238 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-6) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-6) * c + (-6) * u + 0 * w) * d
      = 2 * d + (-6) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-6) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_239 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-10) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-10) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-10) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 2) + (-10) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_240 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-8) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-8) * c + 0 * u + 0 * w) * d
      = 1 * d + (-8) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-8) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_241 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-5) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-5) * c + 3 * u + 0 * w) * d
      = 1 * d + (-5) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-5) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_242 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + 2 * u + (-1) * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_243 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-1) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-1) * u + (-2) * w) * d
      = 2 * d + (-1) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + (-1) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_244 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-11 / 2) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-11 / 2) * c + 1 * u + 0 * w) * d
      = (1 / 4) * d + (-11 / 2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (-11 / 2) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_245 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (13 / 4) + (-11 / 2) * c + (-7) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((13 / 4) + (-11 / 2) * c + (-7) * u + 0 * w) * d
      = (13 / 4) * d + (-11 / 2) * (c * d) + (-7) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((13 / 4) + (-11 / 2) * c + (-7) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_246 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-2) * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + (-4) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_247 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-3) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-3) * c + (-3) * u + (-1) * w) * d
      = (3 / 2) * d + (-3) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-3) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_248 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (5 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (5 / 2) * c + 0 * u + (-1) * w) * d
      = (1 / 4) * d + (5 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((1 / 4) + (5 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_249 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 3 * c + (-1) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 3 * c + (-1) * u + (-2) * w) * d
      = 2 * d + 3 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 3 * c + (-1) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_250 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-2) * u + (-1) * w) * d
      = 2 * d + (-3) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-3) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_251 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + 5 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + 5 * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-5) * c + 5 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_252 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 5 * c + (-1) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 5 * c + (-1) * u + (-2) * w) * d
      = 2 * d + 5 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 5 * c + (-1) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC2_neg_253 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-4) * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_254 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 4 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 4 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 4 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + (-1) * c + 4 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_255 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 0 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 0 * c + (-1) * u + (-1) * w) * d
      = 2 * d + 0 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 0 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_256 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-1) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-1) * c + (-2) * u + (-1) * w) * d
      = 3 * d + (-1) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (3 + (-1) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_257 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-1) * c + (-2) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-1) * c + (-2) * u + (-2) * w) * d
      = (5 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((5 / 2) + (-1) * c + (-2) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_258 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_259 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    0 + 2 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 2 * c + 1 * u + (-1) * w) * d
      = 0 * d + 2 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (0 + 2 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_260 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-1) * u + (-2) * w) * d
      = 1 * d + 3 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 3 * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_261 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    1 + 5 * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 5 * c + (-1) * u + (-2) * w) * d
      = 1 * d + 5 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (1 + 5 * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_neg_262 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + (-10) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + (-10) * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + (-10) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1 / 6) := by linarith
  have y2 : 0 ≤ (1079 / 5880) - d := by linarith
  have key : (2 + 1 * c + (-10) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC2_root01 (S : Schedule 4) (h : Patrols S) (A0 A1 A2 A3 : Fin 4)
    (hall : ∀ i : Fin 4, A0 = i ∨ A1 = i ∨ A2 = i ∨ A3 = i) (c d u w : ℝ)
    (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d) (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880))
    (hu : u = c * d) (hw : w = c / d) (hL : S.L = 1 * c + 3 * u)
    (hv0 : S.v A0 = 1) (hv1 : S.v A1 = d) (hv2 : S.v A2 = d) (hv3 : S.v A3 = d) (N0 : ℝ)
    (hN0 : 0 ≤ N0) (t0 t1 : ℝ) (hl0 : N0 + (4 + 0 * c + 0 * u + 0 * w) ≤ t0) (h01 : t0 ≤ t1) (h10 : t1 ≤ t0 + 1)
    (hp0' : S.pos A0 t0 = 0) (hp1' : S.pos A1 t1 = 0) (hq : ∀ c u, t0 < u → u < t1 → S.pos c u ≠ 0) :
    False := by
  have hu0 : 0 < u := by rw [hu]; exact mul_pos (by linarith) hd0
  have hu1 : u ≤ (1079 / 5880) * c := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ (1079 / 5880) - d)]
  have hu2 : (1 / 6) * c ≤ u := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ d - (1 / 6))]
  have hw1 : 0 < w := by rw [hw]; exact div_pos (by linarith) hd0
  have hp0 : S.pos A0 t0 = 0 * c + 0 * u := by rw [hp0']; ring
  have hp1 : S.pos A1 t1 = 0 * c + 0 * u := by rw [hp1']; ring
  have hl1 : N0 + (4 + 0 * c + 0 * u + 0 * w) ≤ t1 := by linarith only [hl0, h01]
  obtain ⟨i, t2, ⟨hw2a, hw2b⟩, hp2⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
  have hl2 : N0 + (3 + 1 * c + 3 * u + 0 * w) ≤ t2 := by linarith only [hw2a, hl0]
  rcases hall i with hi | hi | hi | hi <;> subst hi
  · rcases le_total t2 t0 with ho2x | ho2p
    · linarith only [S.tr1 hv0 hp2 hp0 ho2x, hw2a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [S.tr2 hv0 hp0 hp2 ho2p, hw2b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
  · rcases le_total t2 t1 with ho2x | ho2p
    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp2 hp1 ho2x, fastC2_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [h01, hw2b, S.tr2s hv1 hd0 hu hw hp1 hp2 ho2p, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (3 + 1 * c + 0 * u + 0 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastC2_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastC2_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv2 hd0 hu hw hp3 hp2 ho3x, fastC2_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastC2_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((15 / 4) + (-1 / 2) * c + 3 * u + 0 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · have hv4p := S.tr2 hv0 hp0 hp4 ho4p
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + (3 + 0 * c + 1 * u + 0 * w) ≤ t5 := by linarith only [hw5a, hl0]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · have hv5x := S.tr1 hv0 hp5 hp0 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((7 / 2) + 0 * c + 0 * u + 0 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1 hv0 hp6 hp5 ho6x, hw6a, hv5x, fastC2_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t0 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp0 ho6x, S.tr2 hv0 hp5 hp6 ho6p, hw5a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t6 t4 with ho6x | ho6p
                    · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw6b, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, h10, fastC2_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw6b, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · have hv6x := S.tr2s hv2 hd0 hu hw hp6 hp2 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · have hv7x := S.tr1 hv0 hp7 hp5 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((3 / 2) + 2 * c + 2 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [S.tr2 hv0 hp8 hp7 ho8x, hw8a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t5 with ho8x | ho8p
                          · linarith only [S.tr1 hv0 hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [hv7x, hw8b, S.tr2 hv0 hp5 hp8 ho8p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t4 with ho8x | ho8p
                              · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hv5x, hv7x, hw8b, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hv5x, hv7x, hw8b, S.tr1 hv0 hp4 hp8 ho8p, hv4p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t1 with ho8x | ho8p
                        · have hv8x := S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + (3 + 0 * c + 3 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl0]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [S.tr2 hv0 hp9 hp7 ho9x, hw9a, hv5x, hv7x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t5 with ho9x | ho9p
                              · have hv9p := S.tr1 hv0 hp7 hp9 ho9p
                                have hv9x := S.tr1 hv0 hp9 hp5 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + ((15 / 4) + (-1 / 2) * c + (-1) * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hv5x, hv7x, S.tr2 hv0 hp10 hp7 ho10x, hw10a, fastC2_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · linarith only [hv5x, hv9x, S.tr1 hv0 hp10 hp9 ho10x, hw10a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t5 with ho10x | ho10p
                                      · linarith only [hv9p, hw7a, hw6a, hv5x, S.tr1 hv0 hp10 hp5 ho10x, S.tr2 hv0 hp9 hp10 ho10p, fastC2_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t0 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp0 ho10x, S.tr2 hv0 hp5 hp10 ho10p, hv7x, hw7a, hw6a, fastC2_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t4 with ho10x | ho10p
                                          · linarith only [S.tr2 hv0 hp0 hp10 ho10p, hw10b, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [S.tr1s hv1 hd0 hu hw hp10 hp8 ho10x, hw10a, hv5x, hv7x, hw8b, fastC2_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp8 hp10 ho10p, fastC2_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t6 with ho10x | ho10p
                                  · linarith only [S.tr2s hv2 hd0 hu hw hp10 hp6 ho10x, hw10a, hv5x, hv7x, hw7a, fastC2_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp6 hp10 ho10p, hw6a, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · have hv10x := S.tr1s hv3 hd0 hu hw hp10 hp3 ho10x
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + (3 + 1 * c + (-1) * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hv5x, hv7x, S.tr2 hv0 hp11 hp7 ho11x, hw11a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t9 with ho11x | ho11p
                                        · have hv11p := S.tr1 hv0 hp7 hp11 ho11p
                                          have hv11x := S.tr1 hv0 hp11 hp9 ho11x
                                          obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                          have hl12 : N0 + (2 + 2 * c + 0 * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl3]
                                          rcases hall i with hi | hi | hi | hi <;> subst hi
                                          · rcases le_total t12 t7 with ho12x | ho12p
                                            · linarith only [S.tr2 hv0 hp12 hp7 ho12x, hw12a, hv10x, hw10a, hv5x, hv7x, fastC2_neg_69 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t11 with ho12x | ho12p
                                              · linarith only [hv10x, hw10a, hv5x, hv9x, hv11x, S.tr1 hv0 hp12 hp11 ho12x, hw12a, fastC2_neg_70 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t9 with ho12x | ho12p
                                                · linarith only [hv5x, hv9x, S.tr1 hv0 hp12 hp9 ho12x, S.tr2 hv0 hp11 hp12 ho12p, hw11a, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [hw11a, hv5x, S.tr1 hv0 hp12 hp5 ho12x, S.tr2 hv0 hp9 hp12 ho12p, hv11x, fastC2_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t0 with ho12x | ho12p
                                                    · linarith only [hv11x, hw11a, S.tr1 hv0 hp12 hp0 ho12x, S.tr2 hv0 hp5 hp12 ho12p, hv9x, fastC2_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t4 with ho12x | ho12p
                                                      · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw4b, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · have hv12p := S.tr2 hv0 hp4 hp12 ho12p
                                                        obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl13 : N0 + ((3 / 2) + 2 * c + 0 * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl7]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                          · linarith only [hw13a, S.tr2 hv0 hp13 hp7 ho13x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t11 with ho13x | ho13p
                                                            · linarith only [S.tr1 hv0 hp7 hp13 ho13p, hw7a, hw6a, hv5x, hv9x, hv11x, S.tr2 hv0 hp13 hp11 ho13x, fastC2_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t9 with ho13x | ho13p
                                                              · linarith only [hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t5 with ho13x | ho13p
                                                                · linarith only [hw13b, S.tr2 hv0 hp9 hp13 ho13p, hv9p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t0 with ho13x | ho13p
                                                                  · linarith only [hw13b, S.tr2 hv0 hp5 hp13 ho13p, hv7x, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                                    · linarith only [hw13b, S.tr2 hv0 hp0 hp13 ho13p, hv5x, hv7x, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t12 with ho13x | ho13p
                                                                      · linarith only [hv5x, hv7x, hw13b, S.tr2 hv0 hp4 hp13 ho13p, hv4p, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw13b, S.tr1 hv0 hp12 hp13 ho13p, hv12p, hv4p, hv5x, hv7x, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t8 with ho13x | ho13p
                                                          · have hv13x := S.tr1s hv1 hd0 hu hw hp13 hp8 ho13x
                                                            obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 0 * c + 1 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl14 : N0 + (2 + 0 * c + 2 * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl5]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t14 t7 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw14a, hv7x, S.tr2 hv0 hp14 hp7 ho14x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hs14, h01, hv5x, hv7x, S.tr2 hv0 hp14 hp7 ho14x, fastC2_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t11 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [S.tr1 hv0 hp7 hp14 ho14p, hw7a, hw6a, hv5x, hv9x, hv11x, S.tr2 hv0 hp14 hp11 ho14x, fastC2_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv9x, hv11x, S.tr2 hv0 hp14 hp11 ho14x, hs14, h01, hv5x, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t9 with ho14x | ho14p
                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                    · linarith only [hw11a, hv5x, hv9x, S.tr2 hv0 hp14 hp9 ho14x, S.tr1 hv0 hp11 hp14 ho14p, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hs14, h01, hv5x, hv9x, S.tr2 hv0 hp14 hp9 ho14x, fastC2_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t5 with ho14x | ho14p
                                                                    · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                      · linarith only [hv11x, hw11a, hv5x, S.tr2 hv0 hp14 hp5 ho14x, S.tr1 hv0 hp9 hp14 ho14p, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [h01, hv5x, S.tr2 hv0 hp14 hp5 ho14x, hs14, fastC2_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t0 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [S.tr1 hv0 hp5 hp14 ho14p, hw14b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [S.tr1 hv0 hp5 hp14 ho14p, hw14b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t4 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv5x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, hs14, hv8x, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t12 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv5x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv5x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv12p, hv4p, hv5x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv12p, hv4p, hv5x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t13 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw14a, hv7x, hw8b, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, fastC2_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv8x, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, hs14, fastC2_neg_93 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t8 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hw8b, S.tr2s hv1 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, hw13a, fastC2_neg_94 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hs14, hv8x, S.tr2s hv1 hd0 hu hw hp14 hp8 ho14x, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t1 with ho14x | ho14p
                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp14 ho14p, hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp14 ho14p, hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                    · linarith only [hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, hv8x, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, hs14, hv8x, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t6 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw5a, hw6b, S.tr2s hv2 hd0 hu hw hp14 hp6 ho14x, hw14a, fastC2_neg_96 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hs14, h01, hw2b, hv6x, S.tr2s hv2 hd0 hu hw hp14 hp6 ho14x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t2 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv2 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv2 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t10 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw5a, hw10b, S.tr2s hv3 hd0 hu hw hp14 hp10 ho14x, hw14a, fastC2_neg_99 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hs14, h01, hw3b, hv10x, S.tr2s hv3 hd0 hu hw hp14 hp10 ho14x, fastC2_neg_100 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t3 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hw10a, hs14, S.tr1s hv3 hd0 hu hw hp10 hp14 ho14p, fastC2_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hw10a, hw3b, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, S.tr1s hv3 hd0 hu hw hp10 hp14 ho14p, fastC2_neg_102 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, hw3a, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, hw3a, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t1 with ho13x | ho13p
                                                            · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv5x, hv7x, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_81 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t6 with ho13x | ho13p
                                                          · linarith only [hw7a, S.tr2s hv2 hd0 hu hw hp13 hp6 ho13x, hw13a, fastC2_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t2 with ho13x | ho13p
                                                            · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv2 hd0 hu hw hp6 hp13 ho13p, hw6a, fastC2_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv5x, hv7x, hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC2_neg_82 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t10 with ho13x | ho13p
                                                          · linarith only [S.tr2s hv3 hd0 hu hw hp13 hp10 ho13x, hw13a, hw7a, hw6a, hw3b, hv10x, fastC2_neg_83 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t3 with ho13x | ho13p
                                                            · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, S.tr1s hv3 hd0 hu hw hp10 hp13 ho13p, hw10a, fastC2_neg_84 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv5x, hv7x, hw13b, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC2_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t8 with ho12x | ho12p
                                            · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp8 ho12x, hw12a, hw3a, hv5x, hv7x, hw8b, fastC2_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t1 with ho12x | ho12p
                                              · linarith only [hw12a, hw3a, h10, S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, fastC2_neg_75 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw3b, hw12b, fastC2_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t6 with ho12x | ho12p
                                            · linarith only [hw10a, hv5x, hv7x, hw7a, S.tr2s hv2 hd0 hu hw hp12 hp6 ho12x, hw12a, hv10x, fastC2_neg_76 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t2 with ho12x | ho12p
                                              · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv2 hd0 hu hw hp6 hp12 ho12p, hw6a, hw2b, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hw3b, hw12b, S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hv6x, hw6a, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t10 with ho12x | ho12p
                                            · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp10 ho12x, hw12a, hv10x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t3 with ho12x | ho12p
                                              · linarith only [S.tr1s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp12 ho12p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t5 with ho11x | ho11p
                                          · linarith only [hv9p, hw7a, hw6a, hv5x, S.tr1 hv0 hp11 hp5 ho11x, S.tr2 hv0 hp9 hp11 ho11p, fastC2_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t0 with ho11x | ho11p
                                            · linarith only [hw6a, S.tr1 hv0 hp11 hp0 ho11x, S.tr2 hv0 hp5 hp11 ho11p, hv7x, hw7a, fastC2_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t4 with ho11x | ho11p
                                              · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hv4p, hw11b, S.tr2 hv0 hp4 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp8 ho11x, hw11a, hv5x, hv7x, hw8b, fastC2_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t1 with ho11x | ho11p
                                        · linarith only [S.tr2s hv1 hd0 hu hw hp8 hp11 ho11p, hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t6 with ho11x | ho11p
                                      · linarith only [hw11a, hw2b, hv6x, S.tr2s hv2 hd0 hu hw hp11 hp6 ho11x, fastC2_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp11 ho11p, hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw11b, S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, fastC2_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t10 with ho11x | ho11p
                                      · linarith only [hw3b, hv10x, S.tr2s hv3 hd0 hu hw hp11 hp10 ho11x, hw11a, fastC2_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [S.tr1s hv3 hd0 hu hw hp10 hp11 ho11p, hw10a, hw3b, S.tr2s hv3 hd0 hu hw hp11 hp3 ho11x, fastC2_neg_67 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw10a, hw11b, S.tr1s hv3 hd0 hu hw hp3 hp11 ho11p, hv10x, fastC2_neg_68 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · have hv10p := S.tr2s hv3 hd0 hu hw hp3 hp10 ho10p
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + (3 + 1 * c + (-1) * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hv5x, hv7x, S.tr2 hv0 hp11 hp7 ho11x, hw11a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t9 with ho11x | ho11p
                                        · have hv11p := S.tr1 hv0 hp7 hp11 ho11p
                                          have hv11x := S.tr1 hv0 hp11 hp9 ho11x
                                          obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t10 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl10, hc0, hc1, hu0, hu1, hw1, hN0])
                                          have hl12 : N0 + ((11 / 4) + (1 / 2) * c + (-1) * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl10]
                                          rcases hall i with hi | hi | hi | hi <;> subst hi
                                          · rcases le_total t12 t7 with ho12x | ho12p
                                            · linarith only [S.tr2 hv0 hp12 hp7 ho12x, hw12a, hv10p, hw3a, hv5x, hv7x, fastC2_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t11 with ho12x | ho12p
                                              · linarith only [hv10p, hw3a, hv5x, hv9x, hv11x, S.tr1 hv0 hp12 hp11 ho12x, hw12a, fastC2_neg_106 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t9 with ho12x | ho12p
                                                · linarith only [S.tr1 hv0 hp12 hp9 ho12x, hw12a, hv10p, hw3a, hv5x, hv9x, fastC2_neg_106 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [hw11a, hv5x, S.tr1 hv0 hp12 hp5 ho12x, S.tr2 hv0 hp9 hp12 ho12p, hv11x, fastC2_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t0 with ho12x | ho12p
                                                    · linarith only [hv11x, hw11a, S.tr1 hv0 hp12 hp0 ho12x, S.tr2 hv0 hp5 hp12 ho12p, hv9x, fastC2_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t4 with ho12x | ho12p
                                                      · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw4b, fastC2_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · have hv12p := S.tr2 hv0 hp4 hp12 ho12p
                                                        obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t12 + ((3 / 4) + (1 / 2) * c + (-2) * u + 0 * w)) (by linarith only [hl12, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl13 : N0 + ((5 / 2) + 1 * c + (-3) * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl12]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                          · linarith only [hv7x, S.tr2 hv0 hp13 hp7 ho13x, hw13a, hv12p, hv4p, hv5x, fastC2_neg_114 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t11 with ho13x | ho13p
                                                            · linarith only [hw13a, hv12p, hv4p, hv5x, hv9x, hv11x, S.tr2 hv0 hp13 hp11 ho13x, fastC2_neg_115 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t9 with ho13x | ho13p
                                                              · linarith only [hv9x, S.tr1 hv0 hp13 hp9 ho13x, hw13a, hv12p, hv4p, hv5x, fastC2_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t5 with ho13x | ho13p
                                                                · linarith only [hv12p, hv4p, hv5x, S.tr1 hv0 hp13 hp5 ho13x, hw13a, fastC2_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t0 with ho13x | ho13p
                                                                  · linarith only [hv4p, S.tr1 hv0 hp13 hp0 ho13x, hw13a, hv12p, fastC2_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                                    · linarith only [S.tr1 hv0 hp13 hp4 ho13x, hw13a, hv12p, fastC2_neg_117 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t12 with ho13x | ho13p
                                                                      · linarith only [hw13a, S.tr2 hv0 hp13 hp12 ho13x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · have hv13p := S.tr1 hv0 hp12 hp13 ho13p
                                                                        obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                        have hl14 : N0 + ((3 / 2) + 2 * c + 1 * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl7]
                                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                        · rcases le_total t14 t7 with ho14x | ho14p
                                                                          · linarith only [S.tr2 hv0 hp14 hp7 ho14x, hw14a, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t11 with ho14x | ho14p
                                                                            · linarith only [S.tr2 hv0 hp14 hp11 ho14x, S.tr1 hv0 hp7 hp14 ho14p, hw7a, hw6a, hv5x, hv9x, hv11x, fastC2_neg_126 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t9 with ho14x | ho14p
                                                                              · linarith only [S.tr1 hv0 hp11 hp14 ho14p, hw11a, hv5x, hv9x, S.tr2 hv0 hp14 hp9 ho14x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t5 with ho14x | ho14p
                                                                                · linarith only [hv9p, hw14b, S.tr1 hv0 hp9 hp14 ho14p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t0 with ho14x | ho14p
                                                                                  · linarith only [hv7x, hw14b, S.tr2 hv0 hp5 hp14 ho14p, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t14 t4 with ho14x | ho14p
                                                                                    · linarith only [hv7x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, hv5x, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t14 t12 with ho14x | ho14p
                                                                                      · linarith only [hv4p, hv5x, hv7x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t14 t13 with ho14x | ho14p
                                                                                        · linarith only [hv7x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, hv12p, hv4p, hv5x, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [S.tr1 hv0 hp13 hp14 ho14p, hv13p, hv12p, hv4p, hv5x, hv7x, hw14b, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t8 with ho14x | ho14p
                                                                          · have hv14x := S.tr1s hv1 hd0 hu hw hp14 hp8 ho14x
                                                                            obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + ((3 / 4) + (-1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                            have hl15 : N0 + ((9 / 4) + (1 / 2) * c + (-3) * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl7]
                                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                            · rcases le_total t15 t7 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [hw15a, S.tr2 hv0 hp15 hp7 ho15x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2 hv0 hp15 hp7 ho15x, hs15, h01, hv5x, hv7x, fastC2_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t11 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [hw15b, S.tr1 hv0 hp7 hp15 ho15p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hv5x, hv9x, hv11x, S.tr2 hv0 hp15 hp11 ho15x, hs15, h01, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t9 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1 hv0 hp11 hp15 ho15p, hv11p, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t5 with ho15x | ho15p
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [S.tr1 hv0 hp9 hp15 ho15p, hv9p, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t0 with ho15x | ho15p
                                                                                      · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                        · linarith only [S.tr1 hv0 hp5 hp15 ho15p, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [S.tr1 hv0 hp5 hp15 ho15p, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t15 t4 with ho15x | ho15p
                                                                                        · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                          · linarith only [hv5x, hv7x, hw15b, S.tr2 hv0 hp0 hp15 ho15p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv5x, hv7x, hw15b, S.tr2 hv0 hp0 hp15 ho15p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t15 t12 with ho15x | ho15p
                                                                                          · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                            · linarith only [S.tr1 hv0 hp4 hp15 ho15p, hv4p, hv5x, hv7x, hw15b, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [S.tr1 hv0 hp4 hp15 ho15p, hv4p, hv5x, hv7x, hw15b, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t15 t13 with ho15x | ho15p
                                                                                            · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                              · linarith only [hv5x, hv7x, hw15b, S.tr1 hv0 hp12 hp15 ho15p, hv12p, hv4p, fastC2_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                              · linarith only [hw15b, S.tr1 hv0 hp13 hp15 ho15p, hv13p, hv12p, hv4p, hv5x, hv7x, fastC2_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t14 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [hw8b, hv14x, S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, hw15a, fastC2_neg_136 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hs15, hv8x, hv14x, S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t8 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv1 hd0 hu hw hp14 hp15 ho15p, hw14a, hw15b, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp15 hp8 ho15x, hs15, hv8x, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t1 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [hv14x, hw14a, hw15b, S.tr1s hv1 hd0 hu hw hp8 hp15 ho15p, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t6 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [S.tr2s hv2 hd0 hu hw hp15 hp6 ho15x, hw15a, hw7a, fastC2_neg_138 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2s hv2 hd0 hu hw hp15 hp6 ho15x, hs15, h01, hw2b, hv6x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t2 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, hw2a, hv5x, hv7x, hw15b, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, hw2a, hv5x, hv7x, hw15b, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t3 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [hw6a, hw10b, hv10p, S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, hw15a, hw7a, fastC2_neg_140 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, hs15, h01, hw10b, hv10p, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t10 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv3 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv3 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp10 hp15 ho15p, hw10a, hs15, fastC2_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp10 hp15 ho15p, hw10a, hw11b, hv11p, hw15b, fastC2_neg_142 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t1 with ho14x | ho14p
                                                                            · have hv14p := S.tr2s hv1 hd0 hu hw hp8 hp14 ho14p
                                                                              have hv14x := S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x
                                                                              obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 0 * c + 1 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                              have hl15 : N0 + (2 + 0 * c + 2 * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl5]
                                                                              rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                              · rcases le_total t15 t7 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr2 hv0 hp15 hp7 ho15x, hw15a, hv7x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2 hv0 hp15 hp7 ho15x, hw15a, hv7x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t11 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr2 hv0 hp15 hp11 ho15x, S.tr1 hv0 hp7 hp15 ho15p, hw7a, hw6a, hv5x, hv9x, hv11x, fastC2_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv5x, hv9x, hv11x, S.tr2 hv0 hp15 hp11 ho15x, hs15, h01, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t9 with ho15x | ho15p
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [S.tr1 hv0 hp11 hp15 ho15p, hw11a, hv5x, hv9x, S.tr2 hv0 hp15 hp9 ho15x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [S.tr2 hv0 hp15 hp9 ho15x, hs15, h01, hv5x, hv9x, fastC2_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t5 with ho15x | ho15p
                                                                                      · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                        · linarith only [S.tr1 hv0 hp9 hp15 ho15p, hv11x, hw11a, hv5x, S.tr2 hv0 hp15 hp5 ho15x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hs15, h01, hv5x, S.tr2 hv0 hp15 hp5 ho15x, fastC2_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t15 t0 with ho15x | ho15p
                                                                                        · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                          · linarith only [hw15b, S.tr1 hv0 hp5 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw15b, S.tr1 hv0 hp5 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t15 t4 with ho15x | ho15p
                                                                                          · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                            · linarith only [S.tr2 hv0 hp0 hp15 ho15p, hv5x, hw15b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv14x, hv14p, hw8a, hw7a, hw6a, hv5x, hw15b, hs15, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t15 t12 with ho15x | ho15p
                                                                                            · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                              · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp4 hp15 ho15p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp4 hp15 ho15p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t15 t13 with ho15x | ho15p
                                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                                · linarith only [S.tr1 hv0 hp12 hp15 ho15p, hv12p, hv4p, hv5x, hw15b, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [S.tr1 hv0 hp12 hp15 ho15p, hv12p, hv4p, hv5x, hw15b, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                                · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp13 hp15 ho15p, hv13p, hv12p, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp13 hp15 ho15p, hv13p, hv12p, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t8 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp15 hp8 ho15x, hw15a, hv7x, hw14b, hv14p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hs15, hv14x, hv14p, S.tr2s hv1 hd0 hu hw hp15 hp8 ho15x, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t14 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [hw8a, hw14b, S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, S.tr1s hv1 hd0 hu hw hp8 hp15 ho15p, fastC2_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, hs15, hv14x, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t1 with ho15x | ho15p
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [hw15b, S.tr1s hv1 hd0 hu hw hp14 hp15 ho15p, hv14p, hw8a, hw7a, hw6a, hv5x, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw15b, S.tr1s hv1 hd0 hu hw hp14 hp15 ho15p, hv14p, hw8a, hw7a, hw6a, hv5x, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [hv14x, hv14p, hw8a, hw7a, hw6a, hv5x, hw15b, S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv14x, hv14p, hw8a, hw7a, hw6a, hv5x, hw15b, hs15, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t6 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [hw15a, hv7x, hw7a, S.tr2s hv2 hd0 hu hw hp15 hp6 ho15x, fastC2_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp15 hp6 ho15x, hs15, h01, hw2b, hv6x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t2 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [hw2a, hv5x, hw15b, S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw2a, hv5x, hw15b, S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t3 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [hv10p, S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, hw15a, hv9x, hv11x, hw11a, hw10b, fastC2_neg_144 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, hs15, h01, hw10b, hv10p, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t10 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv3 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv3 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1s hv3 hd0 hu hw hp10 hp15 ho15p, hw10a, hs15, fastC2_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw10a, hv5x, hw15b, S.tr1s hv3 hd0 hu hw hp10 hp15 ho15p, fastC2_neg_145 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [h01, hv5x, hv7x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t6 with ho14x | ho14p
                                                                          · linarith only [hw14a, hw7a, S.tr2s hv2 hd0 hu hw hp14 hp6 ho14x, fastC2_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t2 with ho14x | ho14p
                                                                            · linarith only [hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv2 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_129 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw2a, hv5x, hv7x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, fastC2_neg_130 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t3 with ho14x | ho14p
                                                                          · linarith only [hw10b, hv10p, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, hw14a, hw7a, hw6a, fastC2_neg_131 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t10 with ho14x | ho14p
                                                                            · linarith only [hw3a, hw10b, S.tr2s hv3 hd0 hu hw hp14 hp10 ho14x, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, fastC2_neg_132 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw10a, hv5x, hv7x, hw14b, S.tr1s hv3 hd0 hu hw hp10 hp14 ho14p, fastC2_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t8 with ho13x | ho13p
                                                          · linarith only [hw13a, hv12p, hv4p, hv5x, hv7x, hw8b, S.tr1s hv1 hd0 hu hw hp13 hp8 ho13x, fastC2_neg_118 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t1 with ho13x | ho13p
                                                            · linarith only [hv4p, h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, hw13a, hv12p, fastC2_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw10b, hw12b, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t6 with ho13x | ho13p
                                                          · linarith only [hv12p, hv4p, hw6b, S.tr2s hv2 hd0 hu hw hp13 hp6 ho13x, hw13a, fastC2_neg_121 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t2 with ho13x | ho13p
                                                            · linarith only [S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv2 hd0 hu hw hp6 hp13 ho13p, hw6a, hw2b, fastC2_neg_122 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw10b, hw12b, hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC2_neg_123 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t3 with ho13x | ho13p
                                                          · linarith only [hv10p, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, hw13a, hv12p, hv4p, hw10b, fastC2_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t10 with ho13x | ho13p
                                                            · linarith only [hw10b, S.tr2s hv3 hd0 hu hw hp13 hp10 ho13x, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC2_neg_125 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp10 hp13 ho13p, hw12b, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t8 with ho12x | ho12p
                                            · linarith only [hv10p, hw3a, hv5x, hv7x, hw8b, S.tr1s hv1 hd0 hu hw hp12 hp8 ho12x, hw12a, fastC2_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t1 with ho12x | ho12p
                                              · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, hw12a, hw10a, h10, fastC2_neg_110 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw10b, hw12b, fastC2_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t6 with ho12x | ho12p
                                            · linarith only [hv10p, hw3a, hv5x, hv7x, hw7a, S.tr2s hv2 hd0 hu hw hp12 hp6 ho12x, hw12a, fastC2_neg_112 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t2 with ho12x | ho12p
                                              · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv2 hd0 hu hw hp6 hp12 ho12p, hw6a, hw2b, fastC2_neg_113 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hw10b, hw12b, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t3 with ho12x | ho12p
                                            · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, hv10p, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t10 with ho12x | ho12p
                                              · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp10 ho12x, hw12a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr1s hv3 hd0 hu hw hp10 hp12 ho12p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t5 with ho11x | ho11p
                                          · linarith only [hv9p, hw7a, hw6a, hv5x, S.tr1 hv0 hp11 hp5 ho11x, S.tr2 hv0 hp9 hp11 ho11p, fastC2_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t0 with ho11x | ho11p
                                            · linarith only [hw6a, S.tr1 hv0 hp11 hp0 ho11x, S.tr2 hv0 hp5 hp11 ho11p, hv7x, hw7a, fastC2_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t4 with ho11x | ho11p
                                              · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hv4p, hw11b, S.tr2 hv0 hp4 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp8 ho11x, hw11a, hv5x, hv7x, hw8b, fastC2_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t1 with ho11x | ho11p
                                        · linarith only [S.tr2s hv1 hd0 hu hw hp8 hp11 ho11p, hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t6 with ho11x | ho11p
                                      · linarith only [hw11a, hw2b, hv6x, S.tr2s hv2 hd0 hu hw hp11 hp6 ho11x, fastC2_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp11 ho11p, hw6a, hw2b, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw11b, S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, fastC2_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t3 with ho11x | ho11p
                                      · linarith only [hw10b, hv10p, S.tr2s hv3 hd0 hu hw hp11 hp3 ho11x, hw11a, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t10 with ho11x | ho11p
                                        · linarith only [hw10b, S.tr2s hv3 hd0 hu hw hp11 hp10 ho11x, hw11a, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv10p, hw3a, hw11b, S.tr1s hv3 hd0 hu hw hp10 hp11 ho11p, fastC2_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t0 with ho9x | ho9p
                                · linarith only [hv7x, hw7a, hw6a, S.tr1 hv0 hp9 hp0 ho9x, S.tr2 hv0 hp5 hp9 ho9p, fastC2_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · linarith only [hv5x, hv7x, hw8b, S.tr1s hv1 hd0 hu hw hp9 hp8 ho9x, hw9a, fastC2_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [S.tr2s hv1 hd0 hu hw hp8 hp9 ho9p, hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC2_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC2_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hv5x, hv7x, hw7a, S.tr2s hv2 hd0 hu hw hp9 hp6 ho9x, fastC2_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp6 hp9 ho9p, hw6a, fastC2_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, hw9b, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · linarith only [hw9a, hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, fastC2_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, hw3a, hw9b, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hv5x, hv7x, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC2_neg_34 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [hw8a, hw7a, S.tr2s hv2 hd0 hu hw hp8 hp6 ho8x, fastC2_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, S.tr1s hv2 hd0 hu hw hp6 hp8 ho8p, hw6a, hw2b, fastC2_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hv5x, hv7x, hw8b, S.tr1s hv2 hd0 hu hw hp2 hp8 ho8p, hw2a, fastC2_neg_37 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [hw7a, hw6a, hw3b, S.tr2s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hv5x, hv7x, hw8b, S.tr1s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, fastC2_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp5 hp7 ho7p, hw5a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2 hv0 hp4 hp7 ho7p, hv4p, hw2b, hv6x, hw7b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw6a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, fastC2_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hv6x, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, hw2b, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [hw7a, S.tr1s hv2 hd0 hu hw hp7 hp6 ho7x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp6 hp7 ho7p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp2 hp7 ho7p, hv6x, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw6a, hw3b, S.tr1s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv3 hd0 hu hw hp3 hp7 ho7p, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                · have hv6p := S.tr1s hv2 hd0 hu hw hp2 hp6 ho6p
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [hw2a, hv5x, S.tr1 hv0 hp7 hp5 ho7x, hw7a, hv6p, fastC2_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw5a, S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp5 hp7 ho7p, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                        · have hv7p := S.tr2 hv0 hp4 hp7 ho7p
                          obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl8 : N0 + ((3 / 2) + 2 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t8 t5 with ho8x | ho8p
                            · linarith only [hv4p, hv5x, S.tr1 hv0 hp8 hp5 ho8x, hw8a, hv7p, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t0 with ho8x | ho8p
                              · linarith only [hw8a, hv7p, hv4p, S.tr1 hv0 hp8 hp0 ho8x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t8 t4 with ho8x | ho8p
                                · linarith only [hw8a, hv7p, S.tr1 hv0 hp8 hp4 ho8x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t8 t7 with ho8x | ho8p
                                  · linarith only [S.tr2 hv0 hp8 hp7 ho8x, hw8a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1 hv0 hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, hw8a, fastC2_neg_149 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw6b, hw7b, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t2 with ho8x | ho8p
                            · linarith only [hw8a, hw7a, hv6p, S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, fastC2_neg_150 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t6 with ho8x | ho8p
                              · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp6 ho8x, S.tr1s hv2 hd0 hu hw hp2 hp8 ho8p, hw2a, hw6b, fastC2_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw7b, hw8b, S.tr1s hv2 hd0 hu hw hp6 hp8 ho8p, fastC2_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t3 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, hw3b, S.tr2s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                            · have hv8p := S.tr1s hv3 hd0 hu hw hp3 hp8 ho8p
                              obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                              have hl9 : N0 + (3 + 1 * c + 1 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl0]
                              rcases hall i with hi | hi | hi | hi <;> subst hi
                              · rcases le_total t9 t5 with ho9x | ho9p
                                · linarith only [S.tr1 hv0 hp9 hp5 ho9x, hw9a, hv5x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t0 with ho9x | ho9p
                                  · linarith only [hw9a, S.tr1 hv0 hp9 hp0 ho9x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t4 with ho9x | ho9p
                                    · linarith only [S.tr2 hv0 hp0 hp9 ho9p, hw6b, hw7b, hv7p, S.tr1 hv0 hp9 hp4 ho9x, fastC2_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t9 t7 with ho9x | ho9p
                                      · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw9b, S.tr1 hv0 hp7 hp9 ho9p, hv7p, hv4p, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t1 with ho9x | ho9p
                                · linarith only [hw9a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC2_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC2_neg_154 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t2 with ho9x | ho9p
                                · linarith only [hv6p, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, hw9a, hw6b, fastC2_neg_155 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t6 with ho9x | ho9p
                                  · linarith only [hw6b, S.tr2s hv2 hd0 hu hw hp9 hp6 ho9x, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hw9b, S.tr1s hv2 hd0 hu hw hp6 hp9 ho9p, hv6p, hw2a, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t3 with ho9x | ho9p
                                · have hv9x := S.tr1s hv3 hd0 hu hw hp9 hp3 ho9x
                                  obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                  have hl10 : N0 + ((15 / 4) + (-1 / 2) * c + 1 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                  · rcases le_total t10 t5 with ho10x | ho10p
                                    · linarith only [hv5x, S.tr1 hv0 hp10 hp5 ho10x, hw10a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [S.tr1 hv0 hp10 hp0 ho10x, hw10a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp4 ho10x, S.tr2 hv0 hp0 hp10 ho10p, hw6b, hw7b, hv7p, fastC2_neg_159 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t7 with ho10x | ho10p
                                          · have hv10p := S.tr2 hv0 hp4 hp10 ho10p
                                            have hv10x := S.tr2 hv0 hp10 hp7 ho10x
                                            obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 2 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                            have hl11 : N0 + (2 + 3 * c + 3 * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl2]
                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                            · rcases le_total t11 t5 with ho11x | ho11p
                                              · linarith only [hw2a, hv5x, S.tr1 hv0 hp11 hp5 ho11x, hw11a, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t0 with ho11x | ho11p
                                                · linarith only [hw11a, hw2a, S.tr1 hv0 hp11 hp0 ho11x, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t11 t4 with ho11x | ho11p
                                                  · linarith only [S.tr2 hv0 hp0 hp11 ho11p, hw10b, hv10p, S.tr1 hv0 hp11 hp4 ho11x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t10 with ho11x | ho11p
                                                    · linarith only [S.tr2 hv0 hp4 hp11 ho11p, hv4p, hw10b, S.tr1 hv0 hp11 hp10 ho11x, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t7 with ho11x | ho11p
                                                      · have hv11p := S.tr2 hv0 hp10 hp11 ho11p
                                                        have hv11x := S.tr2 hv0 hp11 hp7 ho11x
                                                        obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl12 : N0 + (2 + 2 * c + 3 * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl2]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t12 t5 with ho12x | ho12p
                                                          · have hv12x := S.tr1 hv0 hp12 hp5 ho12x
                                                            obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-2) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl13 : N0 + (3 + 1 * c + (-2) * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl0]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t13 t12 with ho13x | ho13p
                                                              · linarith only [S.tr2 hv0 hp13 hp12 ho13x, hw13a, hv5x, hv12x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t5 with ho13x | ho13p
                                                                · have hv13p := S.tr1 hv0 hp12 hp13 ho13p
                                                                  have hv13x := S.tr1 hv0 hp13 hp5 ho13x
                                                                  obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                  have hl14 : N0 + ((3 / 2) + 2 * c + 2 * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl7]
                                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                  · rcases le_total t14 t12 with ho14x | ho14p
                                                                    · linarith only [hw8b, hv8p, hv9x, hw9a, hv5x, hv12x, S.tr2 hv0 hp14 hp12 ho14x, hw14a, fastC2_neg_189 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t13 with ho14x | ho14p
                                                                      · linarith only [hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, S.tr2 hv0 hp14 hp13 ho14x, hw14a, fastC2_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t5 with ho14x | ho14p
                                                                        · linarith only [S.tr2 hv0 hp14 hp5 ho14x, hw14a, hw8b, hv8p, hv9x, hw9a, hv5x, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t0 with ho14x | ho14p
                                                                          · linarith only [hw9a, S.tr1 hv0 hp14 hp0 ho14x, hw14a, hw8b, hv8p, hv9x, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t4 with ho14x | ho14p
                                                                            · linarith only [hv7p, S.tr2 hv0 hp14 hp4 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t10 with ho14x | ho14p
                                                                              · linarith only [hv10x, S.tr2 hv0 hp14 hp10 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t11 with ho14x | ho14p
                                                                                · linarith only [hw14a, hv11x, S.tr2 hv0 hp14 hp11 ho14x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t7 with ho14x | ho14p
                                                                                  · linarith only [S.tr2 hv0 hp14 hp7 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1 hv0 hp7 hp14 ho14p, hw14b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t1 with ho14x | ho14p
                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x, hw14a, hw8b, hv8p, hv9x, hw9a, h10, fastC2_neg_192 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · have hv14p := S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p
                                                                      obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 0 * c + 6 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                      have hl15 : N0 + ((3 / 2) + 1 * c + 6 * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl7]
                                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                      · rcases le_total t15 t12 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw8b, hv8p, hv9x, hw9a, hv5x, hv12x, S.tr2 hv0 hp15 hp12 ho15x, fastC2_neg_199 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t13 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, S.tr2 hv0 hp15 hp13 ho15x, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t5 with ho15x | ho15p
                                                                            · linarith only [hv5x, S.tr1 hv0 hp15 hp5 ho15x, hw15a, hw8b, hv8p, hv9x, hw9a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t0 with ho15x | ho15p
                                                                              · linarith only [S.tr1 hv0 hp15 hp0 ho15x, hw15a, hw8b, hv8p, hv9x, hw9a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t4 with ho15x | ho15p
                                                                                · linarith only [S.tr2 hv0 hp15 hp4 ho15x, hw15a, hv7p, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t10 with ho15x | ho15p
                                                                                  · linarith only [S.tr2 hv0 hp15 hp10 ho15x, hw15a, hv10x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t11 with ho15x | ho15p
                                                                                    · linarith only [S.tr2 hv0 hp15 hp11 ho15x, hw15a, hv11x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t7 with ho15x | ho15p
                                                                                      · linarith only [hw7b, S.tr2 hv0 hp15 hp7 ho15x, S.tr1 hv0 hp11 hp15 ho15p, hv11p, hv10p, hv4p, hw6b, fastC2_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw15b, S.tr1 hv0 hp7 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t1 with ho15x | ho15p
                                                                        · linarith only [hw14b, hv14p, S.tr1s hv1 hd0 hu hw hp15 hp1 ho15x, hw15a, fastC2_neg_201 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t14 with ho15x | ho15p
                                                                          · linarith only [hw7b, hw14b, S.tr1s hv1 hd0 hu hw hp15 hp14 ho15x, S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, h01, hw6b, fastC2_neg_202 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · have hv15p := S.tr2s hv1 hd0 hu hw hp14 hp15 ho15p
                                                                            obtain ⟨i, t16, ⟨hw16a, hw16b⟩, hp16⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                            have hl16 : N0 + ((3 / 2) + 2 * c + 3 * u + 0 * w) ≤ t16 := by linarith only [hw16a, hl7]
                                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                            · rcases le_total t16 t12 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2 hv0 hp16 hp12 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hv5x, hv12x, fastC2_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv12x, S.tr2 hv0 hp16 hp12 ho16x, hs16, h01, hv5x, fastC2_neg_210 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t13 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t5 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw9a, hv5x, S.tr2 hv0 hp16 hp5 ho16x, hw16a, hw8b, hv8p, hv9x, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw9a, hv5x, S.tr2 hv0 hp16 hp5 ho16x, hw16a, hw8b, hv8p, hv9x, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t0 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hv8p, hv9x, hw9a, hs16, hw16a, hw8b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw8b, hv8p, hv9x, hw9a, S.tr2 hv0 hp16 hp0 ho16x, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t4 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw8b, hv8p, hv9x, hw9a, hs16, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv7p, S.tr2 hv0 hp16 hp4 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t10 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hs16, S.tr1 hv0 hp4 hp16 ho16p, hv4p, fastC2_neg_212 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv10x, S.tr2 hv0 hp16 hp10 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t16 t11 with ho16x | ho16p
                                                                                          · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                            · linarith only [S.tr1 hv0 hp10 hp16 ho16p, hv10p, hv4p, hs16, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv11x, S.tr2 hv0 hp16 hp11 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t16 t7 with ho16x | ho16p
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [S.tr2 hv0 hp16 hp7 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr2 hv0 hp16 hp7 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [hv8p, hv9x, hw9a, hs16, S.tr1 hv0 hp7 hp16 ho16p, hw8b, fastC2_neg_213 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr1 hv0 hp7 hp16 ho16p, hw16b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t1 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hw8b, hv8p, hv9x, hw9a, hs16, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv14p, S.tr2s hv1 hd0 hu hw hp16 hp1 ho16x, hw16a, hw15b, hv15p, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t14 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp14 ho16x, hw16a, hw15b, hv15p, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp14 ho16x, hw16a, hw15b, hv15p, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t15 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp15 ho16x, S.tr1s hv1 hd0 hu hw hp14 hp16 ho16p, hw14a, hw15b, fastC2_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp15 ho16x, S.tr1s hv1 hd0 hu hw hp14 hp16 ho16p, hw14a, hw15b, fastC2_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hs16, S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, hv14p, h01, fastC2_neg_215 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, hw14a, hw16b, fastC2_neg_216 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t2 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp2 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hw6b, hv6p, fastC2_neg_217 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv6p, S.tr2s hv2 hd0 hu hw hp16 hp2 ho16x, hs16, h01, hw6b, fastC2_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t6 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp6 ho16x, S.tr1s hv2 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp6 ho16x, S.tr1s hv2 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp6 hp16 ho16p, hw6a, fastC2_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hw16b, S.tr1s hv2 hd0 hu hw hp6 hp16 ho16p, hw7b, fastC2_neg_221 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t9 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hv9x, S.tr2s hv3 hd0 hu hw hp16 hp9 ho16x, hw16a, hw8b, hv8p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv9x, S.tr2s hv3 hd0 hu hw hp16 hp9 ho16x, hw16a, hw8b, hv8p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t3 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp9 hp16 ho16p, hw9a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp3 ho16x, hw16a, hw8b, hv8p, fastC2_neg_224 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t8 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw3a, hw6b, hw7b, hw8b, S.tr2s hv3 hd0 hu hw hp16 hp8 ho16x, S.tr1s hv3 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw3a, hw6b, hw7b, hw8b, S.tr2s hv3 hd0 hu hw hp16 hp8 ho16x, S.tr1s hv3 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp8 hp16 ho16p, hv8p, hv9x, hw9a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw7b, hw16b, S.tr1s hv3 hd0 hu hw hp8 hp16 ho16p, hv8p, hv9x, hw9a, hw6b, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t2 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw8b, hv8p, hv9x, hw9a, hw6b, hv6p, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_203 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t6 with ho15x | ho15p
                                                                          · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, hw2a, hw6b, S.tr2s hv2 hd0 hu hw hp15 hp6 ho15x, fastC2_neg_204 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp15 ho15p, hw7b, hw15b, fastC2_neg_205 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t9 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw8b, hv8p, hv9x, S.tr2s hv3 hd0 hu hw hp15 hp9 ho15x, fastC2_neg_82 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t3 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, fastC2_neg_206 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t8 with ho15x | ho15p
                                                                            · linarith only [hw8b, S.tr2s hv3 hd0 hu hw hp15 hp8 ho15x, S.tr1s hv3 hd0 hu hw hp3 hp15 ho15p, hv9x, hw9a, hw6b, hw7b, fastC2_neg_207 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw15b, S.tr1s hv3 hd0 hu hw hp8 hp15 ho15p, hv8p, hv9x, hw9a, hw6b, hw7b, fastC2_neg_208 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t2 with ho14x | ho14p
                                                                    · linarith only [hw7a, hv6p, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, hw14a, fastC2_neg_193 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t6 with ho14x | ho14p
                                                                      · linarith only [hw2a, hw6b, S.tr2s hv2 hd0 hu hw hp14 hp6 ho14x, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, fastC2_neg_194 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw7b, hw14b, S.tr1s hv2 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t9 with ho14x | ho14p
                                                                    · linarith only [hw14a, hw8b, hv8p, hv9x, S.tr2s hv3 hd0 hu hw hp14 hp9 ho14x, fastC2_neg_196 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t3 with ho14x | ho14p
                                                                      · linarith only [hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, hw14a, fastC2_neg_197 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t8 with ho14x | ho14p
                                                                        · linarith only [hw7b, hw8b, S.tr2s hv3 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, hw3a, hw6b, fastC2_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp14 ho14p, hv8p, hv9x, hw9a, hw6b, hw7b, hw14b, fastC2_neg_198 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t0 with ho13x | ho13p
                                                                  · linarith only [hv12x, hw12a, hw2a, S.tr1 hv0 hp13 hp0 ho13x, S.tr2 hv0 hp5 hp13 ho13p, fastC2_neg_179 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                                    · linarith only [hv10p, S.tr1 hv0 hp13 hp4 ho13x, S.tr2 hv0 hp0 hp13 ho13p, hw10b, fastC2_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t10 with ho13x | ho13p
                                                                      · linarith only [hw13b, S.tr2 hv0 hp4 hp13 ho13p, hv4p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t11 with ho13x | ho13p
                                                                        · linarith only [hw13b, S.tr1 hv0 hp10 hp13 ho13p, hv10p, hv4p, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                                          · linarith only [hv10p, hv4p, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hw13b, S.tr1 hv0 hp7 hp13 ho13p, hw8b, hv8p, hv9x, hw9a, fastC2_neg_180 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t1 with ho13x | ho13p
                                                              · linarith only [S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, hw13a, h10, fastC2_neg_181 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_182 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t2 with ho13x | ho13p
                                                              · linarith only [hv6p, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, hw13a, hw6b, fastC2_neg_183 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t6 with ho13x | ho13p
                                                                · linarith only [hw6b, S.tr2s hv2 hd0 hu hw hp13 hp6 ho13x, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC2_neg_184 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp6 hp13 ho13p, hw6a, fastC2_neg_185 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t9 with ho13x | ho13p
                                                              · linarith only [hw6b, hw7b, hw8b, hv8p, hv9x, S.tr2s hv3 hd0 hu hw hp13 hp9 ho13x, hw13a, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t3 with ho13x | ho13p
                                                                · linarith only [S.tr1s hv3 hd0 hu hw hp9 hp13 ho13p, hw9a, hw6b, hw7b, hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, fastC2_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t8 with ho13x | ho13p
                                                                  · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hv9x, hw9a, fastC2_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv9x, hw9a, hw13b, S.tr2s hv3 hd0 hu hw hp8 hp13 ho13p, hv8p, fastC2_neg_188 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t0 with ho12x | ho12p
                                                            · linarith only [S.tr2 hv0 hp5 hp12 ho12p, hw5a, S.tr1 hv0 hp12 hp0 ho12x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t4 with ho12x | ho12p
                                                              · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw10b, hv10p, fastC2_neg_175 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t12 t10 with ho12x | ho12p
                                                                · linarith only [S.tr1 hv0 hp12 hp10 ho12x, S.tr2 hv0 hp4 hp12 ho12p, hv4p, hw10b, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t12 t11 with ho12x | ho12p
                                                                  · linarith only [S.tr2 hv0 hp10 hp12 ho12p, hv10p, hv4p, hw6b, hv6p, hw12b, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                                    · linarith only [hv4p, hw6b, hv6p, hw12b, S.tr2 hv0 hp11 hp12 ho12p, hv11p, hv10p, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw9a, hw6b, hv6p, hw12b, S.tr1 hv0 hp7 hp12 ho12p, hw8b, hv8p, hv9x, fastC2_neg_176 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t1 with ho12x | ho12p
                                                          · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, hw12a, hw2a, h10, fastC2_neg_170 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv6p, hw12b, S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw6b, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t2 with ho12x | ho12p
                                                          · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, hw12a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t6 with ho12x | ho12p
                                                            · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [S.tr2s hv2 hd0 hu hw hp6 hp12 ho12p, hv6p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t9 with ho12x | ho12p
                                                          · linarith only [hw7b, hw8b, hv8p, hv9x, S.tr1s hv3 hd0 hu hw hp12 hp9 ho12x, hw12a, hw2a, hw6b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t3 with ho12x | ho12p
                                                            · linarith only [hw9a, hw6b, hw7b, hw8b, hv8p, S.tr1s hv3 hd0 hu hw hp12 hp3 ho12x, S.tr2s hv3 hd0 hu hw hp9 hp12 ho12p, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t8 with ho12x | ho12p
                                                              · linarith only [S.tr1s hv3 hd0 hu hw hp12 hp8 ho12x, S.tr2s hv3 hd0 hu hw hp3 hp12 ho12p, hw3a, hw6b, hw7b, hw8b, fastC2_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv9x, hw9a, hw6b, hv6p, hw12b, S.tr2s hv3 hd0 hu hw hp8 hp12 ho12p, hv8p, fastC2_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw6b, hv6p, hw11b, S.tr1 hv0 hp7 hp11 ho11p, hw8b, hv8p, hv9x, hw9a, fastC2_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t1 with ho11x | ho11p
                                              · linarith only [hw11a, hw2a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_170 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, h01, hw6b, hv6p, fastC2_neg_171 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t2 with ho11x | ho11p
                                              · linarith only [hw11a, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_172 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t6 with ho11x | ho11p
                                                · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, hw2a, hw6b, S.tr2s hv2 hd0 hu hw hp11 hp6 ho11x, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · linarith only [hv6p, hw11b, S.tr1s hv2 hd0 hu hw hp6 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t9 with ho11x | ho11p
                                              · linarith only [hv8p, hv9x, S.tr2s hv3 hd0 hu hw hp11 hp9 ho11x, hw11a, hw2a, hw6b, hw7b, hw8b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t3 with ho11x | ho11p
                                                · linarith only [hw7b, hw8b, hv8p, S.tr1s hv3 hd0 hu hw hp11 hp3 ho11x, hw11a, hw2a, hw6b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t11 t8 with ho11x | ho11p
                                                  · linarith only [hw6b, hw7b, hw8b, S.tr1s hv3 hd0 hu hw hp11 hp8 ho11x, S.tr2s hv3 hd0 hu hw hp3 hp11 ho11p, hv9x, hw9a, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [hw9a, hw6b, hv6p, hw11b, S.tr2s hv3 hd0 hu hw hp8 hp11 ho11p, hv8p, hv9x, fastC2_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw10b, S.tr1 hv0 hp7 hp10 ho10p, hw8b, hv8p, hv9x, hw9a, fastC2_neg_160 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, hw10a, fastC2_neg_161 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC2_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw6b, hv6p, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, hw10a, fastC2_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t6 with ho10x | ho10p
                                      · linarith only [hw2a, hw6b, S.tr2s hv2 hd0 hu hw hp10 hp6 ho10x, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, fastC2_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hv9x, hw9a, hw10b, S.tr1s hv2 hd0 hu hw hp6 hp10 ho10p, hw7b, hw8b, hv8p, fastC2_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · linarith only [hw8b, hv8p, hv9x, S.tr2s hv3 hd0 hu hw hp10 hp9 ho10x, hw10a, hw6b, hw7b, fastC2_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t3 with ho10x | ho10p
                                      · linarith only [hw7b, hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, S.tr1s hv3 hd0 hu hw hp9 hp10 ho10p, hw9a, hw6b, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t8 with ho10x | ho10p
                                        · linarith only [hw10b, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hv9x, hw9a, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp10 ho10p, hv8p, hv9x, hw9a, hw10b, fastC2_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t8 with ho9x | ho9p
                                  · linarith only [hw7b, hw8b, S.tr1s hv3 hd0 hu hw hp9 hp8 ho9x, S.tr2s hv3 hd0 hu hw hp3 hp9 ho9p, hw3a, hw6b, fastC2_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hw9b, S.tr2s hv3 hd0 hu hw hp8 hp9 ho9p, hv8p, hw3a, fastC2_neg_158 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, hv6p, fastC2_neg_146 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [h01, hw6b, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t2 with ho7x | ho7p
                    · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp2 ho7x, hw7a, hv6p, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t6 with ho7x | ho7p
                      · linarith only [hw7a, S.tr1s hv2 hd0 hu hw hp7 hp6 ho7x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp6 hp7 ho7p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw3b, S.tr1s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, hv6p, hw2a, fastC2_neg_147 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv3 hd0 hu hw hp3 hp7 ho7p, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t4 with ho5x | ho5p
              · linarith only [hw5b, S.tr2 hv0 hp0 hp5 ho5p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4p, hw5b, S.tr1 hv0 hp4 hp5 ho5p, fastC2_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · have hv5x := S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + (3 + 0 * c + 3 * u + 0 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · have hv6x := S.tr1 hv0 hp6 hp0 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((7 / 2) + 0 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl0]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [S.tr1 hv0 hp7 hp6 ho7x, hw7a, hv6x, fastC2_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw6a, S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp6 hp7 ho7p, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw7b, S.tr2 hv0 hp4 hp7 ho7p, hv4p, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [S.tr1s hv1 hd0 hu hw hp7 hp5 ho7x, hw7a, hw5b, fastC2_neg_227 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t1 with ho7x | ho7p
                      · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp7 ho7p, hw5a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, fastC2_neg_228 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t2 with ho7x | ho7p
                    · have hv7x := S.tr2s hv2 hd0 hu hw hp7 hp2 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · have hv8x := S.tr1 hv0 hp8 hp6 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + ((3 / 4) + (-1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + ((9 / 4) + (1 / 2) * c + (-3) * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl8]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [hw9a, S.tr2 hv0 hp9 hp8 ho9x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hs9, h01, hv6x, hv8x, S.tr2 hv0 hp9 hp8 ho9x, fastC2_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t6 with ho9x | ho9p
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t0 with ho9x | ho9p
                                · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                  · linarith only [S.tr1 hv0 hp6 hp9 ho9p, hv8x, hw9b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1 hv0 hp6 hp9 ho9p, hv8x, hw9b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                    · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hv6x, hv8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hv6x, hv8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                    · linarith only [hv4p, hv6x, hv8x, hw9b, S.tr1 hv0 hp4 hp9 ho9p, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv4p, hv6x, hv8x, hw9b, S.tr1 hv0 hp4 hp9 ho9p, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t5 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · have hv9x := S.tr2s hv1 hd0 hu hw hp9 hp5 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 0 * c + 6 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + ((3 / 2) + 1 * c + 6 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl8]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [S.tr2 hv0 hp10 hp8 ho10x, hw10a, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t6 with ho10x | ho10p
                                    · linarith only [S.tr1 hv0 hp8 hp10 ho10p, hw10b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hw10b, S.tr1 hv0 hp6 hp10 ho10p, hv8x, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [hv8x, hw10b, S.tr2 hv0 hp0 hp10 ho10p, hv6x, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [S.tr2 hv0 hp4 hp10 ho10p, hv4p, hv6x, hv8x, hw10b, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t9 with ho10x | ho10p
                                  · linarith only [hw9b, S.tr1s hv1 hd0 hu hw hp10 hp9 ho10x, hw10a, fastC2_neg_234 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t5 with ho10x | ho10p
                                    · linarith only [hw9a, hw8a, hw7a, hw5b, S.tr1s hv1 hd0 hu hw hp10 hp5 ho10x, S.tr2s hv1 hd0 hu hw hp9 hp10 ho10p, fastC2_neg_235 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp10 ho10p, hw5a, hv6x, hv8x, hw10b, fastC2_neg_236 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, hv6x, hv8x, hw10b, fastC2_neg_237 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hw8a, S.tr2s hv2 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC2_neg_238 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw7a, hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp7 hp10 ho10p, fastC2_neg_239 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, hv6x, hv8x, hw10b, fastC2_neg_240 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · have hv10x := S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + ((15 / 4) + (-1 / 2) * c + (-1) * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [hw11a, hv6x, hv8x, S.tr2 hv0 hp11 hp8 ho11x, fastC2_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hv6x, S.tr1 hv0 hp11 hp6 ho11x, hw11a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t0 with ho11x | ho11p
                                          · linarith only [S.tr2 hv0 hp6 hp11 ho11p, hw6a, S.tr1 hv0 hp11 hp0 ho11x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t4 with ho11x | ho11p
                                            · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hv4p, hw11b, S.tr2 hv0 hp4 hp11 ho11p, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t9 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp9 ho11x, hw11a, hv6x, hv8x, hw9b, fastC2_neg_130 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hw11a, hw5b, S.tr1s hv1 hd0 hu hw hp11 hp5 ho11x, fastC2_neg_242 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp11 ho11p, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hw8a, S.tr2s hv2 hd0 hu hw hp11 hp7 ho11x, hw11a, hv6x, hv8x, fastC2_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, S.tr1s hv2 hd0 hu hw hp7 hp11 ho11p, hw7a, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw11b, S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t10 with ho11x | ho11p
                                      · linarith only [hw3b, hv10x, S.tr1s hv3 hd0 hu hw hp11 hp10 ho11x, hw11a, fastC2_neg_244 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [hw10a, hw8a, hw7a, hw3b, S.tr1s hv3 hd0 hu hw hp11 hp3 ho11x, S.tr2s hv3 hd0 hu hw hp10 hp11 ho11p, fastC2_neg_123 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw7a, hw11b, S.tr2s hv3 hd0 hu hw hp3 hp11 ho11p, hv10x, hw10a, hw8a, fastC2_neg_245 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hw3a, hv6x, hv8x, hw10b, fastC2_neg_241 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp9 hp5 ho9x, hs9, hv5x, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw5a, hv6x, hv8x, hw9b, S.tr1s hv1 hd0 hu hw hp5 hp9 ho9p, fastC2_neg_231 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [h01, hv6x, hv8x, hw9b, hs9, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [h01, hv6x, hv8x, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [h01, hv6x, hv8x, hw9b, hs9, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [S.tr2s hv2 hd0 hu hw hp9 hp7 ho9x, hw9a, hw8a, fastC2_neg_138 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hs9, h01, hw2b, hv7x, S.tr2s hv2 hd0 hu hw hp9 hp7 ho9x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw2a, hv6x, hv8x, hw9b, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw2a, hv6x, hv8x, hw9b, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [hw8a, hw7a, hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hw9a, fastC2_neg_232 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hs9, h01, fastC2_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [hw3a, hv6x, hv8x, hw9b, S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, fastC2_neg_233 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw3a, hv6x, hv8x, hw9b, S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, fastC2_neg_233 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr2 hv0 hp6 hp8 ho8p, hw6a, S.tr1 hv0 hp8 hp0 ho8x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw4b, S.tr1 hv0 hp8 hp4 ho8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw2b, hv7x, hw8b, S.tr2 hv0 hp4 hp8 ho8p, hv4p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t5 with ho8x | ho8p
                        · linarith only [hw7a, hw5b, S.tr1s hv1 hd0 hu hw hp8 hp5 ho8x, hw8a, fastC2_neg_229 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp5 hp8 ho8p, hw5a, h10, fastC2_neg_230 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw2b, hv7x, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hv7x, hw8b, S.tr2s hv2 hd0 hu hw hp2 hp8 ho8p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [hw7a, hw3b, S.tr1s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw2b, hv7x, hw8b, S.tr2s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, fastC2_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                    · have hv7p := S.tr1s hv2 hd0 hu hw hp2 hp7 ho7p
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [hw2a, hv6x, S.tr1 hv0 hp8 hp6 ho8x, hw8a, hv7p, fastC2_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr2 hv0 hp6 hp8 ho8p, hw6a, S.tr1 hv0 hp8 hp0 ho8x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw4b, S.tr1 hv0 hp8 hp4 ho8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                            · have hv8p := S.tr2 hv0 hp4 hp8 ho8p
                              obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                              have hl9 : N0 + ((3 / 2) + 2 * c + 0 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl8]
                              rcases hall i with hi | hi | hi | hi <;> subst hi
                              · rcases le_total t9 t6 with ho9x | ho9p
                                · linarith only [hw9a, hv8p, hv4p, hv6x, S.tr2 hv0 hp9 hp6 ho9x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t0 with ho9x | ho9p
                                  · linarith only [hv4p, S.tr1 hv0 hp9 hp0 ho9x, hw9a, hv8p, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t4 with ho9x | ho9p
                                    · linarith only [hw9a, hv8p, S.tr1 hv0 hp9 hp4 ho9x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t9 t8 with ho9x | ho9p
                                      · linarith only [hw9a, S.tr2 hv0 hp9 hp8 ho9x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t5 with ho9x | ho9p
                                · linarith only [hw9a, hv8p, hv4p, hw5b, S.tr1s hv1 hd0 hu hw hp9 hp5 ho9x, fastC2_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t1 with ho9x | ho9p
                                  · linarith only [hw9a, hv8p, hv4p, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC2_neg_149 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [h01, hw7b, hw8b, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t2 with ho9x | ho9p
                                · linarith only [hv4p, hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, hw9a, hv8p, fastC2_neg_247 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t7 with ho9x | ho9p
                                  · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp9 hp7 ho9x, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC2_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp9 ho9p, hw8b, hw9b, fastC2_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t3 with ho9x | ho9p
                                · linarith only [hv8p, hv4p, hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hw9a, fastC2_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                                · have hv9p := S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p
                                  obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                  have hl10 : N0 + (3 + 1 * c + 1 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                  · rcases le_total t10 t6 with ho10x | ho10p
                                    · linarith only [S.tr1 hv0 hp10 hp6 ho10x, hw10a, hv6x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [S.tr1 hv0 hp10 hp0 ho10x, hw10a, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp4 ho10x, S.tr2 hv0 hp0 hp10 ho10p, hw7b, hw8b, hv8p, fastC2_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t8 with ho10x | ho10p
                                          · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hv4p, hw10b, S.tr1 hv0 hp8 hp10 ho10p, hv8p, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t5 with ho10x | ho10p
                                    · linarith only [hw5b, S.tr1s hv1 hd0 hu hw hp10 hp5 ho10x, hw10a, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp5 hp10 ho10p, fastC2_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC2_neg_154 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, hw10a, fastC2_neg_155 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t7 with ho10x | ho10p
                                      · linarith only [hw2a, hw7b, S.tr2s hv2 hd0 hu hw hp10 hp7 ho10x, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw2a, hw10b, S.tr1s hv2 hd0 hu hw hp7 hp10 ho10p, hv7p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t3 with ho10x | ho10p
                                    · have hv10x := S.tr1s hv3 hd0 hu hw hp10 hp3 ho10x
                                      obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                      have hl11 : N0 + ((15 / 4) + (-1 / 2) * c + 1 * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hv6x, S.tr1 hv0 hp11 hp6 ho11x, hw11a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t0 with ho11x | ho11p
                                          · linarith only [hw11a, S.tr1 hv0 hp11 hp0 ho11x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t4 with ho11x | ho11p
                                            · linarith only [S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, hw7b, hw8b, hv8p, fastC2_neg_159 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t8 with ho11x | ho11p
                                              · have hv11p := S.tr2 hv0 hp4 hp11 ho11p
                                                have hv11x := S.tr2 hv0 hp11 hp8 ho11x
                                                obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 2 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                                have hl12 : N0 + (2 + 3 * c + 3 * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl2]
                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                · rcases le_total t12 t6 with ho12x | ho12p
                                                  · linarith only [S.tr1 hv0 hp12 hp6 ho12x, hw12a, hw2a, hv6x, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t0 with ho12x | ho12p
                                                    · linarith only [hw12a, hw2a, S.tr1 hv0 hp12 hp0 ho12x, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t4 with ho12x | ho12p
                                                      · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw11b, hv11p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t11 with ho12x | ho12p
                                                        · linarith only [S.tr2 hv0 hp4 hp12 ho12p, hv4p, hw11b, S.tr1 hv0 hp12 hp11 ho12x, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t8 with ho12x | ho12p
                                                          · have hv12p := S.tr2 hv0 hp11 hp12 ho12p
                                                            have hv12x := S.tr2 hv0 hp12 hp8 ho12x
                                                            obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl13 : N0 + (2 + 2 * c + 3 * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl2]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t13 t6 with ho13x | ho13p
                                                              · have hv13x := S.tr1 hv0 hp13 hp6 ho13x
                                                                obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-2) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                have hl14 : N0 + (3 + 1 * c + (-2) * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl0]
                                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                · rcases le_total t14 t13 with ho14x | ho14p
                                                                  · linarith only [hv6x, hv13x, S.tr2 hv0 hp14 hp13 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t6 with ho14x | ho14p
                                                                    · have hv14p := S.tr1 hv0 hp13 hp14 ho14p
                                                                      have hv14x := S.tr1 hv0 hp14 hp6 ho14x
                                                                      obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                      have hl15 : N0 + ((3 / 2) + 2 * c + 1 * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl8]
                                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                      · rcases le_total t15 t13 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw9b, hv9p, hv10x, hw10a, hv6x, hv13x, S.tr2 hv0 hp15 hp13 ho15x, fastC2_neg_253 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t14 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw9b, hv9p, hv10x, hw10a, hv6x, hv14x, S.tr2 hv0 hp15 hp14 ho15x, fastC2_neg_254 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t6 with ho15x | ho15p
                                                                            · linarith only [hv6x, S.tr2 hv0 hp15 hp6 ho15x, hw15a, hw9b, hv9p, hv10x, hw10a, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t0 with ho15x | ho15p
                                                                              · linarith only [hw10a, S.tr1 hv0 hp15 hp0 ho15x, hw15a, hw9b, hv9p, hv10x, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t4 with ho15x | ho15p
                                                                                · linarith only [S.tr2 hv0 hp15 hp4 ho15x, hw15a, hv8p, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t11 with ho15x | ho15p
                                                                                  · linarith only [S.tr2 hv0 hp15 hp11 ho15x, hw15a, hv11x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t12 with ho15x | ho15p
                                                                                    · linarith only [S.tr2 hv0 hp15 hp12 ho15x, hw15a, hv12x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t8 with ho15x | ho15p
                                                                                      · linarith only [hw15a, S.tr2 hv0 hp15 hp8 ho15x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw15b, S.tr1 hv0 hp8 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t5 with ho15x | ho15p
                                                                        · linarith only [hw5b, S.tr1s hv1 hd0 hu hw hp15 hp5 ho15x, hw15a, hw9b, hv9p, hv10x, hw10a, fastC2_neg_255 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t1 with ho15x | ho15p
                                                                          · linarith only [S.tr1s hv1 hd0 hu hw hp15 hp1 ho15x, hw15a, hw9b, hv9p, hv10x, hw10a, h10, fastC2_neg_256 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · have hv15p := S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p
                                                                            obtain ⟨i, t16, ⟨hw16a, hw16b⟩, hp16⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                            have hl16 : N0 + ((3 / 2) + 2 * c + 3 * u + 0 * w) ≤ t16 := by linarith only [hw16a, hl8]
                                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                            · rcases le_total t16 t13 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv13x, fastC2_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv13x, fastC2_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t14 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2 hv0 hp16 hp14 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv14x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2 hv0 hp16 hp14 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv14x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t6 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw10a, hv6x, S.tr2 hv0 hp16 hp6 ho16x, hw16a, hw9b, hv9p, hv10x, fastC2_neg_262 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw10a, hv6x, S.tr2 hv0 hp16 hp6 ho16x, hw16a, hw9b, hv9p, hv10x, fastC2_neg_262 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t0 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hv9p, hv10x, hw10a, hs16, hw16a, hw9b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw9b, hv9p, hv10x, hw10a, S.tr2 hv0 hp16 hp0 ho16x, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t4 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw9b, hv9p, hv10x, hw10a, hs16, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv8p, S.tr2 hv0 hp16 hp4 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t11 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hs16, S.tr1 hv0 hp4 hp16 ho16p, hv4p, fastC2_neg_212 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv11x, S.tr2 hv0 hp16 hp11 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t16 t12 with ho16x | ho16p
                                                                                          · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                            · linarith only [S.tr1 hv0 hp11 hp16 ho16p, hv11p, hv4p, hs16, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv12x, S.tr2 hv0 hp16 hp12 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t16 t8 with ho16x | ho16p
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [S.tr2 hv0 hp16 hp8 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr2 hv0 hp16 hp8 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [hv9p, hv10x, hw10a, hs16, S.tr1 hv0 hp8 hp16 ho16p, hw9b, fastC2_neg_213 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr1 hv0 hp8 hp16 ho16p, hw16b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t5 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hv5x, S.tr2s hv1 hd0 hu hw hp16 hp5 ho16x, hw16a, hw15b, hv15p, fastC2_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv5x, S.tr2s hv1 hd0 hu hw hp16 hp5 ho16x, hs16, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t1 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hv9p, hv10x, hw10a, hs16, hw16a, hw9b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp1 ho16x, hw16a, hw15b, hv15p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t15 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hv9p, hv10x, hw10a, hs16, hw16a, hw9b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw15b, S.tr2s hv1 hd0 hu hw hp16 hp15 ho16x, hw16a, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, h01, hs16, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [h01, hw7b, hw8b, hw16b, S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t2 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp2 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hw7b, hv7p, fastC2_neg_217 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv7p, S.tr2s hv2 hd0 hu hw hp16 hp2 ho16x, hs16, h01, hw7b, fastC2_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t7 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp7 ho16x, S.tr1s hv2 hd0 hu hw hp2 hp16 ho16p, hw2a, hw7b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp7 ho16x, S.tr1s hv2 hd0 hu hw hp2 hp16 ho16p, hw2a, hw7b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp7 hp16 ho16p, hw7a, fastC2_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hw16b, S.tr1s hv2 hd0 hu hw hp7 hp16 ho16p, hw8b, fastC2_neg_221 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t10 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hv10x, S.tr2s hv3 hd0 hu hw hp16 hp10 ho16x, hw16a, hw9b, hv9p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv10x, S.tr2s hv3 hd0 hu hw hp16 hp10 ho16x, hw16a, hw9b, hv9p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t3 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp10 hp16 ho16p, hw10a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp3 ho16x, hw16a, hw9b, hv9p, fastC2_neg_224 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t9 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw3a, hw7b, hw8b, hw9b, S.tr2s hv3 hd0 hu hw hp16 hp9 ho16x, S.tr1s hv3 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw3a, hw7b, hw8b, hw9b, S.tr2s hv3 hd0 hu hw hp16 hp9 ho16x, S.tr1s hv3 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp9 hp16 ho16p, hv9p, hv10x, hw10a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw8b, hw16b, S.tr1s hv3 hd0 hu hw hp9 hp16 ho16p, hv9p, hv10x, hw10a, hw7b, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t2 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw9b, hv9p, hv10x, hw10a, hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_257 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t7 with ho15x | ho15p
                                                                          · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, hw2a, hw7b, S.tr2s hv2 hd0 hu hw hp15 hp7 ho15x, fastC2_neg_258 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp15 ho15p, hw8b, hw15b, fastC2_neg_259 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t10 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw9b, hv9p, hv10x, S.tr2s hv3 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_260 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t3 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw9b, hv9p, S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, fastC2_neg_261 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t9 with ho15x | ho15p
                                                                            · linarith only [hw9b, S.tr2s hv3 hd0 hu hw hp15 hp9 ho15x, S.tr1s hv3 hd0 hu hw hp3 hp15 ho15p, hv10x, hw10a, hw7b, hw8b, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw15b, S.tr1s hv3 hd0 hu hw hp9 hp15 ho15p, hv9p, hv10x, hw10a, hw7b, hw8b, fastC2_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t0 with ho14x | ho14p
                                                                      · linarith only [hv13x, hw13a, hw2a, S.tr1 hv0 hp14 hp0 ho14x, S.tr2 hv0 hp6 hp14 ho14p, fastC2_neg_251 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t4 with ho14x | ho14p
                                                                        · linarith only [hw11b, hv11p, S.tr1 hv0 hp14 hp4 ho14x, S.tr2 hv0 hp0 hp14 ho14p, fastC2_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t11 with ho14x | ho14p
                                                                          · linarith only [hv4p, hw14b, S.tr2 hv0 hp4 hp14 ho14p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t12 with ho14x | ho14p
                                                                            · linarith only [hw14b, S.tr1 hv0 hp11 hp14 ho14p, hv11p, hv4p, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t8 with ho14x | ho14p
                                                                              · linarith only [hv11p, hv4p, hw14b, S.tr1 hv0 hp12 hp14 ho14p, hv12p, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hw10a, hw14b, S.tr1 hv0 hp8 hp14 ho14p, hw9b, hv9p, hv10x, fastC2_neg_180 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t5 with ho14x | ho14p
                                                                  · linarith only [hw14a, hw5b, S.tr1s hv1 hd0 hu hw hp14 hp5 ho14x, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t1 with ho14x | ho14p
                                                                    · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x, S.tr2s hv1 hd0 hu hw hp5 hp14 ho14p, fastC2_neg_252 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [h01, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, fastC2_neg_182 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t2 with ho14x | ho14p
                                                                  · linarith only [hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, hw14a, fastC2_neg_183 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t7 with ho14x | ho14p
                                                                    · linarith only [hw2a, hw7b, S.tr2s hv2 hd0 hu hw hp14 hp7 ho14x, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, fastC2_neg_184 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw7a, hw14b, S.tr1s hv2 hd0 hu hw hp7 hp14 ho14p, fastC2_neg_185 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t10 with ho14x | ho14p
                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp14 hp10 ho14x, hw14a, hw7b, hw8b, hw9b, hv9p, hv10x, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t3 with ho14x | ho14p
                                                                    · linarith only [S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, S.tr1s hv3 hd0 hu hw hp10 hp14 ho14p, hw10a, hw7b, hw8b, hw9b, hv9p, fastC2_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t9 with ho14x | ho14p
                                                                      · linarith only [hw3a, hw14b, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hv9p, hv10x, hw10a, hw14b, S.tr2s hv3 hd0 hu hw hp9 hp14 ho14p, fastC2_neg_188 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t0 with ho13x | ho13p
                                                                · linarith only [hw6a, S.tr1 hv0 hp13 hp0 ho13x, S.tr2 hv0 hp6 hp13 ho13p, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t4 with ho13x | ho13p
                                                                  · linarith only [hv11p, S.tr1 hv0 hp13 hp4 ho13x, S.tr2 hv0 hp0 hp13 ho13p, hw11b, fastC2_neg_175 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t11 with ho13x | ho13p
                                                                    · linarith only [hw11b, S.tr1 hv0 hp13 hp11 ho13x, S.tr2 hv0 hp4 hp13 ho13p, hv4p, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t12 with ho13x | ho13p
                                                                      · linarith only [S.tr2 hv0 hp11 hp13 ho13p, hv11p, hv4p, hw7b, hv7p, hw13b, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t8 with ho13x | ho13p
                                                                        · linarith only [hv4p, hw7b, hv7p, hw13b, S.tr2 hv0 hp12 hp13 ho13p, hv12p, hv11p, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hv10x, hw10a, hw7b, hv7p, hw13b, S.tr1 hv0 hp8 hp13 ho13p, hw9b, hv9p, fastC2_neg_176 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t5 with ho13x | ho13p
                                                              · linarith only [hw5b, S.tr1s hv1 hd0 hu hw hp13 hp5 ho13x, hw13a, hw2a, fastC2_neg_250 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t1 with ho13x | ho13p
                                                                · linarith only [h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, S.tr2s hv1 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC2_neg_228 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw7b, hv7p, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t2 with ho13x | ho13p
                                                              · linarith only [hw13a, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t7 with ho13x | ho13p
                                                                · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr2s hv2 hd0 hu hw hp7 hp13 ho13p, hv7p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t10 with ho13x | ho13p
                                                              · linarith only [hw8b, hw9b, hv9p, hv10x, S.tr1s hv3 hd0 hu hw hp13 hp10 ho13x, hw13a, hw2a, hw7b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t3 with ho13x | ho13p
                                                                · linarith only [hw10a, hw7b, hw8b, hw9b, hv9p, S.tr1s hv3 hd0 hu hw hp13 hp3 ho13x, S.tr2s hv3 hd0 hu hw hp10 hp13 ho13p, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t9 with ho13x | ho13p
                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp13 ho13p, hv10x, hw10a, hw7b, hw8b, hw9b, S.tr1s hv3 hd0 hu hw hp13 hp9 ho13x, fastC2_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv9p, hv10x, hw10a, hw7b, hv7p, hw13b, S.tr2s hv3 hd0 hu hw hp9 hp13 ho13p, fastC2_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hw7b, hv7p, hw12b, S.tr1 hv0 hp8 hp12 ho12p, hw9b, hv9p, hv10x, hw10a, fastC2_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp5 ho12x, hw12a, hw2a, hw5b, fastC2_neg_250 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t1 with ho12x | ho12p
                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp5 hp12 ho12p, hw5a, h10, fastC2_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [hv7p, hw12b, S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw7b, fastC2_neg_171 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t2 with ho12x | ho12p
                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, hw12a, fastC2_neg_172 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp7 ho12x, S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hw7b, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp12 ho12p, hv7p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t10 with ho12x | ho12p
                                                  · linarith only [hw8b, hw9b, hv9p, hv10x, S.tr2s hv3 hd0 hu hw hp12 hp10 ho12x, hw12a, hw2a, hw7b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t3 with ho12x | ho12p
                                                    · linarith only [hw2a, hw7b, hw8b, hw9b, hv9p, S.tr1s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t9 with ho12x | ho12p
                                                      · linarith only [hv10x, hw10a, hw7b, hw8b, hw9b, S.tr1s hv3 hd0 hu hw hp12 hp9 ho12x, S.tr2s hv3 hd0 hu hw hp3 hp12 ho12p, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hv10x, hw10a, hw7b, hv7p, hw12b, S.tr2s hv3 hd0 hu hw hp9 hp12 ho12p, hv9p, fastC2_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hw9b, hv9p, hv10x, hw10a, hw11b, S.tr1 hv0 hp8 hp11 ho11p, fastC2_neg_160 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hw11a, hw5b, S.tr1s hv1 hd0 hu hw hp11 hp5 ho11x, fastC2_neg_248 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp11 ho11p, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_249 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [hw11a, hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t7 with ho11x | ho11p
                                          · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, hw2a, hw7b, S.tr2s hv2 hd0 hu hw hp11 hp7 ho11x, fastC2_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hv9p, hv10x, hw10a, hw11b, S.tr1s hv2 hd0 hu hw hp7 hp11 ho11p, hw8b, hw9b, fastC2_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t10 with ho11x | ho11p
                                        · linarith only [hw9b, hv9p, hv10x, S.tr2s hv3 hd0 hu hw hp11 hp10 ho11x, hw11a, hw7b, hw8b, fastC2_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t3 with ho11x | ho11p
                                          · linarith only [hw7b, hw8b, hw9b, hv9p, S.tr2s hv3 hd0 hu hw hp11 hp3 ho11x, S.tr1s hv3 hd0 hu hw hp10 hp11 ho11p, hw10a, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t9 with ho11x | ho11p
                                            · linarith only [hv10x, hw10a, hw11b, S.tr1s hv3 hd0 hu hw hp3 hp11 ho11p, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hw11b, S.tr2s hv3 hd0 hu hw hp9 hp11 ho11p, hv9p, hv10x, hw10a, fastC2_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t9 with ho10x | ho10p
                                      · linarith only [hw3a, hw7b, hw8b, hw9b, S.tr1s hv3 hd0 hu hw hp10 hp9 ho10x, S.tr2s hv3 hd0 hu hw hp3 hp10 ho10p, fastC2_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw3a, hw10b, S.tr2s hv3 hd0 hu hw hp9 hp10 ho10p, hv9p, fastC2_neg_158 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t5 with ho8x | ho8p
                        · linarith only [hw7a, hw5b, S.tr1s hv1 hd0 hu hw hp8 hp5 ho8x, hw8a, fastC2_neg_229 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp5 hp8 ho8p, hw5a, h10, fastC2_neg_230 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, hw7b, hw8b, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t2 with ho8x | ho8p
                        · linarith only [hw8a, hv7p, S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t7 with ho8x | ho8p
                          · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [hw7a, hw3b, S.tr1s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, hw7b, hw8b, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, hw3b, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp3 hp7 ho7p, hw3a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t4 with ho6x | ho6p
                  · linarith only [S.tr2 hv0 hp0 hp6 ho6p, hw6b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw6b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1s hv1 hd0 hu hw hp6 hp5 ho6x, hw6a, hw5b, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t1 with ho6x | ho6p
                  · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, S.tr2s hv1 hd0 hu hw hp5 hp6 ho6p, fastC2_neg_226 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw6b, fastC2_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · linarith only [S.tr2s hv2 hd0 hu hw hp6 hp2 ho6x, hw6a, hw2b, fastC2_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp6 ho6p, hw2a, hw6b, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [S.tr2s hv3 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastC2_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [h01, hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastC2_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp5 hp2 ho5x, hw5a, fastC2_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw2a, hw5b, S.tr1s hv2 hd0 hu hw hp2 hp5 ho5p, fastC2_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp5 hp3 ho5x, hw5a, fastC2_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw3a, hw5b, S.tr1s hv3 hd0 hu hw hp3 hp5 ho5p, fastC2_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · linarith only [h10, S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x, hw4a, fastC2_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastC2_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp4 hp2 ho4x, hw4a, fastC2_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp2 hp4 ho4p, hw2a, fastC2_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp4 hp3 ho4x, hw4a, fastC2_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp3 hp4 ho4p, hw3a, fastC2_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (3 + 1 * c + 0 * u + 0 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastC2_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastC2_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((15 / 4) + (-1 / 2) * c + 3 * u + 0 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · have hv4p := S.tr2 hv0 hp0 hp4 ho4p
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + (3 + 0 * c + 1 * u + 0 * w) ≤ t5 := by linarith only [hw5a, hl0]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · have hv5x := S.tr1 hv0 hp5 hp0 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((7 / 2) + 0 * c + 0 * u + 0 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1 hv0 hp6 hp5 ho6x, hw6a, hv5x, fastC2_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t0 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp0 ho6x, S.tr2 hv0 hp5 hp6 ho6p, hw5a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t6 t4 with ho6x | ho6p
                    · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw6b, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, h10, fastC2_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw6b, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · have hv6x := S.tr2s hv3 hd0 hu hw hp6 hp2 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · have hv7x := S.tr1 hv0 hp7 hp5 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((3 / 2) + 2 * c + 2 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [S.tr2 hv0 hp8 hp7 ho8x, hw8a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t5 with ho8x | ho8p
                          · linarith only [S.tr1 hv0 hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [hv7x, hw8b, S.tr2 hv0 hp5 hp8 ho8p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t4 with ho8x | ho8p
                              · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hv5x, hv7x, hw8b, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hv5x, hv7x, hw8b, S.tr1 hv0 hp4 hp8 ho8p, hv4p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t1 with ho8x | ho8p
                        · have hv8x := S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + (3 + 0 * c + 3 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl0]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [S.tr2 hv0 hp9 hp7 ho9x, hw9a, hv5x, hv7x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t5 with ho9x | ho9p
                              · have hv9p := S.tr1 hv0 hp7 hp9 ho9p
                                have hv9x := S.tr1 hv0 hp9 hp5 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + ((15 / 4) + (-1 / 2) * c + (-1) * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hv5x, hv7x, S.tr2 hv0 hp10 hp7 ho10x, hw10a, fastC2_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · linarith only [hv5x, hv9x, S.tr1 hv0 hp10 hp9 ho10x, hw10a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t5 with ho10x | ho10p
                                      · linarith only [hv9p, hw7a, hw6a, hv5x, S.tr1 hv0 hp10 hp5 ho10x, S.tr2 hv0 hp9 hp10 ho10p, fastC2_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t0 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp0 ho10x, S.tr2 hv0 hp5 hp10 ho10p, hv7x, hw7a, hw6a, fastC2_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t4 with ho10x | ho10p
                                          · linarith only [S.tr2 hv0 hp0 hp10 ho10p, hw10b, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [S.tr1s hv1 hd0 hu hw hp10 hp8 ho10x, hw10a, hv5x, hv7x, hw8b, fastC2_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp8 hp10 ho10p, fastC2_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · have hv10x := S.tr1s hv2 hd0 hu hw hp10 hp3 ho10x
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + (3 + 1 * c + (-1) * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hv5x, hv7x, S.tr2 hv0 hp11 hp7 ho11x, hw11a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t9 with ho11x | ho11p
                                        · have hv11p := S.tr1 hv0 hp7 hp11 ho11p
                                          have hv11x := S.tr1 hv0 hp11 hp9 ho11x
                                          obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                          have hl12 : N0 + (2 + 2 * c + 0 * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl3]
                                          rcases hall i with hi | hi | hi | hi <;> subst hi
                                          · rcases le_total t12 t7 with ho12x | ho12p
                                            · linarith only [S.tr2 hv0 hp12 hp7 ho12x, hw12a, hv10x, hw10a, hv5x, hv7x, fastC2_neg_69 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t11 with ho12x | ho12p
                                              · linarith only [hv10x, hw10a, hv5x, hv9x, hv11x, S.tr1 hv0 hp12 hp11 ho12x, hw12a, fastC2_neg_70 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t9 with ho12x | ho12p
                                                · linarith only [hv5x, hv9x, S.tr1 hv0 hp12 hp9 ho12x, S.tr2 hv0 hp11 hp12 ho12p, hw11a, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [hw11a, hv5x, S.tr1 hv0 hp12 hp5 ho12x, S.tr2 hv0 hp9 hp12 ho12p, hv11x, fastC2_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t0 with ho12x | ho12p
                                                    · linarith only [hv11x, hw11a, S.tr1 hv0 hp12 hp0 ho12x, S.tr2 hv0 hp5 hp12 ho12p, hv9x, fastC2_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t4 with ho12x | ho12p
                                                      · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw4b, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · have hv12p := S.tr2 hv0 hp4 hp12 ho12p
                                                        obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl13 : N0 + ((3 / 2) + 2 * c + 0 * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl7]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                          · linarith only [hw13a, S.tr2 hv0 hp13 hp7 ho13x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t11 with ho13x | ho13p
                                                            · linarith only [S.tr1 hv0 hp7 hp13 ho13p, hw7a, hw6a, hv5x, hv9x, hv11x, S.tr2 hv0 hp13 hp11 ho13x, fastC2_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t9 with ho13x | ho13p
                                                              · linarith only [hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t5 with ho13x | ho13p
                                                                · linarith only [hw13b, S.tr2 hv0 hp9 hp13 ho13p, hv9p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t0 with ho13x | ho13p
                                                                  · linarith only [hw13b, S.tr2 hv0 hp5 hp13 ho13p, hv7x, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                                    · linarith only [hw13b, S.tr2 hv0 hp0 hp13 ho13p, hv5x, hv7x, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t12 with ho13x | ho13p
                                                                      · linarith only [hv5x, hv7x, hw13b, S.tr2 hv0 hp4 hp13 ho13p, hv4p, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw13b, S.tr1 hv0 hp12 hp13 ho13p, hv12p, hv4p, hv5x, hv7x, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t8 with ho13x | ho13p
                                                          · have hv13x := S.tr1s hv1 hd0 hu hw hp13 hp8 ho13x
                                                            obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 0 * c + 1 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl14 : N0 + (2 + 0 * c + 2 * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl5]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t14 t7 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw14a, hv7x, S.tr2 hv0 hp14 hp7 ho14x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hs14, h01, hv5x, hv7x, S.tr2 hv0 hp14 hp7 ho14x, fastC2_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t11 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [S.tr1 hv0 hp7 hp14 ho14p, hw7a, hw6a, hv5x, hv9x, hv11x, S.tr2 hv0 hp14 hp11 ho14x, fastC2_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv9x, hv11x, S.tr2 hv0 hp14 hp11 ho14x, hs14, h01, hv5x, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t9 with ho14x | ho14p
                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                    · linarith only [hw11a, hv5x, hv9x, S.tr2 hv0 hp14 hp9 ho14x, S.tr1 hv0 hp11 hp14 ho14p, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hs14, h01, hv5x, hv9x, S.tr2 hv0 hp14 hp9 ho14x, fastC2_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t5 with ho14x | ho14p
                                                                    · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                      · linarith only [hv11x, hw11a, hv5x, S.tr2 hv0 hp14 hp5 ho14x, S.tr1 hv0 hp9 hp14 ho14p, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [h01, hv5x, S.tr2 hv0 hp14 hp5 ho14x, hs14, fastC2_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t0 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [S.tr1 hv0 hp5 hp14 ho14p, hw14b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [S.tr1 hv0 hp5 hp14 ho14p, hw14b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t4 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv5x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, hs14, hv8x, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t12 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv5x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv5x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv12p, hv4p, hv5x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv12p, hv4p, hv5x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t13 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw14a, hv7x, hw8b, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, fastC2_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv8x, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, hs14, fastC2_neg_93 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t8 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hw8b, S.tr2s hv1 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, hw13a, fastC2_neg_94 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hs14, hv8x, S.tr2s hv1 hd0 hu hw hp14 hp8 ho14x, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t1 with ho14x | ho14p
                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp14 ho14p, hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp14 ho14p, hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                    · linarith only [hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, hv8x, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hv13x, hw13a, hw7a, hw6a, hv5x, hw14b, hs14, hv8x, fastC2_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t10 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw5a, hw10b, S.tr2s hv2 hd0 hu hw hp14 hp10 ho14x, hw14a, fastC2_neg_99 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hs14, h01, hw3b, hv10x, S.tr2s hv2 hd0 hu hw hp14 hp10 ho14x, fastC2_neg_100 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t3 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hw10a, hs14, S.tr1s hv2 hd0 hu hw hp10 hp14 ho14p, fastC2_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hw10a, hw3b, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, S.tr1s hv2 hd0 hu hw hp10 hp14 ho14p, fastC2_neg_102 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, hw3a, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, hw3a, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t6 with ho14x | ho14p
                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                · linarith only [hw5a, hw6b, S.tr2s hv3 hd0 hu hw hp14 hp6 ho14x, hw14a, fastC2_neg_96 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hs14, h01, hw2b, hv6x, S.tr2s hv3 hd0 hu hw hp14 hp6 ho14x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t2 with ho14x | ho14p
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv3 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv3 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv5x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t1 with ho13x | ho13p
                                                            · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv5x, hv7x, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_81 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t10 with ho13x | ho13p
                                                          · linarith only [S.tr2s hv2 hd0 hu hw hp13 hp10 ho13x, hw13a, hw7a, hw6a, hw3b, hv10x, fastC2_neg_83 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t3 with ho13x | ho13p
                                                            · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, S.tr1s hv2 hd0 hu hw hp10 hp13 ho13p, hw10a, fastC2_neg_84 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv5x, hv7x, hw13b, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC2_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t6 with ho13x | ho13p
                                                          · linarith only [hw7a, S.tr2s hv3 hd0 hu hw hp13 hp6 ho13x, hw13a, fastC2_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t2 with ho13x | ho13p
                                                            · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv3 hd0 hu hw hp6 hp13 ho13p, hw6a, fastC2_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv5x, hv7x, hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC2_neg_82 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t8 with ho12x | ho12p
                                            · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp8 ho12x, hw12a, hw3a, hv5x, hv7x, hw8b, fastC2_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t1 with ho12x | ho12p
                                              · linarith only [hw12a, hw3a, h10, S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, fastC2_neg_75 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw3b, hw12b, fastC2_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t10 with ho12x | ho12p
                                            · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp10 ho12x, hw12a, hv10x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t3 with ho12x | ho12p
                                              · linarith only [S.tr1s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp12 ho12p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t6 with ho12x | ho12p
                                            · linarith only [hw10a, hv5x, hv7x, hw7a, S.tr2s hv3 hd0 hu hw hp12 hp6 ho12x, hw12a, hv10x, fastC2_neg_76 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t2 with ho12x | ho12p
                                              · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv3 hd0 hu hw hp6 hp12 ho12p, hw6a, hw2b, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hw3b, hw12b, S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hv6x, hw6a, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t5 with ho11x | ho11p
                                          · linarith only [hv9p, hw7a, hw6a, hv5x, S.tr1 hv0 hp11 hp5 ho11x, S.tr2 hv0 hp9 hp11 ho11p, fastC2_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t0 with ho11x | ho11p
                                            · linarith only [hw6a, S.tr1 hv0 hp11 hp0 ho11x, S.tr2 hv0 hp5 hp11 ho11p, hv7x, hw7a, fastC2_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t4 with ho11x | ho11p
                                              · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hv4p, hw11b, S.tr2 hv0 hp4 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp8 ho11x, hw11a, hv5x, hv7x, hw8b, fastC2_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t1 with ho11x | ho11p
                                        · linarith only [S.tr2s hv1 hd0 hu hw hp8 hp11 ho11p, hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t10 with ho11x | ho11p
                                      · linarith only [hw3b, hv10x, S.tr2s hv2 hd0 hu hw hp11 hp10 ho11x, hw11a, fastC2_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [S.tr1s hv2 hd0 hu hw hp10 hp11 ho11p, hw10a, hw3b, S.tr2s hv2 hd0 hu hw hp11 hp3 ho11x, fastC2_neg_67 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw10a, hw11b, S.tr1s hv2 hd0 hu hw hp3 hp11 ho11p, hv10x, fastC2_neg_68 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t6 with ho11x | ho11p
                                      · linarith only [hw11a, hw2b, hv6x, S.tr2s hv3 hd0 hu hw hp11 hp6 ho11x, fastC2_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp11 ho11p, hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw11b, S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, fastC2_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · have hv10p := S.tr2s hv2 hd0 hu hw hp3 hp10 ho10p
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + (3 + 1 * c + (-1) * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hv5x, hv7x, S.tr2 hv0 hp11 hp7 ho11x, hw11a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t9 with ho11x | ho11p
                                        · have hv11p := S.tr1 hv0 hp7 hp11 ho11p
                                          have hv11x := S.tr1 hv0 hp11 hp9 ho11x
                                          obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t10 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl10, hc0, hc1, hu0, hu1, hw1, hN0])
                                          have hl12 : N0 + ((11 / 4) + (1 / 2) * c + (-1) * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl10]
                                          rcases hall i with hi | hi | hi | hi <;> subst hi
                                          · rcases le_total t12 t7 with ho12x | ho12p
                                            · linarith only [S.tr2 hv0 hp12 hp7 ho12x, hw12a, hv10p, hw3a, hv5x, hv7x, fastC2_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t11 with ho12x | ho12p
                                              · linarith only [hv10p, hw3a, hv5x, hv9x, hv11x, S.tr1 hv0 hp12 hp11 ho12x, hw12a, fastC2_neg_106 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t9 with ho12x | ho12p
                                                · linarith only [S.tr1 hv0 hp12 hp9 ho12x, hw12a, hv10p, hw3a, hv5x, hv9x, fastC2_neg_106 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [hw11a, hv5x, S.tr1 hv0 hp12 hp5 ho12x, S.tr2 hv0 hp9 hp12 ho12p, hv11x, fastC2_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t0 with ho12x | ho12p
                                                    · linarith only [hv11x, hw11a, S.tr1 hv0 hp12 hp0 ho12x, S.tr2 hv0 hp5 hp12 ho12p, hv9x, fastC2_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t4 with ho12x | ho12p
                                                      · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw4b, fastC2_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · have hv12p := S.tr2 hv0 hp4 hp12 ho12p
                                                        obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t12 + ((3 / 4) + (1 / 2) * c + (-2) * u + 0 * w)) (by linarith only [hl12, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl13 : N0 + ((5 / 2) + 1 * c + (-3) * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl12]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                          · linarith only [hv7x, S.tr2 hv0 hp13 hp7 ho13x, hw13a, hv12p, hv4p, hv5x, fastC2_neg_114 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t11 with ho13x | ho13p
                                                            · linarith only [hw13a, hv12p, hv4p, hv5x, hv9x, hv11x, S.tr2 hv0 hp13 hp11 ho13x, fastC2_neg_115 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t9 with ho13x | ho13p
                                                              · linarith only [hv9x, S.tr1 hv0 hp13 hp9 ho13x, hw13a, hv12p, hv4p, hv5x, fastC2_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t5 with ho13x | ho13p
                                                                · linarith only [hv12p, hv4p, hv5x, S.tr1 hv0 hp13 hp5 ho13x, hw13a, fastC2_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t0 with ho13x | ho13p
                                                                  · linarith only [hv4p, S.tr1 hv0 hp13 hp0 ho13x, hw13a, hv12p, fastC2_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                                    · linarith only [S.tr1 hv0 hp13 hp4 ho13x, hw13a, hv12p, fastC2_neg_117 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t12 with ho13x | ho13p
                                                                      · linarith only [hw13a, S.tr2 hv0 hp13 hp12 ho13x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · have hv13p := S.tr1 hv0 hp12 hp13 ho13p
                                                                        obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                        have hl14 : N0 + ((3 / 2) + 2 * c + 1 * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl7]
                                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                        · rcases le_total t14 t7 with ho14x | ho14p
                                                                          · linarith only [S.tr2 hv0 hp14 hp7 ho14x, hw14a, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t11 with ho14x | ho14p
                                                                            · linarith only [S.tr2 hv0 hp14 hp11 ho14x, S.tr1 hv0 hp7 hp14 ho14p, hw7a, hw6a, hv5x, hv9x, hv11x, fastC2_neg_126 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t9 with ho14x | ho14p
                                                                              · linarith only [S.tr1 hv0 hp11 hp14 ho14p, hw11a, hv5x, hv9x, S.tr2 hv0 hp14 hp9 ho14x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t5 with ho14x | ho14p
                                                                                · linarith only [hv9p, hw14b, S.tr1 hv0 hp9 hp14 ho14p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t0 with ho14x | ho14p
                                                                                  · linarith only [hv7x, hw14b, S.tr2 hv0 hp5 hp14 ho14p, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t14 t4 with ho14x | ho14p
                                                                                    · linarith only [hv7x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, hv5x, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t14 t12 with ho14x | ho14p
                                                                                      · linarith only [hv4p, hv5x, hv7x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t14 t13 with ho14x | ho14p
                                                                                        · linarith only [hv7x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, hv12p, hv4p, hv5x, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [S.tr1 hv0 hp13 hp14 ho14p, hv13p, hv12p, hv4p, hv5x, hv7x, hw14b, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t8 with ho14x | ho14p
                                                                          · have hv14x := S.tr1s hv1 hd0 hu hw hp14 hp8 ho14x
                                                                            obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + ((3 / 4) + (-1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                            have hl15 : N0 + ((9 / 4) + (1 / 2) * c + (-3) * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl7]
                                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                            · rcases le_total t15 t7 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [hw15a, S.tr2 hv0 hp15 hp7 ho15x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2 hv0 hp15 hp7 ho15x, hs15, h01, hv5x, hv7x, fastC2_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t11 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [hw15b, S.tr1 hv0 hp7 hp15 ho15p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hv5x, hv9x, hv11x, S.tr2 hv0 hp15 hp11 ho15x, hs15, h01, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t9 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1 hv0 hp11 hp15 ho15p, hv11p, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t5 with ho15x | ho15p
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [S.tr1 hv0 hp9 hp15 ho15p, hv9p, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t0 with ho15x | ho15p
                                                                                      · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                        · linarith only [S.tr1 hv0 hp5 hp15 ho15p, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [S.tr1 hv0 hp5 hp15 ho15p, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t15 t4 with ho15x | ho15p
                                                                                        · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                          · linarith only [hv5x, hv7x, hw15b, S.tr2 hv0 hp0 hp15 ho15p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv5x, hv7x, hw15b, S.tr2 hv0 hp0 hp15 ho15p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t15 t12 with ho15x | ho15p
                                                                                          · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                            · linarith only [S.tr1 hv0 hp4 hp15 ho15p, hv4p, hv5x, hv7x, hw15b, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [S.tr1 hv0 hp4 hp15 ho15p, hv4p, hv5x, hv7x, hw15b, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t15 t13 with ho15x | ho15p
                                                                                            · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                              · linarith only [hv5x, hv7x, hw15b, S.tr1 hv0 hp12 hp15 ho15p, hv12p, hv4p, fastC2_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                              · linarith only [hw15b, S.tr1 hv0 hp13 hp15 ho15p, hv13p, hv12p, hv4p, hv5x, hv7x, fastC2_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t14 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [hw8b, hv14x, S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, hw15a, fastC2_neg_136 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hs15, hv8x, hv14x, S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t8 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv1 hd0 hu hw hp14 hp15 ho15p, hw14a, hw15b, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp15 hp8 ho15x, hs15, hv8x, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t1 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [hv14x, hw14a, hw15b, S.tr1s hv1 hd0 hu hw hp8 hp15 ho15p, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hs15, h01, hv5x, hv7x, hw15b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t3 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [hw6a, hw10b, hv10p, S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, hw15a, hw7a, fastC2_neg_140 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, hs15, h01, hw10b, hv10p, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t10 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv2 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv2 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp10 hp15 ho15p, hw10a, hs15, fastC2_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv2 hd0 hu hw hp10 hp15 ho15p, hw10a, hw11b, hv11p, hw15b, fastC2_neg_142 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t6 with ho15x | ho15p
                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                · linarith only [S.tr2s hv3 hd0 hu hw hp15 hp6 ho15x, hw15a, hw7a, fastC2_neg_138 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2s hv3 hd0 hu hw hp15 hp6 ho15x, hs15, h01, hw2b, hv6x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t2 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, hw2a, hv5x, hv7x, hw15b, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, hw2a, hv5x, hv7x, hw15b, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t1 with ho14x | ho14p
                                                                            · have hv14p := S.tr2s hv1 hd0 hu hw hp8 hp14 ho14p
                                                                              have hv14x := S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x
                                                                              obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 0 * c + 1 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                              have hl15 : N0 + (2 + 0 * c + 2 * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl5]
                                                                              rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                              · rcases le_total t15 t7 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr2 hv0 hp15 hp7 ho15x, hw15a, hv7x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2 hv0 hp15 hp7 ho15x, hw15a, hv7x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t11 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr2 hv0 hp15 hp11 ho15x, S.tr1 hv0 hp7 hp15 ho15p, hw7a, hw6a, hv5x, hv9x, hv11x, fastC2_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv5x, hv9x, hv11x, S.tr2 hv0 hp15 hp11 ho15x, hs15, h01, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t9 with ho15x | ho15p
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [S.tr1 hv0 hp11 hp15 ho15p, hw11a, hv5x, hv9x, S.tr2 hv0 hp15 hp9 ho15x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [S.tr2 hv0 hp15 hp9 ho15x, hs15, h01, hv5x, hv9x, fastC2_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t5 with ho15x | ho15p
                                                                                      · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                        · linarith only [S.tr1 hv0 hp9 hp15 ho15p, hv11x, hw11a, hv5x, S.tr2 hv0 hp15 hp5 ho15x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hs15, h01, hv5x, S.tr2 hv0 hp15 hp5 ho15x, fastC2_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t15 t0 with ho15x | ho15p
                                                                                        · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                          · linarith only [hw15b, S.tr1 hv0 hp5 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw15b, S.tr1 hv0 hp5 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t15 t4 with ho15x | ho15p
                                                                                          · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                            · linarith only [S.tr2 hv0 hp0 hp15 ho15p, hv5x, hw15b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv14x, hv14p, hw8a, hw7a, hw6a, hv5x, hw15b, hs15, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t15 t12 with ho15x | ho15p
                                                                                            · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                              · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp4 hp15 ho15p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp4 hp15 ho15p, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t15 t13 with ho15x | ho15p
                                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                                · linarith only [S.tr1 hv0 hp12 hp15 ho15p, hv12p, hv4p, hv5x, hw15b, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [S.tr1 hv0 hp12 hp15 ho15p, hv12p, hv4p, hv5x, hw15b, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                                · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp13 hp15 ho15p, hv13p, hv12p, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [hv4p, hv5x, hw15b, S.tr1 hv0 hp13 hp15 ho15p, hv13p, hv12p, fastC2_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t8 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp15 hp8 ho15x, hw15a, hv7x, hw14b, hv14p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hs15, hv14x, hv14p, S.tr2s hv1 hd0 hu hw hp15 hp8 ho15x, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t14 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [hw8a, hw14b, S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, S.tr1s hv1 hd0 hu hw hp8 hp15 ho15p, fastC2_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp15 hp14 ho15x, hs15, hv14x, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t1 with ho15x | ho15p
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [hw15b, S.tr1s hv1 hd0 hu hw hp14 hp15 ho15p, hv14p, hw8a, hw7a, hw6a, hv5x, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw15b, S.tr1s hv1 hd0 hu hw hp14 hp15 ho15p, hv14p, hw8a, hw7a, hw6a, hv5x, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                      · linarith only [hv14x, hv14p, hw8a, hw7a, hw6a, hv5x, hw15b, S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv14x, hv14p, hw8a, hw7a, hw6a, hv5x, hw15b, hs15, fastC2_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t3 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [hv10p, S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, hw15a, hv9x, hv11x, hw11a, hw10b, fastC2_neg_144 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, hs15, h01, hw10b, hv10p, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t10 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv2 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp15 ho15p, hw3a, hw10b, S.tr2s hv2 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1s hv2 hd0 hu hw hp10 hp15 ho15p, hw10a, hs15, fastC2_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw10a, hv5x, hw15b, S.tr1s hv2 hd0 hu hw hp10 hp15 ho15p, fastC2_neg_145 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t6 with ho15x | ho15p
                                                                                · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                  · linarith only [hw15a, hv7x, hw7a, S.tr2s hv3 hd0 hu hw hp15 hp6 ho15x, fastC2_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp15 hp6 ho15x, hs15, h01, hw2b, hv6x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t2 with ho15x | ho15p
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp15 ho15p, hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp15.trans (by ring)) with hs15 | hs15
                                                                                    · linarith only [hw2a, hv5x, hw15b, S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw2a, hv5x, hw15b, S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, fastC2_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [h01, hv5x, hv7x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, fastC2_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t3 with ho14x | ho14p
                                                                          · linarith only [hw10b, hv10p, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, hw14a, hw7a, hw6a, fastC2_neg_131 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t10 with ho14x | ho14p
                                                                            · linarith only [hw3a, hw10b, S.tr2s hv2 hd0 hu hw hp14 hp10 ho14x, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, fastC2_neg_132 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw10a, hv5x, hv7x, hw14b, S.tr1s hv2 hd0 hu hw hp10 hp14 ho14p, fastC2_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t6 with ho14x | ho14p
                                                                          · linarith only [hw14a, hw7a, S.tr2s hv3 hd0 hu hw hp14 hp6 ho14x, fastC2_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t2 with ho14x | ho14p
                                                                            · linarith only [hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv3 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_129 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw2a, hv5x, hv7x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, fastC2_neg_130 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t8 with ho13x | ho13p
                                                          · linarith only [hw13a, hv12p, hv4p, hv5x, hv7x, hw8b, S.tr1s hv1 hd0 hu hw hp13 hp8 ho13x, fastC2_neg_118 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t1 with ho13x | ho13p
                                                            · linarith only [hv4p, h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, hw13a, hv12p, fastC2_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw10b, hw12b, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t3 with ho13x | ho13p
                                                          · linarith only [hv10p, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, hw13a, hv12p, hv4p, hw10b, fastC2_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t10 with ho13x | ho13p
                                                            · linarith only [hw10b, S.tr2s hv2 hd0 hu hw hp13 hp10 ho13x, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC2_neg_125 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp10 hp13 ho13p, hw12b, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t6 with ho13x | ho13p
                                                          · linarith only [hv12p, hv4p, hw6b, S.tr2s hv3 hd0 hu hw hp13 hp6 ho13x, hw13a, fastC2_neg_121 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t2 with ho13x | ho13p
                                                            · linarith only [S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv3 hd0 hu hw hp6 hp13 ho13p, hw6a, hw2b, fastC2_neg_122 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw10b, hw12b, hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC2_neg_123 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t8 with ho12x | ho12p
                                            · linarith only [hv10p, hw3a, hv5x, hv7x, hw8b, S.tr1s hv1 hd0 hu hw hp12 hp8 ho12x, hw12a, fastC2_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t1 with ho12x | ho12p
                                              · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, hw12a, hw10a, h10, fastC2_neg_110 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw10b, hw12b, fastC2_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t3 with ho12x | ho12p
                                            · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, hv10p, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t10 with ho12x | ho12p
                                              · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp10 ho12x, hw12a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr1s hv2 hd0 hu hw hp10 hp12 ho12p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t6 with ho12x | ho12p
                                            · linarith only [hv10p, hw3a, hv5x, hv7x, hw7a, S.tr2s hv3 hd0 hu hw hp12 hp6 ho12x, hw12a, fastC2_neg_112 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t2 with ho12x | ho12p
                                              · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv3 hd0 hu hw hp6 hp12 ho12p, hw6a, hw2b, fastC2_neg_113 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hw10b, hw12b, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t5 with ho11x | ho11p
                                          · linarith only [hv9p, hw7a, hw6a, hv5x, S.tr1 hv0 hp11 hp5 ho11x, S.tr2 hv0 hp9 hp11 ho11p, fastC2_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t0 with ho11x | ho11p
                                            · linarith only [hw6a, S.tr1 hv0 hp11 hp0 ho11x, S.tr2 hv0 hp5 hp11 ho11p, hv7x, hw7a, fastC2_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t4 with ho11x | ho11p
                                              · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hv4p, hw11b, S.tr2 hv0 hp4 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp8 ho11x, hw11a, hv5x, hv7x, hw8b, fastC2_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t1 with ho11x | ho11p
                                        · linarith only [S.tr2s hv1 hd0 hu hw hp8 hp11 ho11p, hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t3 with ho11x | ho11p
                                      · linarith only [hw10b, hv10p, S.tr2s hv2 hd0 hu hw hp11 hp3 ho11x, hw11a, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t10 with ho11x | ho11p
                                        · linarith only [hw10b, S.tr2s hv2 hd0 hu hw hp11 hp10 ho11x, hw11a, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv10p, hw3a, hw11b, S.tr1s hv2 hd0 hu hw hp10 hp11 ho11p, fastC2_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t6 with ho11x | ho11p
                                      · linarith only [hw11a, hw2b, hv6x, S.tr2s hv3 hd0 hu hw hp11 hp6 ho11x, fastC2_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp11 ho11p, hw6a, hw2b, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw11b, S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, fastC2_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t6 with ho10x | ho10p
                                  · linarith only [S.tr2s hv3 hd0 hu hw hp10 hp6 ho10x, hw10a, hv5x, hv7x, hw7a, fastC2_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp6 hp10 ho10p, hw6a, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t0 with ho9x | ho9p
                                · linarith only [hv7x, hw7a, hw6a, S.tr1 hv0 hp9 hp0 ho9x, S.tr2 hv0 hp5 hp9 ho9p, fastC2_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · linarith only [hv5x, hv7x, hw8b, S.tr1s hv1 hd0 hu hw hp9 hp8 ho9x, hw9a, fastC2_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [S.tr2s hv1 hd0 hu hw hp8 hp9 ho9p, hw8a, hw7a, hw6a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC2_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC2_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · linarith only [hw9a, hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, fastC2_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, hw3a, hw9b, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hv5x, hv7x, hw7a, S.tr2s hv3 hd0 hu hw hp9 hp6 ho9x, fastC2_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp6 hp9 ho9p, hw6a, fastC2_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, hw9b, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hv5x, hv7x, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC2_neg_34 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [hw7a, hw6a, hw3b, S.tr2s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hv5x, hv7x, hw8b, S.tr1s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, fastC2_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [hw8a, hw7a, S.tr2s hv3 hd0 hu hw hp8 hp6 ho8x, fastC2_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, S.tr1s hv3 hd0 hu hw hp6 hp8 ho8p, hw6a, hw2b, fastC2_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hv5x, hv7x, hw8b, S.tr1s hv3 hd0 hu hw hp2 hp8 ho8p, hw2a, fastC2_neg_37 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp5 hp7 ho7p, hw5a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2 hv0 hp4 hp7 ho7p, hv4p, hw2b, hv6x, hw7b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw6a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, fastC2_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hv6x, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, hw2b, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw6a, hw3b, S.tr1s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv2 hd0 hu hw hp3 hp7 ho7p, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [hw7a, S.tr1s hv3 hd0 hu hw hp7 hp6 ho7x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp6 hp7 ho7p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp2 hp7 ho7p, hv6x, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                · have hv6p := S.tr1s hv3 hd0 hu hw hp2 hp6 ho6p
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [hw2a, hv5x, S.tr1 hv0 hp7 hp5 ho7x, hw7a, hv6p, fastC2_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw5a, S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp5 hp7 ho7p, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                        · have hv7p := S.tr2 hv0 hp4 hp7 ho7p
                          obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl8 : N0 + ((3 / 2) + 2 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t8 t5 with ho8x | ho8p
                            · linarith only [hv4p, hv5x, S.tr1 hv0 hp8 hp5 ho8x, hw8a, hv7p, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t0 with ho8x | ho8p
                              · linarith only [hw8a, hv7p, hv4p, S.tr1 hv0 hp8 hp0 ho8x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t8 t4 with ho8x | ho8p
                                · linarith only [hw8a, hv7p, S.tr1 hv0 hp8 hp4 ho8x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t8 t7 with ho8x | ho8p
                                  · linarith only [S.tr2 hv0 hp8 hp7 ho8x, hw8a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1 hv0 hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, hw8a, fastC2_neg_149 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw6b, hw7b, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t3 with ho8x | ho8p
                            · linarith only [hv7p, hv4p, hw3b, S.tr2s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                            · have hv8p := S.tr1s hv2 hd0 hu hw hp3 hp8 ho8p
                              obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                              have hl9 : N0 + (3 + 1 * c + 1 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl0]
                              rcases hall i with hi | hi | hi | hi <;> subst hi
                              · rcases le_total t9 t5 with ho9x | ho9p
                                · linarith only [S.tr1 hv0 hp9 hp5 ho9x, hw9a, hv5x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t0 with ho9x | ho9p
                                  · linarith only [hw9a, S.tr1 hv0 hp9 hp0 ho9x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t4 with ho9x | ho9p
                                    · linarith only [S.tr2 hv0 hp0 hp9 ho9p, hw6b, hw7b, hv7p, S.tr1 hv0 hp9 hp4 ho9x, fastC2_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t9 t7 with ho9x | ho9p
                                      · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw9b, S.tr1 hv0 hp7 hp9 ho9p, hv7p, hv4p, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t1 with ho9x | ho9p
                                · linarith only [hw9a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC2_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC2_neg_154 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t3 with ho9x | ho9p
                                · have hv9x := S.tr1s hv2 hd0 hu hw hp9 hp3 ho9x
                                  obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                  have hl10 : N0 + ((15 / 4) + (-1 / 2) * c + 1 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                  · rcases le_total t10 t5 with ho10x | ho10p
                                    · linarith only [hv5x, S.tr1 hv0 hp10 hp5 ho10x, hw10a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [S.tr1 hv0 hp10 hp0 ho10x, hw10a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp4 ho10x, S.tr2 hv0 hp0 hp10 ho10p, hw6b, hw7b, hv7p, fastC2_neg_159 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t7 with ho10x | ho10p
                                          · have hv10p := S.tr2 hv0 hp4 hp10 ho10p
                                            have hv10x := S.tr2 hv0 hp10 hp7 ho10x
                                            obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 2 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                            have hl11 : N0 + (2 + 3 * c + 3 * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl2]
                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                            · rcases le_total t11 t5 with ho11x | ho11p
                                              · linarith only [hw2a, hv5x, S.tr1 hv0 hp11 hp5 ho11x, hw11a, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t0 with ho11x | ho11p
                                                · linarith only [hw11a, hw2a, S.tr1 hv0 hp11 hp0 ho11x, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t11 t4 with ho11x | ho11p
                                                  · linarith only [S.tr2 hv0 hp0 hp11 ho11p, hw10b, hv10p, S.tr1 hv0 hp11 hp4 ho11x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t10 with ho11x | ho11p
                                                    · linarith only [S.tr2 hv0 hp4 hp11 ho11p, hv4p, hw10b, S.tr1 hv0 hp11 hp10 ho11x, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t7 with ho11x | ho11p
                                                      · have hv11p := S.tr2 hv0 hp10 hp11 ho11p
                                                        have hv11x := S.tr2 hv0 hp11 hp7 ho11x
                                                        obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl12 : N0 + (2 + 2 * c + 3 * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl2]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t12 t5 with ho12x | ho12p
                                                          · have hv12x := S.tr1 hv0 hp12 hp5 ho12x
                                                            obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-2) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl13 : N0 + (3 + 1 * c + (-2) * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl0]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t13 t12 with ho13x | ho13p
                                                              · linarith only [S.tr2 hv0 hp13 hp12 ho13x, hw13a, hv5x, hv12x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t5 with ho13x | ho13p
                                                                · have hv13p := S.tr1 hv0 hp12 hp13 ho13p
                                                                  have hv13x := S.tr1 hv0 hp13 hp5 ho13x
                                                                  obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                  have hl14 : N0 + ((3 / 2) + 2 * c + 2 * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl7]
                                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                  · rcases le_total t14 t12 with ho14x | ho14p
                                                                    · linarith only [hw8b, hv8p, hv9x, hw9a, hv5x, hv12x, S.tr2 hv0 hp14 hp12 ho14x, hw14a, fastC2_neg_189 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t13 with ho14x | ho14p
                                                                      · linarith only [hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, S.tr2 hv0 hp14 hp13 ho14x, hw14a, fastC2_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t5 with ho14x | ho14p
                                                                        · linarith only [S.tr2 hv0 hp14 hp5 ho14x, hw14a, hw8b, hv8p, hv9x, hw9a, hv5x, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t0 with ho14x | ho14p
                                                                          · linarith only [hw9a, S.tr1 hv0 hp14 hp0 ho14x, hw14a, hw8b, hv8p, hv9x, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t4 with ho14x | ho14p
                                                                            · linarith only [hv7p, S.tr2 hv0 hp14 hp4 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t10 with ho14x | ho14p
                                                                              · linarith only [hv10x, S.tr2 hv0 hp14 hp10 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t11 with ho14x | ho14p
                                                                                · linarith only [hw14a, hv11x, S.tr2 hv0 hp14 hp11 ho14x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t7 with ho14x | ho14p
                                                                                  · linarith only [S.tr2 hv0 hp14 hp7 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr1 hv0 hp7 hp14 ho14p, hw14b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t1 with ho14x | ho14p
                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x, hw14a, hw8b, hv8p, hv9x, hw9a, h10, fastC2_neg_192 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · have hv14p := S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p
                                                                      obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 0 * c + 6 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                      have hl15 : N0 + ((3 / 2) + 1 * c + 6 * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl7]
                                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                      · rcases le_total t15 t12 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw8b, hv8p, hv9x, hw9a, hv5x, hv12x, S.tr2 hv0 hp15 hp12 ho15x, fastC2_neg_199 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t13 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, S.tr2 hv0 hp15 hp13 ho15x, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t5 with ho15x | ho15p
                                                                            · linarith only [hv5x, S.tr1 hv0 hp15 hp5 ho15x, hw15a, hw8b, hv8p, hv9x, hw9a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t0 with ho15x | ho15p
                                                                              · linarith only [S.tr1 hv0 hp15 hp0 ho15x, hw15a, hw8b, hv8p, hv9x, hw9a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t4 with ho15x | ho15p
                                                                                · linarith only [S.tr2 hv0 hp15 hp4 ho15x, hw15a, hv7p, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t10 with ho15x | ho15p
                                                                                  · linarith only [S.tr2 hv0 hp15 hp10 ho15x, hw15a, hv10x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t11 with ho15x | ho15p
                                                                                    · linarith only [S.tr2 hv0 hp15 hp11 ho15x, hw15a, hv11x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t7 with ho15x | ho15p
                                                                                      · linarith only [hw7b, S.tr2 hv0 hp15 hp7 ho15x, S.tr1 hv0 hp11 hp15 ho15p, hv11p, hv10p, hv4p, hw6b, fastC2_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw15b, S.tr1 hv0 hp7 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t1 with ho15x | ho15p
                                                                        · linarith only [hw14b, hv14p, S.tr1s hv1 hd0 hu hw hp15 hp1 ho15x, hw15a, fastC2_neg_201 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t14 with ho15x | ho15p
                                                                          · linarith only [hw7b, hw14b, S.tr1s hv1 hd0 hu hw hp15 hp14 ho15x, S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, h01, hw6b, fastC2_neg_202 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · have hv15p := S.tr2s hv1 hd0 hu hw hp14 hp15 ho15p
                                                                            obtain ⟨i, t16, ⟨hw16a, hw16b⟩, hp16⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                            have hl16 : N0 + ((3 / 2) + 2 * c + 3 * u + 0 * w) ≤ t16 := by linarith only [hw16a, hl7]
                                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                            · rcases le_total t16 t12 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2 hv0 hp16 hp12 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hv5x, hv12x, fastC2_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv12x, S.tr2 hv0 hp16 hp12 ho16x, hs16, h01, hv5x, fastC2_neg_210 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t13 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hv5x, hv13x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t5 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw9a, hv5x, S.tr2 hv0 hp16 hp5 ho16x, hw16a, hw8b, hv8p, hv9x, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw9a, hv5x, S.tr2 hv0 hp16 hp5 ho16x, hw16a, hw8b, hv8p, hv9x, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t0 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hv8p, hv9x, hw9a, hs16, hw16a, hw8b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw8b, hv8p, hv9x, hw9a, S.tr2 hv0 hp16 hp0 ho16x, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t4 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw8b, hv8p, hv9x, hw9a, hs16, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv7p, S.tr2 hv0 hp16 hp4 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t10 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hs16, S.tr1 hv0 hp4 hp16 ho16p, hv4p, fastC2_neg_212 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv10x, S.tr2 hv0 hp16 hp10 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t16 t11 with ho16x | ho16p
                                                                                          · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                            · linarith only [S.tr1 hv0 hp10 hp16 ho16p, hv10p, hv4p, hs16, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv11x, S.tr2 hv0 hp16 hp11 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t16 t7 with ho16x | ho16p
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [S.tr2 hv0 hp16 hp7 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr2 hv0 hp16 hp7 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [hv8p, hv9x, hw9a, hs16, S.tr1 hv0 hp7 hp16 ho16p, hw8b, fastC2_neg_213 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr1 hv0 hp7 hp16 ho16p, hw16b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t1 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hw8b, hv8p, hv9x, hw9a, hs16, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv14p, S.tr2s hv1 hd0 hu hw hp16 hp1 ho16x, hw16a, hw15b, hv15p, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t14 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp14 ho16x, hw16a, hw15b, hv15p, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp14 ho16x, hw16a, hw15b, hv15p, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t15 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp15 ho16x, S.tr1s hv1 hd0 hu hw hp14 hp16 ho16p, hw14a, hw15b, fastC2_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp15 ho16x, S.tr1s hv1 hd0 hu hw hp14 hp16 ho16p, hw14a, hw15b, fastC2_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hs16, S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, hv14p, h01, fastC2_neg_215 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, hw14a, hw16b, fastC2_neg_216 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t9 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hv9x, S.tr2s hv2 hd0 hu hw hp16 hp9 ho16x, hw16a, hw8b, hv8p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv9x, S.tr2s hv2 hd0 hu hw hp16 hp9 ho16x, hw16a, hw8b, hv8p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t3 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp9 hp16 ho16p, hw9a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp3 ho16x, hw16a, hw8b, hv8p, fastC2_neg_224 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t8 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw3a, hw6b, hw7b, hw8b, S.tr2s hv2 hd0 hu hw hp16 hp8 ho16x, S.tr1s hv2 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw3a, hw6b, hw7b, hw8b, S.tr2s hv2 hd0 hu hw hp16 hp8 ho16x, S.tr1s hv2 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp8 hp16 ho16p, hv8p, hv9x, hw9a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw7b, hw16b, S.tr1s hv2 hd0 hu hw hp8 hp16 ho16p, hv8p, hv9x, hw9a, hw6b, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t2 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp2 ho16x, hw16a, hw8b, hv8p, hv9x, hw9a, hw6b, hv6p, fastC2_neg_217 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv6p, S.tr2s hv3 hd0 hu hw hp16 hp2 ho16x, hs16, h01, hw6b, fastC2_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t6 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp6 ho16x, S.tr1s hv3 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp6 ho16x, S.tr1s hv3 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp6 hp16 ho16p, hw6a, fastC2_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hw16b, S.tr1s hv3 hd0 hu hw hp6 hp16 ho16p, hw7b, fastC2_neg_221 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t9 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw8b, hv8p, hv9x, S.tr2s hv2 hd0 hu hw hp15 hp9 ho15x, fastC2_neg_82 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t3 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, fastC2_neg_206 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t8 with ho15x | ho15p
                                                                            · linarith only [hw8b, S.tr2s hv2 hd0 hu hw hp15 hp8 ho15x, S.tr1s hv2 hd0 hu hw hp3 hp15 ho15p, hv9x, hw9a, hw6b, hw7b, fastC2_neg_207 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw15b, S.tr1s hv2 hd0 hu hw hp8 hp15 ho15p, hv8p, hv9x, hw9a, hw6b, hw7b, fastC2_neg_208 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t2 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw8b, hv8p, hv9x, hw9a, hw6b, hv6p, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_203 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t6 with ho15x | ho15p
                                                                          · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, hw2a, hw6b, S.tr2s hv3 hd0 hu hw hp15 hp6 ho15x, fastC2_neg_204 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp15 ho15p, hw7b, hw15b, fastC2_neg_205 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t9 with ho14x | ho14p
                                                                    · linarith only [hw14a, hw8b, hv8p, hv9x, S.tr2s hv2 hd0 hu hw hp14 hp9 ho14x, fastC2_neg_196 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t3 with ho14x | ho14p
                                                                      · linarith only [hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, hw14a, fastC2_neg_197 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t8 with ho14x | ho14p
                                                                        · linarith only [hw7b, hw8b, S.tr2s hv2 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, hw3a, hw6b, fastC2_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp14 ho14p, hv8p, hv9x, hw9a, hw6b, hw7b, hw14b, fastC2_neg_198 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t2 with ho14x | ho14p
                                                                    · linarith only [hw7a, hv6p, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, hw14a, fastC2_neg_193 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t6 with ho14x | ho14p
                                                                      · linarith only [hw2a, hw6b, S.tr2s hv3 hd0 hu hw hp14 hp6 ho14x, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, fastC2_neg_194 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw7b, hw14b, S.tr1s hv3 hd0 hu hw hp6 hp14 ho14p, fastC2_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t0 with ho13x | ho13p
                                                                  · linarith only [hv12x, hw12a, hw2a, S.tr1 hv0 hp13 hp0 ho13x, S.tr2 hv0 hp5 hp13 ho13p, fastC2_neg_179 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                                    · linarith only [hv10p, S.tr1 hv0 hp13 hp4 ho13x, S.tr2 hv0 hp0 hp13 ho13p, hw10b, fastC2_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t10 with ho13x | ho13p
                                                                      · linarith only [hw13b, S.tr2 hv0 hp4 hp13 ho13p, hv4p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t11 with ho13x | ho13p
                                                                        · linarith only [hw13b, S.tr1 hv0 hp10 hp13 ho13p, hv10p, hv4p, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                                          · linarith only [hv10p, hv4p, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hw13b, S.tr1 hv0 hp7 hp13 ho13p, hw8b, hv8p, hv9x, hw9a, fastC2_neg_180 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t1 with ho13x | ho13p
                                                              · linarith only [S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, hw13a, h10, fastC2_neg_181 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_182 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t9 with ho13x | ho13p
                                                              · linarith only [hw6b, hw7b, hw8b, hv8p, hv9x, S.tr2s hv2 hd0 hu hw hp13 hp9 ho13x, hw13a, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t3 with ho13x | ho13p
                                                                · linarith only [S.tr1s hv2 hd0 hu hw hp9 hp13 ho13p, hw9a, hw6b, hw7b, hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, fastC2_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t8 with ho13x | ho13p
                                                                  · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hv9x, hw9a, fastC2_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv9x, hw9a, hw13b, S.tr2s hv2 hd0 hu hw hp8 hp13 ho13p, hv8p, fastC2_neg_188 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t2 with ho13x | ho13p
                                                              · linarith only [hv6p, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, hw13a, hw6b, fastC2_neg_183 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t6 with ho13x | ho13p
                                                                · linarith only [hw6b, S.tr2s hv3 hd0 hu hw hp13 hp6 ho13x, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC2_neg_184 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp6 hp13 ho13p, hw6a, fastC2_neg_185 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t0 with ho12x | ho12p
                                                            · linarith only [S.tr2 hv0 hp5 hp12 ho12p, hw5a, S.tr1 hv0 hp12 hp0 ho12x, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t4 with ho12x | ho12p
                                                              · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw10b, hv10p, fastC2_neg_175 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t12 t10 with ho12x | ho12p
                                                                · linarith only [S.tr1 hv0 hp12 hp10 ho12x, S.tr2 hv0 hp4 hp12 ho12p, hv4p, hw10b, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t12 t11 with ho12x | ho12p
                                                                  · linarith only [S.tr2 hv0 hp10 hp12 ho12p, hv10p, hv4p, hw6b, hv6p, hw12b, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                                    · linarith only [hv4p, hw6b, hv6p, hw12b, S.tr2 hv0 hp11 hp12 ho12p, hv11p, hv10p, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw9a, hw6b, hv6p, hw12b, S.tr1 hv0 hp7 hp12 ho12p, hw8b, hv8p, hv9x, fastC2_neg_176 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t1 with ho12x | ho12p
                                                          · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, hw12a, hw2a, h10, fastC2_neg_170 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv6p, hw12b, S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw6b, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t9 with ho12x | ho12p
                                                          · linarith only [hw7b, hw8b, hv8p, hv9x, S.tr1s hv2 hd0 hu hw hp12 hp9 ho12x, hw12a, hw2a, hw6b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t3 with ho12x | ho12p
                                                            · linarith only [hw9a, hw6b, hw7b, hw8b, hv8p, S.tr1s hv2 hd0 hu hw hp12 hp3 ho12x, S.tr2s hv2 hd0 hu hw hp9 hp12 ho12p, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t8 with ho12x | ho12p
                                                              · linarith only [S.tr1s hv2 hd0 hu hw hp12 hp8 ho12x, S.tr2s hv2 hd0 hu hw hp3 hp12 ho12p, hw3a, hw6b, hw7b, hw8b, fastC2_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv9x, hw9a, hw6b, hv6p, hw12b, S.tr2s hv2 hd0 hu hw hp8 hp12 ho12p, hv8p, fastC2_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t2 with ho12x | ho12p
                                                          · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, hw12a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t6 with ho12x | ho12p
                                                            · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [S.tr2s hv3 hd0 hu hw hp6 hp12 ho12p, hv6p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw6b, hv6p, hw11b, S.tr1 hv0 hp7 hp11 ho11p, hw8b, hv8p, hv9x, hw9a, fastC2_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t1 with ho11x | ho11p
                                              · linarith only [hw11a, hw2a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_170 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, h01, hw6b, hv6p, fastC2_neg_171 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t9 with ho11x | ho11p
                                              · linarith only [hv8p, hv9x, S.tr2s hv2 hd0 hu hw hp11 hp9 ho11x, hw11a, hw2a, hw6b, hw7b, hw8b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t3 with ho11x | ho11p
                                                · linarith only [hw7b, hw8b, hv8p, S.tr1s hv2 hd0 hu hw hp11 hp3 ho11x, hw11a, hw2a, hw6b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t11 t8 with ho11x | ho11p
                                                  · linarith only [hw6b, hw7b, hw8b, S.tr1s hv2 hd0 hu hw hp11 hp8 ho11x, S.tr2s hv2 hd0 hu hw hp3 hp11 ho11p, hv9x, hw9a, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [hw9a, hw6b, hv6p, hw11b, S.tr2s hv2 hd0 hu hw hp8 hp11 ho11p, hv8p, hv9x, fastC2_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t2 with ho11x | ho11p
                                              · linarith only [hw11a, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_172 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t6 with ho11x | ho11p
                                                · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, hw2a, hw6b, S.tr2s hv3 hd0 hu hw hp11 hp6 ho11x, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · linarith only [hv6p, hw11b, S.tr1s hv3 hd0 hu hw hp6 hp11 ho11p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw10b, S.tr1 hv0 hp7 hp10 ho10p, hw8b, hv8p, hv9x, hw9a, fastC2_neg_160 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, hw10a, fastC2_neg_161 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC2_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · linarith only [hw8b, hv8p, hv9x, S.tr2s hv2 hd0 hu hw hp10 hp9 ho10x, hw10a, hw6b, hw7b, fastC2_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t3 with ho10x | ho10p
                                      · linarith only [hw7b, hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, S.tr1s hv2 hd0 hu hw hp9 hp10 ho10p, hw9a, hw6b, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t8 with ho10x | ho10p
                                        · linarith only [hw10b, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hv9x, hw9a, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp10 ho10p, hv8p, hv9x, hw9a, hw10b, fastC2_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw6b, hv6p, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, hw10a, fastC2_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t6 with ho10x | ho10p
                                      · linarith only [hw2a, hw6b, S.tr2s hv3 hd0 hu hw hp10 hp6 ho10x, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, fastC2_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hv9x, hw9a, hw10b, S.tr1s hv3 hd0 hu hw hp6 hp10 ho10p, hw7b, hw8b, hv8p, fastC2_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t8 with ho9x | ho9p
                                  · linarith only [hw7b, hw8b, S.tr1s hv2 hd0 hu hw hp9 hp8 ho9x, S.tr2s hv2 hd0 hu hw hp3 hp9 ho9p, hw3a, hw6b, fastC2_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hw9b, S.tr2s hv2 hd0 hu hw hp8 hp9 ho9p, hv8p, hw3a, fastC2_neg_158 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t2 with ho9x | ho9p
                                · linarith only [hv6p, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, hw9a, hw6b, fastC2_neg_155 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t6 with ho9x | ho9p
                                  · linarith only [hw6b, S.tr2s hv3 hd0 hu hw hp9 hp6 ho9x, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hw9b, S.tr1s hv3 hd0 hu hw hp6 hp9 ho9p, hv6p, hw2a, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t2 with ho8x | ho8p
                            · linarith only [hw8a, hw7a, hv6p, S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, fastC2_neg_150 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t6 with ho8x | ho8p
                              · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp6 ho8x, S.tr1s hv3 hd0 hu hw hp2 hp8 ho8p, hw2a, hw6b, fastC2_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw7b, hw8b, S.tr1s hv3 hd0 hu hw hp6 hp8 ho8p, fastC2_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, hv6p, fastC2_neg_146 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [h01, hw6b, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw3b, S.tr1s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, hv6p, hw2a, fastC2_neg_147 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hw6b, hw7b, S.tr2s hv2 hd0 hu hw hp3 hp7 ho7p, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t2 with ho7x | ho7p
                    · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp2 ho7x, hw7a, hv6p, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t6 with ho7x | ho7p
                      · linarith only [hw7a, S.tr1s hv3 hd0 hu hw hp7 hp6 ho7x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp6 hp7 ho7p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t4 with ho5x | ho5p
              · linarith only [hw5b, S.tr2 hv0 hp0 hp5 ho5p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4p, hw5b, S.tr1 hv0 hp4 hp5 ho5p, fastC2_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · have hv5x := S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + (3 + 0 * c + 3 * u + 0 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · have hv6x := S.tr1 hv0 hp6 hp0 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((7 / 2) + 0 * c + 0 * u + 0 * w) ≤ t7 := by linarith only [hw7a, hl0]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [S.tr1 hv0 hp7 hp6 ho7x, hw7a, hv6x, fastC2_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw6a, S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp6 hp7 ho7p, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw4b, S.tr1 hv0 hp7 hp4 ho7x, S.tr2 hv0 hp0 hp7 ho7p, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw7b, S.tr2 hv0 hp4 hp7 ho7p, hv4p, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [S.tr1s hv1 hd0 hu hw hp7 hp5 ho7x, hw7a, hw5b, fastC2_neg_227 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t1 with ho7x | ho7p
                      · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp7 ho7p, hw5a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, fastC2_neg_228 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, hw3b, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp3 hp7 ho7p, hw3a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t2 with ho7x | ho7p
                    · have hv7x := S.tr2s hv3 hd0 hu hw hp7 hp2 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · have hv8x := S.tr1 hv0 hp8 hp6 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + ((3 / 4) + (-1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + ((9 / 4) + (1 / 2) * c + (-3) * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl8]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [hw9a, S.tr2 hv0 hp9 hp8 ho9x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hs9, h01, hv6x, hv8x, S.tr2 hv0 hp9 hp8 ho9x, fastC2_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t6 with ho9x | ho9p
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t0 with ho9x | ho9p
                                · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                  · linarith only [S.tr1 hv0 hp6 hp9 ho9p, hv8x, hw9b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1 hv0 hp6 hp9 ho9p, hv8x, hw9b, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                    · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hv6x, hv8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hv6x, hv8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                    · linarith only [hv4p, hv6x, hv8x, hw9b, S.tr1 hv0 hp4 hp9 ho9p, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv4p, hv6x, hv8x, hw9b, S.tr1 hv0 hp4 hp9 ho9p, fastC2_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t5 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · have hv9x := S.tr2s hv1 hd0 hu hw hp9 hp5 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 0 * c + 6 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + ((3 / 2) + 1 * c + 6 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl8]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [S.tr2 hv0 hp10 hp8 ho10x, hw10a, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t6 with ho10x | ho10p
                                    · linarith only [S.tr1 hv0 hp8 hp10 ho10p, hw10b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hw10b, S.tr1 hv0 hp6 hp10 ho10p, hv8x, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [hv8x, hw10b, S.tr2 hv0 hp0 hp10 ho10p, hv6x, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [S.tr2 hv0 hp4 hp10 ho10p, hv4p, hv6x, hv8x, hw10b, fastC2_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t9 with ho10x | ho10p
                                  · linarith only [hw9b, S.tr1s hv1 hd0 hu hw hp10 hp9 ho10x, hw10a, fastC2_neg_234 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t5 with ho10x | ho10p
                                    · linarith only [hw9a, hw8a, hw7a, hw5b, S.tr1s hv1 hd0 hu hw hp10 hp5 ho10x, S.tr2s hv1 hd0 hu hw hp9 hp10 ho10p, fastC2_neg_235 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp10 ho10p, hw5a, hv6x, hv8x, hw10b, fastC2_neg_236 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, hv6x, hv8x, hw10b, fastC2_neg_237 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · have hv10x := S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + ((15 / 4) + (-1 / 2) * c + (-1) * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [hw11a, hv6x, hv8x, S.tr2 hv0 hp11 hp8 ho11x, fastC2_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hv6x, S.tr1 hv0 hp11 hp6 ho11x, hw11a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t0 with ho11x | ho11p
                                          · linarith only [S.tr2 hv0 hp6 hp11 ho11p, hw6a, S.tr1 hv0 hp11 hp0 ho11x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t4 with ho11x | ho11p
                                            · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hv4p, hw11b, S.tr2 hv0 hp4 hp11 ho11p, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t9 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp9 ho11x, hw11a, hv6x, hv8x, hw9b, fastC2_neg_130 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hw11a, hw5b, S.tr1s hv1 hd0 hu hw hp11 hp5 ho11x, fastC2_neg_242 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp11 ho11p, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t10 with ho11x | ho11p
                                      · linarith only [hw3b, hv10x, S.tr1s hv2 hd0 hu hw hp11 hp10 ho11x, hw11a, fastC2_neg_244 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [hw10a, hw8a, hw7a, hw3b, S.tr1s hv2 hd0 hu hw hp11 hp3 ho11x, S.tr2s hv2 hd0 hu hw hp10 hp11 ho11p, fastC2_neg_123 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw7a, hw11b, S.tr2s hv2 hd0 hu hw hp3 hp11 ho11p, hv10x, hw10a, hw8a, fastC2_neg_245 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hw8a, S.tr2s hv3 hd0 hu hw hp11 hp7 ho11x, hw11a, hv6x, hv8x, fastC2_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, S.tr1s hv3 hd0 hu hw hp7 hp11 ho11p, hw7a, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw11b, S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, fastC2_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hw3a, hv6x, hv8x, hw10b, fastC2_neg_241 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hw8a, S.tr2s hv3 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC2_neg_238 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw7a, hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp7 hp10 ho10p, fastC2_neg_239 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, hv6x, hv8x, hw10b, fastC2_neg_240 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp9 hp5 ho9x, hs9, hv5x, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw5a, hv6x, hv8x, hw9b, S.tr1s hv1 hd0 hu hw hp5 hp9 ho9p, fastC2_neg_231 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [h01, hv6x, hv8x, hw9b, hs9, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [h01, hv6x, hv8x, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [h01, hv6x, hv8x, hw9b, hs9, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [hw8a, hw7a, hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hw9a, fastC2_neg_232 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hs9, h01, fastC2_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [hw3a, hv6x, hv8x, hw9b, S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, fastC2_neg_233 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw3a, hv6x, hv8x, hw9b, S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, fastC2_neg_233 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                              · linarith only [S.tr2s hv3 hd0 hu hw hp9 hp7 ho9x, hw9a, hw8a, fastC2_neg_138 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hs9, h01, hw2b, hv7x, S.tr2s hv3 hd0 hu hw hp9 hp7 ho9x, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC2_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases quiet_side S hq (hp9.trans (by ring)) with hs9 | hs9
                                · linarith only [hw2a, hv6x, hv8x, hw9b, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw2a, hv6x, hv8x, hw9b, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, fastC2_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr2 hv0 hp6 hp8 ho8p, hw6a, S.tr1 hv0 hp8 hp0 ho8x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw4b, S.tr1 hv0 hp8 hp4 ho8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw2b, hv7x, hw8b, S.tr2 hv0 hp4 hp8 ho8p, hv4p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t5 with ho8x | ho8p
                        · linarith only [hw7a, hw5b, S.tr1s hv1 hd0 hu hw hp8 hp5 ho8x, hw8a, fastC2_neg_229 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp5 hp8 ho8p, hw5a, h10, fastC2_neg_230 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw2b, hv7x, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC2_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [hw7a, hw3b, S.tr1s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw2b, hv7x, hw8b, S.tr2s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, fastC2_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hv7x, hw8b, S.tr2s hv3 hd0 hu hw hp2 hp8 ho8p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                    · have hv7p := S.tr1s hv3 hd0 hu hw hp2 hp7 ho7p
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((5 / 2) + 1 * c + 0 * u + 0 * w) ≤ t8 := by linarith only [hw8a, hl7]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [hw2a, hv6x, S.tr1 hv0 hp8 hp6 ho8x, hw8a, hv7p, fastC2_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr2 hv0 hp6 hp8 ho8p, hw6a, S.tr1 hv0 hp8 hp0 ho8x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw4b, S.tr1 hv0 hp8 hp4 ho8x, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                            · have hv8p := S.tr2 hv0 hp4 hp8 ho8p
                              obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                              have hl9 : N0 + ((3 / 2) + 2 * c + 0 * u + 0 * w) ≤ t9 := by linarith only [hw9a, hl8]
                              rcases hall i with hi | hi | hi | hi <;> subst hi
                              · rcases le_total t9 t6 with ho9x | ho9p
                                · linarith only [hw9a, hv8p, hv4p, hv6x, S.tr2 hv0 hp9 hp6 ho9x, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t0 with ho9x | ho9p
                                  · linarith only [hv4p, S.tr1 hv0 hp9 hp0 ho9x, hw9a, hv8p, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t4 with ho9x | ho9p
                                    · linarith only [hw9a, hv8p, S.tr1 hv0 hp9 hp4 ho9x, fastC2_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t9 t8 with ho9x | ho9p
                                      · linarith only [hw9a, S.tr2 hv0 hp9 hp8 ho9x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t5 with ho9x | ho9p
                                · linarith only [hw9a, hv8p, hv4p, hw5b, S.tr1s hv1 hd0 hu hw hp9 hp5 ho9x, fastC2_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t1 with ho9x | ho9p
                                  · linarith only [hw9a, hv8p, hv4p, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC2_neg_149 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [h01, hw7b, hw8b, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastC2_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t3 with ho9x | ho9p
                                · linarith only [hv8p, hv4p, hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hw9a, fastC2_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                                · have hv9p := S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p
                                  obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                  have hl10 : N0 + (3 + 1 * c + 1 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                  · rcases le_total t10 t6 with ho10x | ho10p
                                    · linarith only [S.tr1 hv0 hp10 hp6 ho10x, hw10a, hv6x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [S.tr1 hv0 hp10 hp0 ho10x, hw10a, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp4 ho10x, S.tr2 hv0 hp0 hp10 ho10p, hw7b, hw8b, hv8p, fastC2_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t8 with ho10x | ho10p
                                          · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hv4p, hw10b, S.tr1 hv0 hp8 hp10 ho10p, hv8p, fastC2_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t5 with ho10x | ho10p
                                    · linarith only [hw5b, S.tr1s hv1 hd0 hu hw hp10 hp5 ho10x, hw10a, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp5 hp10 ho10p, fastC2_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC2_neg_154 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t3 with ho10x | ho10p
                                    · have hv10x := S.tr1s hv2 hd0 hu hw hp10 hp3 ho10x
                                      obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                      have hl11 : N0 + ((15 / 4) + (-1 / 2) * c + 1 * u + 0 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hv6x, S.tr1 hv0 hp11 hp6 ho11x, hw11a, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t0 with ho11x | ho11p
                                          · linarith only [hw11a, S.tr1 hv0 hp11 hp0 ho11x, fastC2_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t4 with ho11x | ho11p
                                            · linarith only [S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, hw7b, hw8b, hv8p, fastC2_neg_159 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t8 with ho11x | ho11p
                                              · have hv11p := S.tr2 hv0 hp4 hp11 ho11p
                                                have hv11x := S.tr2 hv0 hp11 hp8 ho11x
                                                obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 2 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                                have hl12 : N0 + (2 + 3 * c + 3 * u + 0 * w) ≤ t12 := by linarith only [hw12a, hl2]
                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                · rcases le_total t12 t6 with ho12x | ho12p
                                                  · linarith only [S.tr1 hv0 hp12 hp6 ho12x, hw12a, hw2a, hv6x, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t0 with ho12x | ho12p
                                                    · linarith only [hw12a, hw2a, S.tr1 hv0 hp12 hp0 ho12x, fastC2_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t4 with ho12x | ho12p
                                                      · linarith only [S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw11b, hv11p, fastC2_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t11 with ho12x | ho12p
                                                        · linarith only [S.tr2 hv0 hp4 hp12 ho12p, hv4p, hw11b, S.tr1 hv0 hp12 hp11 ho12x, fastC2_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t8 with ho12x | ho12p
                                                          · have hv12p := S.tr2 hv0 hp11 hp12 ho12p
                                                            have hv12x := S.tr2 hv0 hp12 hp8 ho12x
                                                            obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t2 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl2, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl13 : N0 + (2 + 2 * c + 3 * u + 0 * w) ≤ t13 := by linarith only [hw13a, hl2]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t13 t6 with ho13x | ho13p
                                                              · have hv13x := S.tr1 hv0 hp13 hp6 ho13x
                                                                obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-2) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                have hl14 : N0 + (3 + 1 * c + (-2) * u + 0 * w) ≤ t14 := by linarith only [hw14a, hl0]
                                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                · rcases le_total t14 t13 with ho14x | ho14p
                                                                  · linarith only [hv6x, hv13x, S.tr2 hv0 hp14 hp13 ho14x, hw14a, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t6 with ho14x | ho14p
                                                                    · have hv14p := S.tr1 hv0 hp13 hp14 ho14p
                                                                      have hv14x := S.tr1 hv0 hp14 hp6 ho14x
                                                                      obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                      have hl15 : N0 + ((3 / 2) + 2 * c + 1 * u + 0 * w) ≤ t15 := by linarith only [hw15a, hl8]
                                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                      · rcases le_total t15 t13 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw9b, hv9p, hv10x, hw10a, hv6x, hv13x, S.tr2 hv0 hp15 hp13 ho15x, fastC2_neg_253 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t14 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw9b, hv9p, hv10x, hw10a, hv6x, hv14x, S.tr2 hv0 hp15 hp14 ho15x, fastC2_neg_254 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t6 with ho15x | ho15p
                                                                            · linarith only [hv6x, S.tr2 hv0 hp15 hp6 ho15x, hw15a, hw9b, hv9p, hv10x, hw10a, fastC2_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t0 with ho15x | ho15p
                                                                              · linarith only [hw10a, S.tr1 hv0 hp15 hp0 ho15x, hw15a, hw9b, hv9p, hv10x, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t4 with ho15x | ho15p
                                                                                · linarith only [S.tr2 hv0 hp15 hp4 ho15x, hw15a, hv8p, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t15 t11 with ho15x | ho15p
                                                                                  · linarith only [S.tr2 hv0 hp15 hp11 ho15x, hw15a, hv11x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t15 t12 with ho15x | ho15p
                                                                                    · linarith only [S.tr2 hv0 hp15 hp12 ho15x, hw15a, hv12x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t15 t8 with ho15x | ho15p
                                                                                      · linarith only [hw15a, S.tr2 hv0 hp15 hp8 ho15x, fastC2_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw15b, S.tr1 hv0 hp8 hp15 ho15p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t5 with ho15x | ho15p
                                                                        · linarith only [hw5b, S.tr1s hv1 hd0 hu hw hp15 hp5 ho15x, hw15a, hw9b, hv9p, hv10x, hw10a, fastC2_neg_255 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t1 with ho15x | ho15p
                                                                          · linarith only [S.tr1s hv1 hd0 hu hw hp15 hp1 ho15x, hw15a, hw9b, hv9p, hv10x, hw10a, h10, fastC2_neg_256 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · have hv15p := S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p
                                                                            obtain ⟨i, t16, ⟨hw16a, hw16b⟩, hp16⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                            have hl16 : N0 + ((3 / 2) + 2 * c + 3 * u + 0 * w) ≤ t16 := by linarith only [hw16a, hl8]
                                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                            · rcases le_total t16 t13 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv13x, fastC2_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv13x, fastC2_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t14 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2 hv0 hp16 hp14 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv14x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2 hv0 hp16 hp14 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hv6x, hv14x, fastC2_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t6 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw10a, hv6x, S.tr2 hv0 hp16 hp6 ho16x, hw16a, hw9b, hv9p, hv10x, fastC2_neg_262 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw10a, hv6x, S.tr2 hv0 hp16 hp6 ho16x, hw16a, hw9b, hv9p, hv10x, fastC2_neg_262 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t0 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hv9p, hv10x, hw10a, hs16, hw16a, hw9b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hw9b, hv9p, hv10x, hw10a, S.tr2 hv0 hp16 hp0 ho16x, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t4 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw9b, hv9p, hv10x, hw10a, hs16, hw16a, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv8p, S.tr2 hv0 hp16 hp4 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t11 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hs16, S.tr1 hv0 hp4 hp16 ho16p, hv4p, fastC2_neg_212 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv11x, S.tr2 hv0 hp16 hp11 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t16 t12 with ho16x | ho16p
                                                                                          · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                            · linarith only [S.tr1 hv0 hp11 hp16 ho16p, hv11p, hv4p, hs16, fastC2_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv12x, S.tr2 hv0 hp16 hp12 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t16 t8 with ho16x | ho16p
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [S.tr2 hv0 hp16 hp8 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr2 hv0 hp16 hp8 ho16x, hw16a, fastC2_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [hv9p, hv10x, hw10a, hs16, S.tr1 hv0 hp8 hp16 ho16p, hw9b, fastC2_neg_213 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [S.tr1 hv0 hp8 hp16 ho16p, hw16b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t5 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hv5x, S.tr2s hv1 hd0 hu hw hp16 hp5 ho16x, hw16a, hw15b, hv15p, fastC2_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv5x, S.tr2s hv1 hd0 hu hw hp16 hp5 ho16x, hs16, fastC2_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t1 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hv9p, hv10x, hw10a, hs16, hw16a, hw9b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp1 ho16x, hw16a, hw15b, hv15p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t15 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hv9p, hv10x, hw10a, hs16, hw16a, hw9b, fastC2_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw15b, S.tr2s hv1 hd0 hu hw hp16 hp15 ho16x, hw16a, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, h01, hs16, fastC2_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [h01, hw7b, hw8b, hw16b, S.tr1s hv1 hd0 hu hw hp15 hp16 ho16p, hv15p, fastC2_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t10 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [hv10x, S.tr2s hv2 hd0 hu hw hp16 hp10 ho16x, hw16a, hw9b, hv9p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv10x, S.tr2s hv2 hd0 hu hw hp16 hp10 ho16x, hw16a, hw9b, hv9p, fastC2_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t3 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp10 hp16 ho16p, hw10a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp3 ho16x, hw16a, hw9b, hv9p, fastC2_neg_224 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t16 t9 with ho16x | ho16p
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hw3a, hw7b, hw8b, hw9b, S.tr2s hv2 hd0 hu hw hp16 hp9 ho16x, S.tr1s hv2 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw3a, hw7b, hw8b, hw9b, S.tr2s hv2 hd0 hu hw hp16 hp9 ho16x, S.tr1s hv2 hd0 hu hw hp3 hp16 ho16p, fastC2_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                    · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp9 hp16 ho16p, hv9p, hv10x, hw10a, fastC2_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hw8b, hw16b, S.tr1s hv2 hd0 hu hw hp9 hp16 ho16p, hv9p, hv10x, hw10a, hw7b, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t16 t2 with ho16x | ho16p
                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp2 ho16x, hw16a, hw9b, hv9p, hv10x, hw10a, hw7b, hv7p, fastC2_neg_217 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv7p, S.tr2s hv3 hd0 hu hw hp16 hp2 ho16x, hs16, h01, hw7b, fastC2_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t16 t7 with ho16x | ho16p
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp7 ho16x, S.tr1s hv3 hd0 hu hw hp2 hp16 ho16p, hw2a, hw7b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp7 ho16x, S.tr1s hv3 hd0 hu hw hp2 hp16 ho16p, hw2a, hw7b, fastC2_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                  · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp7 hp16 ho16p, hw7a, fastC2_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hw16b, S.tr1s hv3 hd0 hu hw hp7 hp16 ho16p, hw8b, fastC2_neg_221 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t10 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw9b, hv9p, hv10x, S.tr2s hv2 hd0 hu hw hp15 hp10 ho15x, fastC2_neg_260 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t3 with ho15x | ho15p
                                                                          · linarith only [hw15a, hw9b, hv9p, S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, fastC2_neg_261 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t9 with ho15x | ho15p
                                                                            · linarith only [hw9b, S.tr2s hv2 hd0 hu hw hp15 hp9 ho15x, S.tr1s hv2 hd0 hu hw hp3 hp15 ho15p, hv10x, hw10a, hw7b, hw8b, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw15b, S.tr1s hv2 hd0 hu hw hp9 hp15 ho15p, hv9p, hv10x, hw10a, hw7b, hw8b, fastC2_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t2 with ho15x | ho15p
                                                                        · linarith only [hw15a, hw9b, hv9p, hv10x, hw10a, hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC2_neg_257 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t7 with ho15x | ho15p
                                                                          · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, hw2a, hw7b, S.tr2s hv3 hd0 hu hw hp15 hp7 ho15x, fastC2_neg_258 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp15 ho15p, hw8b, hw15b, fastC2_neg_259 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t0 with ho14x | ho14p
                                                                      · linarith only [hv13x, hw13a, hw2a, S.tr1 hv0 hp14 hp0 ho14x, S.tr2 hv0 hp6 hp14 ho14p, fastC2_neg_251 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t4 with ho14x | ho14p
                                                                        · linarith only [hw11b, hv11p, S.tr1 hv0 hp14 hp4 ho14x, S.tr2 hv0 hp0 hp14 ho14p, fastC2_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t11 with ho14x | ho14p
                                                                          · linarith only [hv4p, hw14b, S.tr2 hv0 hp4 hp14 ho14p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t12 with ho14x | ho14p
                                                                            · linarith only [hw14b, S.tr1 hv0 hp11 hp14 ho14p, hv11p, hv4p, fastC2_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t8 with ho14x | ho14p
                                                                              · linarith only [hv11p, hv4p, hw14b, S.tr1 hv0 hp12 hp14 ho14p, hv12p, fastC2_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hw10a, hw14b, S.tr1 hv0 hp8 hp14 ho14p, hw9b, hv9p, hv10x, fastC2_neg_180 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t5 with ho14x | ho14p
                                                                  · linarith only [hw14a, hw5b, S.tr1s hv1 hd0 hu hw hp14 hp5 ho14x, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t1 with ho14x | ho14p
                                                                    · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x, S.tr2s hv1 hd0 hu hw hp5 hp14 ho14p, fastC2_neg_252 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [h01, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, fastC2_neg_182 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t10 with ho14x | ho14p
                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp14 hp10 ho14x, hw14a, hw7b, hw8b, hw9b, hv9p, hv10x, fastC2_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t3 with ho14x | ho14p
                                                                    · linarith only [S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, S.tr1s hv2 hd0 hu hw hp10 hp14 ho14p, hw10a, hw7b, hw8b, hw9b, hv9p, fastC2_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t9 with ho14x | ho14p
                                                                      · linarith only [hw3a, hw14b, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hv9p, hv10x, hw10a, hw14b, S.tr2s hv2 hd0 hu hw hp9 hp14 ho14p, fastC2_neg_188 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t2 with ho14x | ho14p
                                                                  · linarith only [hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, hw14a, fastC2_neg_183 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t7 with ho14x | ho14p
                                                                    · linarith only [hw2a, hw7b, S.tr2s hv3 hd0 hu hw hp14 hp7 ho14x, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, fastC2_neg_184 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw7a, hw14b, S.tr1s hv3 hd0 hu hw hp7 hp14 ho14p, fastC2_neg_185 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t0 with ho13x | ho13p
                                                                · linarith only [hw6a, S.tr1 hv0 hp13 hp0 ho13x, S.tr2 hv0 hp6 hp13 ho13p, fastC2_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t4 with ho13x | ho13p
                                                                  · linarith only [hv11p, S.tr1 hv0 hp13 hp4 ho13x, S.tr2 hv0 hp0 hp13 ho13p, hw11b, fastC2_neg_175 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t11 with ho13x | ho13p
                                                                    · linarith only [hw11b, S.tr1 hv0 hp13 hp11 ho13x, S.tr2 hv0 hp4 hp13 ho13p, hv4p, fastC2_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t12 with ho13x | ho13p
                                                                      · linarith only [S.tr2 hv0 hp11 hp13 ho13p, hv11p, hv4p, hw7b, hv7p, hw13b, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t8 with ho13x | ho13p
                                                                        · linarith only [hv4p, hw7b, hv7p, hw13b, S.tr2 hv0 hp12 hp13 ho13p, hv12p, hv11p, fastC2_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hv10x, hw10a, hw7b, hv7p, hw13b, S.tr1 hv0 hp8 hp13 ho13p, hw9b, hv9p, fastC2_neg_176 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t5 with ho13x | ho13p
                                                              · linarith only [hw5b, S.tr1s hv1 hd0 hu hw hp13 hp5 ho13x, hw13a, hw2a, fastC2_neg_250 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t1 with ho13x | ho13p
                                                                · linarith only [h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, S.tr2s hv1 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC2_neg_228 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw7b, hv7p, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t10 with ho13x | ho13p
                                                              · linarith only [hw8b, hw9b, hv9p, hv10x, S.tr1s hv2 hd0 hu hw hp13 hp10 ho13x, hw13a, hw2a, hw7b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t3 with ho13x | ho13p
                                                                · linarith only [hw10a, hw7b, hw8b, hw9b, hv9p, S.tr1s hv2 hd0 hu hw hp13 hp3 ho13x, S.tr2s hv2 hd0 hu hw hp10 hp13 ho13p, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t9 with ho13x | ho13p
                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp13 ho13p, hv10x, hw10a, hw7b, hw8b, hw9b, S.tr1s hv2 hd0 hu hw hp13 hp9 ho13x, fastC2_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv9p, hv10x, hw10a, hw7b, hv7p, hw13b, S.tr2s hv2 hd0 hu hw hp9 hp13 ho13p, fastC2_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t2 with ho13x | ho13p
                                                              · linarith only [hw13a, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t7 with ho13x | ho13p
                                                                · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr2s hv3 hd0 hu hw hp7 hp13 ho13p, hv7p, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hw7b, hv7p, hw12b, S.tr1 hv0 hp8 hp12 ho12p, hw9b, hv9p, hv10x, hw10a, fastC2_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp5 ho12x, hw12a, hw2a, hw5b, fastC2_neg_250 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t1 with ho12x | ho12p
                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp5 hp12 ho12p, hw5a, h10, fastC2_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [hv7p, hw12b, S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw7b, fastC2_neg_171 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t10 with ho12x | ho12p
                                                  · linarith only [hw8b, hw9b, hv9p, hv10x, S.tr2s hv2 hd0 hu hw hp12 hp10 ho12x, hw12a, hw2a, hw7b, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t3 with ho12x | ho12p
                                                    · linarith only [hw2a, hw7b, hw8b, hw9b, hv9p, S.tr1s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, fastC2_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t9 with ho12x | ho12p
                                                      · linarith only [hv10x, hw10a, hw7b, hw8b, hw9b, S.tr1s hv2 hd0 hu hw hp12 hp9 ho12x, S.tr2s hv2 hd0 hu hw hp3 hp12 ho12p, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hv10x, hw10a, hw7b, hv7p, hw12b, S.tr2s hv2 hd0 hu hw hp9 hp12 ho12p, hv9p, fastC2_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t2 with ho12x | ho12p
                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, hw12a, fastC2_neg_172 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp7 ho12x, S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hw7b, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp12 ho12p, hv7p, hw12b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hw9b, hv9p, hv10x, hw10a, hw11b, S.tr1 hv0 hp8 hp11 ho11p, fastC2_neg_160 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hw11a, hw5b, S.tr1s hv1 hd0 hu hw hp11 hp5 ho11x, fastC2_neg_248 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [S.tr2s hv1 hd0 hu hw hp5 hp11 ho11p, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC2_neg_249 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC2_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t10 with ho11x | ho11p
                                        · linarith only [hw9b, hv9p, hv10x, S.tr2s hv2 hd0 hu hw hp11 hp10 ho11x, hw11a, hw7b, hw8b, fastC2_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t3 with ho11x | ho11p
                                          · linarith only [hw7b, hw8b, hw9b, hv9p, S.tr2s hv2 hd0 hu hw hp11 hp3 ho11x, S.tr1s hv2 hd0 hu hw hp10 hp11 ho11p, hw10a, fastC2_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t9 with ho11x | ho11p
                                            · linarith only [hv10x, hw10a, hw11b, S.tr1s hv2 hd0 hu hw hp3 hp11 ho11p, fastC2_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hw11b, S.tr2s hv2 hd0 hu hw hp9 hp11 ho11p, hv9p, hv10x, hw10a, fastC2_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [hw11a, hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC2_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t7 with ho11x | ho11p
                                          · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, hw2a, hw7b, S.tr2s hv3 hd0 hu hw hp11 hp7 ho11x, fastC2_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hv9p, hv10x, hw10a, hw11b, S.tr1s hv3 hd0 hu hw hp7 hp11 ho11p, hw8b, hw9b, fastC2_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t9 with ho10x | ho10p
                                      · linarith only [hw3a, hw7b, hw8b, hw9b, S.tr1s hv2 hd0 hu hw hp10 hp9 ho10x, S.tr2s hv2 hd0 hu hw hp3 hp10 ho10p, fastC2_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw3a, hw10b, S.tr2s hv2 hd0 hu hw hp9 hp10 ho10p, hv9p, fastC2_neg_158 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, hw10a, fastC2_neg_155 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t7 with ho10x | ho10p
                                      · linarith only [hw2a, hw7b, S.tr2s hv3 hd0 hu hw hp10 hp7 ho10x, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, fastC2_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw2a, hw10b, S.tr1s hv3 hd0 hu hw hp7 hp10 ho10p, hv7p, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t2 with ho9x | ho9p
                                · linarith only [hv4p, hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, hw9a, hv8p, fastC2_neg_247 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t7 with ho9x | ho9p
                                  · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp9 hp7 ho9x, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC2_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp9 ho9p, hw8b, hw9b, fastC2_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t5 with ho8x | ho8p
                        · linarith only [hw7a, hw5b, S.tr1s hv1 hd0 hu hw hp8 hp5 ho8x, hw8a, fastC2_neg_229 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp5 hp8 ho8p, hw5a, h10, fastC2_neg_230 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, hw7b, hw8b, fastC2_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · linarith only [hw7a, hw3b, S.tr1s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, hw7b, hw8b, fastC2_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t2 with ho8x | ho8p
                        · linarith only [hw8a, hv7p, S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t7 with ho8x | ho8p
                          · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC2_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t4 with ho6x | ho6p
                  · linarith only [S.tr2 hv0 hp0 hp6 ho6p, hw6b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw6b, fastC2_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1s hv1 hd0 hu hw hp6 hp5 ho6x, hw6a, hw5b, fastC2_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t1 with ho6x | ho6p
                  · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, S.tr2s hv1 hd0 hu hw hp5 hp6 ho6p, fastC2_neg_226 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw6b, fastC2_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [S.tr2s hv2 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastC2_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC2_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · linarith only [S.tr2s hv3 hd0 hu hw hp6 hp2 ho6x, hw6a, hw2b, fastC2_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp6 ho6p, hw2a, hw6b, fastC2_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [h01, hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastC2_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp5 hp3 ho5x, hw5a, fastC2_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw3a, hw5b, S.tr1s hv2 hd0 hu hw hp3 hp5 ho5p, fastC2_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp5 hp2 ho5x, hw5a, fastC2_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw2a, hw5b, S.tr1s hv3 hd0 hu hw hp2 hp5 ho5p, fastC2_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · linarith only [h10, S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x, hw4a, fastC2_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastC2_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp4 hp3 ho4x, hw4a, fastC2_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp3 hp4 ho4p, hw3a, fastC2_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp4 hp2 ho4x, hw4a, fastC2_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp2 hp4 ho4p, hw2a, fastC2_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv3 hd0 hu hw hp3 hp2 ho3x, fastC2_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastC2_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]

theorem fastC2_noRoot (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1 / 6) ≤ d) (hd1 : d ≤ (1079 / 5880))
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
  · exact ⟨0 + (4 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastC2_root01 S h 0 1 2 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv1 hv2 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (4 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastC2_root01 S h 0 2 1 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv2 hv1 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (4 + 0 * c + 0 * (c * d) + 0 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastC2_root01 S h 0 3 1 2 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv3 hv1 hv2 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩

end Patrolling
