import Bound.OneOdd

set_option linter.unusedVariables false

set_option maxHeartbeats 0

namespace Patrolling

theorem fastC4_neg_0 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-6) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_1 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 0 * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_2 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-3) * u + (-1) * w) * d
      = 2 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_3 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 3 * u + (-1) * w) * d
      = 0 * d + (-2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_4 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + 0 * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_5 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + 0 * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-1) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_6 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 1 * c + 0 * u + (-1) * w) * d
      = 0 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_7 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + 3 * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-3) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_8 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-3) * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-3) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_9 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_10 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-2) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_11 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 5 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 5 * u + (-1) * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 5 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 5 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_12 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-3 / 2) * c + (-5) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-3 / 2) * c + (-5) * u + (-1) * w) * d
      = (7 / 4) * d + (-3 / 2) * (c * d) + (-5) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-3 / 2) * c + (-5) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_13 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (5 / 2) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (5 / 2) * c + 2 * u + (-1) * w) * d
      = (1 / 4) * d + (5 / 2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (5 / 2) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_14 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (3 / 2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (3 / 2) * c + (-2) * u + (-1) * w) * d
      = (7 / 4) * d + (3 / 2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (3 / 2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_15 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_16 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_17 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-1) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_18 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_19 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_20 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-1) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-1) * c + 0 * u + 0 * w) * d
      = (1 / 2) * d + (-1) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-1) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_21 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-3) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-3) * c + 0 * u + 0 * w) * d
      = (3 / 2) * d + (-3) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-3) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_22 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_23 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-4) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + (-4) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + (-4) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_24 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_25 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-2) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_26 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-4) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_27 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + (-1) * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-1) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_28 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-2) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-2) * u + (-1) * w) * d
      = 2 * d + (-3) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-3) * c + (-2) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_29 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_30 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-4) * u + (-1) * w) * d
      = 1 * d + (-3) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-3) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_31 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + 0 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + 0 * c + (-2) * u + (-1) * w) * d
      = (5 / 2) * d + 0 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + 0 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_32 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-1) * u + (-1) * w) * d
      = 1 * d + 0 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 0 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_33 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + (-4) * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_34 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + 0 * u + (-1) * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_35 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-3) * c + (-2) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-3) * c + (-2) * u + (-2) * w) * d
      = (7 / 2) * d + (-3) * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + (-3) * c + (-2) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_36 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-1) * u + (-1) * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_37 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + (-2) * u + 0 * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_38 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_39 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-7 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-7 / 2) * c + (-4) * u + 0 * w) * d
      = (7 / 4) * d + (-7 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-7 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_40 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_41 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-7) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-7) * c + (-2) * u + 0 * w) * d
      = (7 / 2) * d + (-7) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + (-7) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_42 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-3) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-3) * c + 3 * u + 0 * w) * d
      = 0 * d + (-3) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-3) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_43 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-6) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-6) * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-1) * c + (-6) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_44 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 2 * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 2 * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + 2 * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + 2 * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_45 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + 0 * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_46 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + (-3) * u + (-1) * w) * d
      = 1 * d + 2 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 2 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_47 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (13 / 2) * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (13 / 2) * c + 1 * u + (-2) * w) * d
      = (1 / 4) * d + (13 / 2) * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (13 / 2) * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_48 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 2 * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 2 * c + 3 * u + (-1) * w) * d
      = 1 * d + 2 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 2 * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_49 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 5 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_50 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + 0 * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_51 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + 1 * c + (-2) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + 1 * c + (-2) * u + (-2) * w) * d
      = (7 / 2) * d + 1 * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + 1 * c + (-2) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_52 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 2 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 2 * c + (-1) * u + (-1) * w) * d
      = 0 * d + 2 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 2 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_53 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 4 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 4 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 4 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + 4 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_54 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-6) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-6) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-6) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-6) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_55 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_56 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + 1 * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-3) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_57 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-3 / 2) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-3 / 2) * c + 1 * u + 0 * w) * d
      = (1 / 4) * d + (-3 / 2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-3 / 2) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_58 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_59 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + (-4) * u + 0 * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_60 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + 0 * u + 0 * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_61 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-2) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_62 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-3 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-3 / 2) * c + 0 * u + (-1) * w) * d
      = (5 / 4) * d + (-3 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-3 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_63 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (9 / 4) + (-9 / 2) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((9 / 4) + (-9 / 2) * c + (-2) * u + 0 * w) * d
      = (9 / 4) * d + (-9 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((9 / 4) + (-9 / 2) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_64 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-6) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_65 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-2) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_66 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-2) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_67 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-3) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-3) * c + (-3) * u + 0 * w) * d
      = 0 * d + (-3) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-3) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_68 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 1 * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 1 * c + (-3) * u + (-1) * w) * d
      = (1 / 2) * d + 1 * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + 1 * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_69 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + (-6) * u + (-1) * w) * d
      = 1 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-1) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_70 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + 0 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + 0 * c + 0 * u + (-1) * w) * d
      = (5 / 2) * d + 0 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + 0 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_71 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-6) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_72 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-1) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_73 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 2 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 2 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 2 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_74 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-6) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_75 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-5) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-5) * c + (-1) * u + 0 * w) * d
      = 1 * d + (-5) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-5) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_76 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-6) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-6) * c + 0 * u + 0 * w) * d
      = 0 * d + (-6) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-6) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_77 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 2 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_78 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 0 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_79 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_80 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-3) * u + (-1) * w) * d
      = 1 * d + (-4) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_81 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (13 / 4) + (-7 / 2) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((13 / 4) + (-7 / 2) * c + (-4) * u + (-1) * w) * d
      = (13 / 4) * d + (-7 / 2) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((13 / 4) + (-7 / 2) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_82 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + 0 * u + (-1) * w) * d
      = 0 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-1) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_83 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_84 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + 1 * u + (-2) * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_85 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (3 / 2) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (3 / 2) * c + (-4) * u + (-1) * w) * d
      = (7 / 4) * d + (3 / 2) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (3 / 2) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_86 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (5 / 2) * c + 4 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (5 / 2) * c + 4 * u + (-1) * w) * d
      = (1 / 4) * d + (5 / 2) * (c * d) + 4 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (5 / 2) * c + 4 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_87 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-7 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d
      = (7 / 4) * d + (-7 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_88 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-9 / 2) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-9 / 2) * c + (-1) * u + 0 * w) * d
      = (7 / 4) * d + (-9 / 2) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-9 / 2) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_89 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + (-1) * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-3) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_90 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-6) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-6) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-6) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_91 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + 0 * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_92 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + 0 * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_93 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (1 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (1 / 2) * c + 0 * u + (-1) * w) * d
      = (5 / 4) * d + (1 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (1 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_94 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-1) * c + (-2) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-1) * c + (-2) * u + (-2) * w) * d
      = (7 / 2) * d + (-1) * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + (-1) * c + (-2) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_95 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (1 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (1 / 2) * c + (-1) * u + (-1) * w) * d
      = (3 / 4) * d + (1 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (1 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_96 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + 0 * u + 0 * w) * d
      = (5 / 2) * d + (-5) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + (-5) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_97 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 3 * u + 0 * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_98 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + (-8) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + (-8) * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + (-8) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + (-8) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_99 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 10 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 10 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 10 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + 10 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_100 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-5 / 2) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-5 / 2) * c + 5 * u + 0 * w) * d
      = (3 / 4) * d + (-5 / 2) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-5 / 2) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_101 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (5 / 2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (5 / 2) * c + (-2) * u + (-1) * w) * d
      = (1 / 4) * d + (5 / 2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (5 / 2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_102 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (1 / 2) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (1 / 2) * c + 1 * u + (-1) * w) * d
      = (3 / 4) * d + (1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (1 / 2) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_103 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-9 / 2) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-9 / 2) * c + (-4) * u + 0 * w) * d
      = (5 / 4) * d + (-9 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-9 / 2) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_104 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-11 / 2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-11 / 2) * c + (-2) * u + 0 * w) * d
      = (7 / 4) * d + (-11 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-11 / 2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_105 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-9 / 2) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-9 / 2) * c + 1 * u + 0 * w) * d
      = (7 / 4) * d + (-9 / 2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-9 / 2) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_106 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 3 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_107 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 2 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_108 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 0 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_109 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-2) * c + (-1) * u + (-1) * w) * d
      = 2 * d + (-2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_110 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + (-2) * u + (-1) * w) * d
      = (1 / 2) * d + 0 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + 0 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_111 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-5) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-5) * u + (-1) * w) * d
      = 1 * d + (-2) * (c * d) + (-5) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-5) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_112 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (13 / 4) + (-3 / 2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((13 / 4) + (-3 / 2) * c + (-2) * u + (-1) * w) * d
      = (13 / 4) * d + (-3 / 2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((13 / 4) + (-3 / 2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_113 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (3 / 2) * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (3 / 2) * c + (-1) * u + (-2) * w) * d
      = (7 / 4) * d + (3 / 2) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (3 / 2) * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_114 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (3 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d
      = (1 / 4) * d + (3 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_115 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-10) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-10) * u + 0 * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-10) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-10) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_116 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-7 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-7 / 2) * c + (-4) * u + 0 * w) * d
      = (3 / 4) * d + (-7 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-7 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_117 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-7 / 2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-7 / 2) * c + (-6) * u + 0 * w) * d
      = (3 / 4) * d + (-7 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-7 / 2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_118 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-3 / 2) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-3 / 2) * c + 5 * u + 0 * w) * d
      = (1 / 4) * d + (-3 / 2) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-3 / 2) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_119 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-4) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-4) * c + 0 * u + 0 * w) * d
      = 0 * d + (-4) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-4) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_120 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + 3 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + 3 * u + (-1) * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + 3 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_121 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-7 / 2) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-7 / 2) * c + (-6) * u + (-1) * w) * d
      = (5 / 4) * d + (-7 / 2) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-7 / 2) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_122 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-11 / 2) * c + (-9) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-11 / 2) * c + (-9) * u + (-1) * w) * d
      = (7 / 4) * d + (-11 / 2) * (c * d) + (-9) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-11 / 2) * c + (-9) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_123 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-2) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-2) * c + 2 * u + (-1) * w) * d
      = (5 / 2) * d + (-2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + (-2) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_124 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-5 / 2) * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-5 / 2) * c + (-1) * u + (-2) * w) * d
      = (7 / 4) * d + (-5 / 2) * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-5 / 2) * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_125 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_126 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-6) * c + (-3) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-6) * c + (-3) * u + (-1) * w) * d
      = 3 * d + (-6) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (3 + (-6) * c + (-3) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_127 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-5) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_128 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-3) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-5) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_129 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-3) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-3) * c + (-3) * u + (-1) * w) * d
      = (3 / 2) * d + (-3) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-3) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_130 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 0 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 0 * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + 0 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + 0 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_131 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 3 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 3 * c + 0 * u + (-1) * w) * d
      = 0 * d + 3 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 3 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_132 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + (-1) * u + 0 * w) * d
      = (1 / 2) * d + (-2) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_133 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 1 * u + (-1) * w) * d
      = 0 * d + 0 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_134 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_135 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_136 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 2 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 2 * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + 2 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + 2 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_137 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 5 * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 5 * c + 1 * u + (-2) * w) * d
      = 1 * d + 5 * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 5 * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_138 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 5 * u + 0 * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_139 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (5 / 2) * c + (-2) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (5 / 2) * c + (-2) * u + (-1) * w) * d
      = (5 / 4) * d + (5 / 2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (5 / 2) * c + (-2) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_140 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (3 / 2) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (3 / 2) * c + 2 * u + (-1) * w) * d
      = (3 / 4) * d + (3 / 2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (3 / 2) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_141 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-11 / 2) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-11 / 2) * c + (-2) * u + 0 * w) * d
      = (3 / 4) * d + (-11 / 2) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-11 / 2) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_142 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-10) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-10) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-10) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-10) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_143 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-9 / 2) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-9 / 2) * c + 2 * u + 0 * w) * d
      = (5 / 4) * d + (-9 / 2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-9 / 2) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_144 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (3 / 2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (3 / 2) * c + (-2) * u + (-1) * w) * d
      = (3 / 4) * d + (3 / 2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (3 / 2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_145 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-1) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-1) * c + (-1) * u + (-1) * w) * d
      = (3 / 2) * d + (-1) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-1) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_146 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (11 / 2) * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (11 / 2) * c + 1 * u + (-2) * w) * d
      = (7 / 4) * d + (11 / 2) * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (11 / 2) * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_147 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-8) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-8) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-8) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + (-8) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_148 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + 0 * c + 1 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 0 * c + 1 * u + (-1) * w) * d
      = 2 * d + 0 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + 0 * c + 1 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_149 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-6) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-6) * c + 1 * u + 0 * w) * d
      = (3 / 2) * d + (-6) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-6) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_150 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-8) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-8) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-8) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-8) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_151 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 1 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 1 * c + 1 * u + (-1) * w) * d
      = (3 / 2) * d + 1 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + 1 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_152 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 1 * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 1 * c + (-1) * u + (-1) * w) * d
      = (3 / 2) * d + 1 * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + 1 * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_153 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 6 * c + (-2) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 6 * c + (-2) * u + (-2) * w) * d
      = 1 * d + 6 * (c * d) + (-2) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 6 * c + (-2) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_154 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-2) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-2) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-2) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_155 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + (-9) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + (-9) * u + 0 * w) * d
      = (1 / 2) * d + 0 * (c * d) + (-9) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + 0 * c + (-9) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_156 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 5 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 5 * c + (-2) * u + (-1) * w) * d
      = 0 * d + 5 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 5 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_157 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-4) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-4) * c + (-1) * u + (-1) * w) * d
      = 3 * d + (-4) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (3 + (-4) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_158 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 5 * c + 0 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 5 * c + 0 * u + (-2) * w) * d
      = (1 / 2) * d + 5 * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + 5 * c + 0 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_159 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-6) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-6) * c + (-1) * u + 0 * w) * d
      = (5 / 2) * d + (-6) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + (-6) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_160 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 5 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 5 * c + 0 * u + (-1) * w) * d
      = 0 * d + 5 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 5 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_161 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 6 * c + 0 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 6 * c + 0 * u + (-2) * w) * d
      = 0 * d + 6 * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 6 * c + 0 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_162 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + 0 * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_163 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-4) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_164 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-4) * u + (-1) * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_165 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_166 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 2 * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 2 * c + 1 * u + (-1) * w) * d
      = 0 * d + 2 * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 2 * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_167 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-1) * u + (-2) * w) * d
      = 1 * d + 3 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 3 * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_168 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 5 * c + (-1) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 5 * c + (-1) * u + (-2) * w) * d
      = 1 * d + 5 * (c * d) + (-1) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 5 * c + (-1) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_169 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-4) * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-4) * c + (-4) * u + 0 * w) * d
      = 1 * d + (-4) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-4) * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_170 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + (-4) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + (-4) * u + 0 * w) * d
      = 0 * d + 0 * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + (-4) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_171 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 4 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 4 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 4 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 4 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_172 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-6) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-6) * c + (-6) * u + (-1) * w) * d
      = (3 / 2) * d + (-6) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-6) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_173 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-4) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-4) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-4) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-4) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_174 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-6) * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-6) * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + (-6) * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-6) * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_175 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_176 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 0 * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 0 * c + 3 * u + (-1) * w) * d
      = 0 * d + 0 * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 0 * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_177 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + (-3) * u + (-2) * w) * d
      = 1 * d + 1 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 1 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_178 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-1) * u + (-1) * w) * d
      = 1 * d + (-2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_179 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-3) * u + (-2) * w) * d
      = 1 * d + 3 * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 3 * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_180 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (3 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_181 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + 0 * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + 0 * c + 2 * u + (-1) * w) * d
      = (3 / 2) * d + 0 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + 0 * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_182 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-7 / 2) * c + 1 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-7 / 2) * c + 1 * u + 0 * w) * d
      = (5 / 4) * d + (-7 / 2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-7 / 2) * c + 1 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_183 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-9 / 2) * c + 5 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-9 / 2) * c + 5 * u + (-1) * w) * d
      = (5 / 4) * d + (-9 / 2) * (c * d) + 5 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-9 / 2) * c + 5 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_184 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-2) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-2) * c + (-3) * u + (-1) * w) * d
      = 2 * d + (-2) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-2) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_185 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-3 / 2) * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-3 / 2) * c + 2 * u + (-1) * w) * d
      = (5 / 4) * d + (-3 / 2) * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-3 / 2) * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_186 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + 0 * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + 1 * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_187 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-5 / 2) * c + 2 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-5 / 2) * c + 2 * u + 0 * w) * d
      = (1 / 4) * d + (-5 / 2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-5 / 2) * c + 2 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_188 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + 3 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + 3 * u + (-1) * w) * d
      = 1 * d + (-2) * (c * d) + 3 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + 3 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_189 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-5 / 2) * c + 2 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-5 / 2) * c + 2 * u + (-2) * w) * d
      = (5 / 4) * d + (-5 / 2) * (c * d) + 2 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-5 / 2) * c + 2 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_190 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-7 / 2) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-7 / 2) * c + 3 * u + 0 * w) * d
      = (5 / 4) * d + (-7 / 2) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-7 / 2) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_191 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-9 / 2) * c + 2 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-9 / 2) * c + 2 * u + (-2) * w) * d
      = (5 / 4) * d + (-9 / 2) * (c * d) + 2 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-9 / 2) * c + 2 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_192 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-7 / 2) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-7 / 2) * c + 1 * u + 0 * w) * d
      = (1 / 4) * d + (-7 / 2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-7 / 2) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_193 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-7) * c + 0 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-7) * c + 0 * u + 0 * w) * d
      = (7 / 2) * d + (-7) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + (-7) * c + 0 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_194 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-3 / 2) * c + (-1) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-3 / 2) * c + (-1) * u + 0 * w) * d
      = (1 / 4) * d + (-3 / 2) * (c * d) + (-1) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-3 / 2) * c + (-1) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_195 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-2) * c + (-6) * u + 0 * w) * d
      = 1 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_196 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-5) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-5) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-5) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-5) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_197 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-1) * u + (-1) * w) * d
      = 2 * d + (-4) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_198 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-1 / 2) * c + 2 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-1 / 2) * c + 2 * u + (-2) * w) * d
      = (5 / 4) * d + (-1 / 2) * (c * d) + 2 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-1 / 2) * c + 2 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_199 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-4) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_200 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + (-2) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + (-2) * c + 1 * u + 0 * w) * d
      = (1 / 2) * d + (-2) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + (-2) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_201 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-9) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-9) * u + 0 * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-9) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-9) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_202 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-9 / 2) * c + 2 * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-9 / 2) * c + 2 * u + 0 * w) * d
      = (5 / 4) * d + (-9 / 2) * (c * d) + 2 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-9 / 2) * c + 2 * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_203 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-1) * c + (-6) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-1) * c + (-6) * u + (-1) * w) * d
      = 2 * d + (-1) * (c * d) + (-6) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-1) * c + (-6) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_204 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + (-2) * u + (-1) * w) * d
      = 1 * d + 3 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 3 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_205 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + 2 * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 1 * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_206 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-1 / 2) * c + (-8) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-1 / 2) * c + (-8) * u + 0 * w) * d
      = (1 / 4) * d + (-1 / 2) * (c * d) + (-8) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-1 / 2) * c + (-8) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_207 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_208 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + 5 * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-5) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_209 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (-1 / 2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (-1 / 2) * c + (-1) * u + (-1) * w) * d
      = (5 / 4) * d + (-1 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (-1 / 2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_210 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (3 / 2) * c + (-1) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d
      = (5 / 4) * d + (3 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (3 / 2) * c + (-1) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_211 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (7 / 2) * c + 2 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (7 / 2) * c + 2 * u + (-2) * w) * d
      = (5 / 4) * d + (7 / 2) * (c * d) + 2 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (7 / 2) * c + 2 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_212 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (15 / 2) * c + 0 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (15 / 2) * c + 0 * u + (-2) * w) * d
      = (1 / 4) * d + (15 / 2) * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (15 / 2) * c + 0 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_213 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + (-2) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + (-2) * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + 1 * c + (-2) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_214 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 1 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_215 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + 4 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + 4 * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + 4 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + 4 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_216 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-2) * c + (-1) * u + (-1) * w) * d
      = 2 * d + (-2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_217 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-1) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-1) * c + 0 * u + (-1) * w) * d
      = 3 * d + (-1) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (3 + (-1) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_218 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 4 * c + 0 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 4 * c + 0 * u + (-2) * w) * d
      = 1 * d + 4 * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 4 * c + 0 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_219 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-1) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-1) * c + 1 * u + (-1) * w) * d
      = (5 / 2) * d + (-1) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + (-1) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_220 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-6) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_221 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-4) * c + (-2) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-4) * c + (-2) * u + 0 * w) * d
      = 2 * d + (-4) * (c * d) + (-2) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-4) * c + (-2) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_222 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-2) * c + 0 * u + (-1) * w) * d
      = (7 / 2) * d + (-2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + (-2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_223 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_224 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-3) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-3) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_225 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + 5 * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-1) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_226 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-5) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-5) * c + 0 * u + (-1) * w) * d
      = 3 * d + (-5) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (3 + (-5) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_227 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 4) + (3 / 2) * c + 2 * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 4) + (3 / 2) * c + 2 * u + (-2) * w) * d
      = (5 / 4) * d + (3 / 2) * (c * d) + 2 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 4) + (3 / 2) * c + 2 * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_228 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    3 + (-3) * c + 0 * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (3 + (-3) * c + 0 * u + (-1) * w) * d
      = 3 * d + (-3) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (3 + (-3) * c + 0 * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_229 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-6) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_230 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-9 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-9 / 2) * c + 0 * u + 0 * w) * d
      = (1 / 4) * d + (-9 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-9 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_231 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-2) * c + (-9) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-2) * c + (-9) * u + 0 * w) * d
      = (3 / 2) * d + (-2) * (c * d) + (-9) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-2) * c + (-9) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_232 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-5 / 2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-5 / 2) * c + (-4) * u + 0 * w) * d
      = (1 / 4) * d + (-5 / 2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-5 / 2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_233 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + 3 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + 3 * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + 3 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-1) * c + 3 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_234 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + 1 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + 1 * u + 0 * w) * d
      = 0 * d + (-1) * (c * d) + 1 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-1) * c + 1 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_235 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (5 / 2) + (-5) * c + 1 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((5 / 2) + (-5) * c + 1 * u + (-1) * w) * d
      = (5 / 2) * d + (-5) * (c * d) + 1 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((5 / 2) + (-5) * c + 1 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_236 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-1) * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-1) * c + 1 * u + (-2) * w) * d
      = 1 * d + (-1) * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-1) * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_237 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 2) + 0 * c + 3 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 2) + 0 * c + 3 * u + (-2) * w) * d
      = (1 / 2) * d + 0 * (c * d) + 3 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 2) + 0 * c + 3 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_238 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 2) + (-2) * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 2) + (-2) * c + (-2) * u + (-1) * w) * d
      = (7 / 2) * d + (-2) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 2) + (-2) * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_239 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 3 * c + 1 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 3 * c + 1 * u + (-2) * w) * d
      = 1 * d + 3 * (c * d) + 1 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 3 * c + 1 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_240 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (1 / 2) * c + (-7) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (1 / 2) * c + (-7) * u + 0 * w) * d
      = (1 / 4) * d + (1 / 2) * (c * d) + (-7) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (1 / 2) * c + (-7) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_241 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-7 / 2) * c + (-6) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-7 / 2) * c + (-6) * u + 0 * w) * d
      = (7 / 4) * d + (-7 / 2) * (c * d) + (-6) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-7 / 2) * c + (-6) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_242 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-7 / 2) * c + 0 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d
      = (3 / 4) * d + (-7 / 2) * (c * d) + 0 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-7 / 2) * c + 0 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_243 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-3 / 2) * c + (-5) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-3 / 2) * c + (-5) * u + (-1) * w) * d
      = (3 / 4) * d + (-3 / 2) * (c * d) + (-5) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-3 / 2) * c + (-5) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_244 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (-3 / 2) * c + (-3) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (-3 / 2) * c + (-3) * u + (-1) * w) * d
      = (7 / 4) * d + (-3 / 2) * (c * d) + (-3) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (-3 / 2) * c + (-3) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_245 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (7 / 2) * c + (-5) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (7 / 2) * c + (-5) * u + (-1) * w) * d
      = (1 / 4) * d + (7 / 2) * (c * d) + (-5) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (7 / 2) * c + (-5) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_246 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (11 / 4) + (-1 / 2) * c + 0 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((11 / 4) + (-1 / 2) * c + 0 * u + (-1) * w) * d
      = (11 / 4) * d + (-1 / 2) * (c * d) + 0 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((11 / 4) + (-1 / 2) * c + 0 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_247 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-11 / 2) * c + (-2) * u + 1 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-11 / 2) * c + (-2) * u + 1 * w) * d
      = (1 / 4) * d + (-11 / 2) * (c * d) + (-2) * (c * d * d) + 1 * c := by
    rw [hu]; linear_combination 1 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-11 / 2) * c + (-2) * u + 1 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_248 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + (-3) * c + 5 * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + (-3) * c + 5 * u + 0 * w) * d
      = 1 * d + (-3) * (c * d) + 5 * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + (-3) * c + 5 * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_249 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (5 / 2) * c + (-9) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (5 / 2) * c + (-9) * u + (-1) * w) * d
      = (7 / 4) * d + (5 / 2) * (c * d) + (-9) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (5 / 2) * c + (-9) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_250 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (7 / 4) + (1 / 2) * c + (-1) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((7 / 4) + (1 / 2) * c + (-1) * u + (-1) * w) * d
      = (7 / 4) * d + (1 / 2) * (c * d) + (-1) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((7 / 4) + (1 / 2) * c + (-1) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_251 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (13 / 2) * c + 0 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (13 / 2) * c + 0 * u + (-2) * w) * d
      = (3 / 4) * d + (13 / 2) * (c * d) + 0 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (13 / 2) * c + 0 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_252 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (-23 / 2) * c + (-5) * u + 1 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (-23 / 2) * c + (-5) * u + 1 * w) * d
      = (3 / 4) * d + (-23 / 2) * (c * d) + (-5) * (c * d * d) + 1 * c := by
    rw [hu]; linear_combination 1 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (-23 / 2) * c + (-5) * u + 1 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_253 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-12) * c + (-3) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-12) * c + (-3) * u + 0 * w) * d
      = (3 / 2) * d + (-12) * (c * d) + (-3) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-12) * c + (-3) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_254 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (1 / 4) + (-13 / 2) * c + (-5) * u + 1 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((1 / 4) + (-13 / 2) * c + (-5) * u + 1 * w) * d
      = (1 / 4) * d + (-13 / 2) * (c * d) + (-5) * (c * d * d) + 1 * c := by
    rw [hu]; linear_combination 1 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((1 / 4) + (-13 / 2) * c + (-5) * u + 1 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_255 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-5) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-5) * u + 0 * w) * d
      = 2 * d + (-5) * (c * d) + (-5) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-5) * c + (-5) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_256 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-5) * c + (-2) * u + (-1) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-5) * c + (-2) * u + (-1) * w) * d
      = 2 * d + (-5) * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-5) * c + (-2) * u + (-1) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_257 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 2) + (-4) * c + (-3) * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 2) + (-4) * c + (-3) * u + (-2) * w) * d
      = (3 / 2) * d + (-4) * (c * d) + (-3) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 2) + (-4) * c + (-3) * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_258 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + 1 * c + 2 * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + 1 * c + 2 * u + (-1) * w) * d
      = 0 * d + 1 * (c * d) + 2 * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + 1 * c + 2 * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_259 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 0 * c + (-5) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 0 * c + (-5) * u + (-1) * w) * d
      = 1 * d + 0 * (c * d) + (-5) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 0 * c + (-5) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_260 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    1 + 1 * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (1 + 1 * c + (-4) * u + (-1) * w) * d
      = 1 * d + 1 * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (1 + 1 * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_261 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-13) * u + 0 * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-13) * u + 0 * w) * d
      = 2 * d + (-3) * (c * d) + (-13) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-3) * c + (-13) * u + 0 * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_262 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-2) * c + (-4) * u + 0 * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-2) * c + (-4) * u + 0 * w) * d
      = 0 * d + (-2) * (c * d) + (-4) * (c * d * d) + 0 * c := by
    rw [hu]; linear_combination 0 * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-2) * c + (-4) * u + 0 * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_263 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    (3 / 4) + (5 / 2) * c + 4 * u + (-2) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((3 / 4) + (5 / 2) * c + 4 * u + (-2) * w) * d
      = (3 / 4) * d + (5 / 2) * (c * d) + 4 * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : ((3 / 4) + (5 / 2) * c + 4 * u + (-2) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_264 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + (-3) * c + (-5) * u + (-2) * w < 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + (-3) * c + (-5) * u + (-2) * w) * d
      = 2 * d + (-3) * (c * d) + (-5) * (c * d * d) + (-2) * c := by
    rw [hu]; linear_combination (-2) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + (-3) * c + (-5) * u + (-2) * w) * d < 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact neg_of_mul_neg_left key hd0.le

theorem fastC4_neg_265 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    0 + (-1) * c + (-4) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (0 + (-1) * c + (-4) * u + (-1) * w) * d
      = 0 * d + (-1) * (c * d) + (-4) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (0 + (-1) * c + (-4) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_neg_266 {c d u w : ℝ} (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d)
    (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5)) (hu : u = c * d) (hw : w = c / d) :
    2 + 1 * c + (-2) * u + (-1) * w ≤ 0 := by
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : (2 + 1 * c + (-2) * u + (-1) * w) * d
      = 2 * d + 1 * (c * d) + (-2) * (c * d * d) + (-1) * c := by
    rw [hu]; linear_combination (-1) * hwd
  have x1 : 0 ≤ (51 / 100) - c := by linarith
  have x2 : 0 < c - 1 / 2 := by linarith
  have y1 : 0 ≤ d - (1977 / 10621) := by linarith
  have y2 : 0 ≤ (1 / 5) - d := by linarith
  have key : (2 + 1 * c + (-2) * u + (-1) * w) * d ≤ 0 := by
    rw [e]
    linarith [mul_nonneg x1 hd0.le, mul_nonneg x1 y1, mul_nonneg x1 y2, mul_nonneg x1 (mul_nonneg y1 y2),
      mul_nonneg x1 (mul_nonneg y1 y1), mul_nonneg x1 (mul_nonneg y2 y2), mul_nonneg x1 (mul_pos hd0 hd0).le,
      mul_pos x2 hd0, mul_nonneg x2.le y1, mul_nonneg x2.le y2, mul_nonneg x2.le (mul_nonneg y1 y2),
      mul_nonneg x2.le (mul_nonneg y1 y1), mul_nonneg x2.le (mul_nonneg y2 y2), mul_pos x2 (mul_pos hd0 hd0)]
  exact nonpos_of_mul_nonpos_left key hd0

theorem fastC4_root01 (S : Schedule 4) (h : Patrols S) (A0 A1 A2 A3 : Fin 4)
    (hall : ∀ i : Fin 4, A0 = i ∨ A1 = i ∨ A2 = i ∨ A3 = i) (c d u w : ℝ)
    (hc0 : 1 / 2 < c) (hc1 : c ≤ (51 / 100)) (hd0 : 0 < d) (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5))
    (hu : u = c * d) (hw : w = c / d) (hL : S.L = 1 * c + 3 * u)
    (hv0 : S.v A0 = 1) (hv1 : S.v A1 = d) (hv2 : S.v A2 = d) (hv3 : S.v A3 = d) (N0 : ℝ)
    (hN0 : 0 ≤ N0) (t0 t1 : ℝ) (hl0 : N0 + (3 + 0 * c + 0 * u + 1 * w) ≤ t0) (h01 : t0 ≤ t1) (h10 : t1 ≤ t0 + 1)
    (hp0' : S.pos A0 t0 = 0) (hp1' : S.pos A1 t1 = 0) (hq : ∀ c u, t0 < u → u < t1 → S.pos c u ≠ 0) :
    False := by
  have hu0 : 0 < u := by rw [hu]; exact mul_pos (by linarith) hd0
  have hu1 : u ≤ (1 / 5) * c := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ (1 / 5) - d)]
  have hu2 : (1977 / 10621) * c ≤ u := by
    rw [hu]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c) (by linarith : (0 : ℝ) ≤ d - (1977 / 10621))]
  have hw1 : 0 < w := by rw [hw]; exact div_pos (by linarith) hd0
  have hp0 : S.pos A0 t0 = 0 * c + 0 * u := by rw [hp0']; ring
  have hp1 : S.pos A1 t1 = 0 * c + 0 * u := by rw [hp1']; ring
  have hl1 : N0 + (3 + 0 * c + 0 * u + 1 * w) ≤ t1 := by linarith only [hl0, h01]
  obtain ⟨i, t2, ⟨hw2a, hw2b⟩, hp2⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
  have hl2 : N0 + (2 + 1 * c + 3 * u + 1 * w) ≤ t2 := by linarith only [hw2a, hl0]
  rcases hall i with hi | hi | hi | hi <;> subst hi
  · rcases le_total t2 t0 with ho2x | ho2p
    · linarith only [S.tr1 hv0 hp2 hp0 ho2x, hw2a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [S.tr2 hv0 hp0 hp2 ho2p, hw2b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
  · rcases le_total t2 t1 with ho2x | ho2p
    · linarith only [hw2a, h10, S.tr1s hv1 hd0 hu hw hp2 hp1 ho2x, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
    · linarith only [h01, hw2b, S.tr2s hv1 hd0 hu hw hp1 hp2 ho2p, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (2 + 1 * c + 0 * u + 1 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastC4_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastC4_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv2 hd0 hu hw hp3 hp2 ho3x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastC4_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (1 / 2) * c + (-2) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((11 / 4) + (1 / 2) * c + (-2) * u + 1 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · have hv4p := S.tr2 hv0 hp0 hp4 ho4p
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + ((5 / 2) + 0 * c + 0 * u + 1 * w) ≤ t5 := by linarith only [hw5a, hl0]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · linarith only [hw5a, S.tr1 hv0 hp5 hp0 ho5x, fastC4_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t4 with ho5x | ho5p
              · linarith only [S.tr2 hv0 hp0 hp5 ho5p, hw4b, S.tr1 hv0 hp5 hp4 ho5x, fastC4_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4p, hw5b, S.tr2 hv0 hp4 hp5 ho5p, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · linarith only [h10, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, hw5a, fastC4_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [h01, hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · have hv5x := S.tr2s hv2 hd0 hu hw hp5 hp2 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t6 := by linarith only [hw6a, hl5]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · have hv6x := S.tr1 hv0 hp6 hp0 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((1 / 2) + 2 * c + 2 * u + 1 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [hw7a, S.tr2 hv0 hp7 hp6 ho7x, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw7b, S.tr1 hv0 hp6 hp7 ho7p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw7b, S.tr2 hv0 hp0 hp7 ho7p, hv6x, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hv4p, hv6x, hw7b, S.tr1 hv0 hp4 hp7 ho7p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · have hv7x := S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((11 / 4) + (-1 / 2) * c + (-1) * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl0]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [hw8a, hv6x, S.tr2 hv0 hp8 hp6 ho8x, fastC4_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr1 hv0 hp8 hp0 ho8x, hw8a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw8b, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hv4p, hw8b, S.tr2 hv0 hp4 hp8 ho8p, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp7 ho8x, hw8a, hv6x, hw7b, fastC4_neg_34 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp7 hp8 ho8p, hw7a, hw6a, fastC4_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [h01, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, fastC4_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t5 with ho8x | ho8p
                        · linarith only [hw6a, S.tr2s hv2 hd0 hu hw hp8 hp5 ho8x, hw8a, hv6x, fastC4_neg_37 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, S.tr1s hv2 hd0 hu hw hp5 hp8 ho8p, hw5a, hw2b, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw2a, hw8b, S.tr1s hv2 hd0 hu hw hp2 hp8 ho8p, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · have hv8x := S.tr1s hv3 hd0 hu hw hp8 hp3 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + (2 + 0 * c + 3 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl0]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hv6x, S.tr2 hv0 hp9 hp6 ho9x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t0 with ho9x | ho9p
                              · have hv9p := S.tr1 hv0 hp6 hp9 ho9p
                                have hv9x := S.tr1 hv0 hp9 hp0 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + (2 + 1 * c + (-1) * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t6 with ho10x | ho10p
                                  · linarith only [hv6x, S.tr2 hv0 hp10 hp6 ho10x, hw10a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · have hv10p := S.tr1 hv0 hp6 hp10 ho10p
                                      have hv10x := S.tr1 hv0 hp10 hp9 ho10x
                                      obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                      have hl11 : N0 + (1 + 2 * c + 0 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl3]
                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hv6x, S.tr2 hv0 hp11 hp6 ho11x, hw11a, hv8x, hw8a, fastC4_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t10 with ho11x | ho11p
                                          · linarith only [hw8a, hv9x, hv10x, S.tr1 hv0 hp11 hp10 ho11x, hw11a, hv8x, fastC4_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t9 with ho11x | ho11p
                                            · linarith only [hv9x, S.tr1 hv0 hp11 hp9 ho11x, S.tr2 hv0 hp10 hp11 ho11p, hw10a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t0 with ho11x | ho11p
                                              · linarith only [S.tr2 hv0 hp9 hp11 ho11p, hw9a, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t4 with ho11x | ho11p
                                                · linarith only [hw4b, S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · have hv11p := S.tr2 hv0 hp4 hp11 ho11p
                                                  obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                  have hl12 : N0 + ((1 / 2) + 2 * c + 0 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl6]
                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                  · rcases le_total t12 t6 with ho12x | ho12p
                                                    · linarith only [S.tr2 hv0 hp12 hp6 ho12x, hw12a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t10 with ho12x | ho12p
                                                      · linarith only [S.tr2 hv0 hp12 hp10 ho12x, S.tr1 hv0 hp6 hp12 ho12p, hw6a, hw5a, hv9x, hv10x, fastC4_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t9 with ho12x | ho12p
                                                        · linarith only [S.tr1 hv0 hp10 hp12 ho12p, hv10p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t0 with ho12x | ho12p
                                                          · linarith only [S.tr2 hv0 hp9 hp12 ho12p, hv9p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t4 with ho12x | ho12p
                                                            · linarith only [S.tr2 hv0 hp0 hp12 ho12p, hv6x, hw12b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t11 with ho12x | ho12p
                                                              · linarith only [S.tr2 hv0 hp4 hp12 ho12p, hv4p, hv6x, hw12b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv6x, hw12b, S.tr1 hv0 hp11 hp12 ho12p, hv11p, hv4p, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                    · have hv12x := S.tr1s hv1 hd0 hu hw hp12 hp7 ho12x
                                                      obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                      have hl13 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl6]
                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                      · rcases le_total t13 t6 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv6x, S.tr2 hv0 hp13 hp6 ho13x, hs13, h01, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t10 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv10x, S.tr2 hv0 hp13 hp10 ho13x, S.tr1 hv0 hp6 hp13 ho13p, hw6a, hw5a, hv9x, fastC4_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [h01, hv9x, hv10x, S.tr2 hv0 hp13 hp10 ho13x, hs13, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t9 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hv9x, S.tr2 hv0 hp13 hp9 ho13x, S.tr1 hv0 hp10 hp13 ho13p, hw10a, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv9x, S.tr2 hv0 hp13 hp9 ho13x, hs13, h01, fastC4_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t0 with ho13x | ho13p
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hw13b, S.tr1 hv0 hp9 hp13 ho13p, hv9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv12x, hw12a, hw13b, hs13, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t4 with ho13x | ho13p
                                                                · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                  · linarith only [hw13b, S.tr2 hv0 hp0 hp13 ho13p, hv6x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv12x, hw12a, hw13b, hs13, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t11 with ho13x | ho13p
                                                                  · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                    · linarith only [hw13b, S.tr1 hv0 hp4 hp13 ho13p, hv4p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr1 hv0 hp4 hp13 ho13p, hv4p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                    · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t12 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [hv12x, S.tr2s hv1 hd0 hu hw hp13 hp12 ho13x, hw13a, hw7b, fastC4_neg_75 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv12x, S.tr2s hv1 hd0 hu hw hp13 hp12 ho13x, hs13, hv7x, fastC4_neg_76 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw7b, S.tr2s hv1 hd0 hu hw hp13 hp7 ho13x, S.tr1s hv1 hd0 hu hw hp12 hp13 ho13p, hw12a, fastC4_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv7x, S.tr2s hv1 hd0 hu hw hp13 hp7 ho13x, hs13, fastC4_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t1 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hw13b, S.tr1s hv1 hd0 hu hw hp7 hp13 ho13p, hv12x, hw12a, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw13b, S.tr1s hv1 hd0 hu hw hp7 hp13 ho13p, hv12x, hw12a, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hv12x, hw12a, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv12x, hw12a, hw13b, hs13, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t5 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [S.tr2s hv2 hd0 hu hw hp13 hp5 ho13x, hw13a, hw6a, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [h01, hw2b, hv5x, S.tr2s hv2 hd0 hu hw hp13 hp5 ho13x, hs13, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t2 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv2 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv2 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, hv6x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, hv6x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t8 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [hw6a, hw5a, hw8b, S.tr2s hv3 hd0 hu hw hp13 hp8 ho13x, hw13a, fastC4_neg_81 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [h01, hw3b, hv8x, S.tr2s hv3 hd0 hu hw hp13 hp8 ho13x, hs13, fastC4_neg_82 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t3 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hs13, S.tr1s hv3 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC4_neg_83 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, S.tr1s hv3 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC4_neg_84 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, hv6x, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, hv6x, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t1 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp7 hp12 ho12p, hw7a, hw12b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hv6x, hw12b, fastC4_neg_67 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t5 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp5 ho12x, hw12a, hw6a, fastC4_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t2 with ho12x | ho12p
                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp12 ho12p, hw5a, hv6x, hw12b, fastC4_neg_68 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hv6x, hw12b, fastC4_neg_69 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t8 with ho12x | ho12p
                                                    · linarith only [hw6a, hw5a, hw3b, hv8x, S.tr2s hv3 hd0 hu hw hp12 hp8 ho12x, hw12a, fastC4_neg_70 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t3 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp3 ho12x, S.tr1s hv3 hd0 hu hw hp8 hp12 ho12p, hw8a, hw3b, fastC4_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp12 ho12p, hw3a, hv6x, hw12b, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t7 with ho11x | ho11p
                                        · linarith only [hv8x, hw8a, hv6x, hw7b, S.tr1s hv1 hd0 hu hw hp11 hp7 ho11x, hw11a, fastC4_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, S.tr2s hv1 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw3b, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hv8x, hw8a, hv6x, hw6a, S.tr2s hv2 hd0 hu hw hp11 hp5 ho11x, hw11a, fastC4_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t2 with ho11x | ho11p
                                          · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp11 ho11p, hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw3b, hw11b, S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, hv5x, hw5a, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t8 with ho11x | ho11p
                                        · linarith only [hv8x, S.tr2s hv3 hd0 hu hw hp11 hp8 ho11x, hw11a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t3 with ho11x | ho11p
                                          · linarith only [hw11a, S.tr1s hv3 hd0 hu hw hp11 hp3 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw11b, S.tr2s hv3 hd0 hu hw hp3 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hv9p, hw6a, hw5a, S.tr1 hv0 hp10 hp0 ho10x, S.tr2 hv0 hp9 hp10 ho10p, fastC4_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr2 hv0 hp0 hp10 ho10p, hw10b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hv6x, hw7b, S.tr1s hv1 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC4_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp7 hp10 ho10p, fastC4_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t5 with ho10x | ho10p
                                  · linarith only [hw2b, hv5x, S.tr2s hv2 hd0 hu hw hp10 hp5 ho10x, hw10a, fastC4_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp5 hp10 ho10p, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, fastC4_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [hw3b, hv8x, S.tr2s hv3 hd0 hu hw hp10 hp8 ho10x, hw10a, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t3 with ho10x | ho10p
                                    · linarith only [hw8a, hw3b, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, S.tr1s hv3 hd0 hu hw hp8 hp10 ho10p, fastC4_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw8a, hw10b, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hv8x, fastC4_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t4 with ho9x | ho9p
                                · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp9 hp7 ho9x, hw9a, hv6x, hw7b, fastC4_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [S.tr2s hv1 hd0 hu hw hp7 hp9 ho9p, hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC4_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t5 with ho9x | ho9p
                            · linarith only [hw6a, S.tr2s hv2 hd0 hu hw hp9 hp5 ho9x, hw9a, hv6x, fastC4_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp5 hp9 ho9p, hw5a, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, hw9b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · linarith only [S.tr2s hv3 hd0 hu hw hp9 hp8 ho9x, hw9a, hw3b, hv8x, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t3 with ho9x | ho9p
                              · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, S.tr1s hv3 hd0 hu hw hp8 hp9 ho9p, hw8a, fastC4_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, hw3a, hw9b, fastC4_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                        · have hv8p := S.tr2s hv3 hd0 hu hw hp3 hp8 ho8p
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + (2 + 0 * c + 3 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl0]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hv6x, S.tr2 hv0 hp9 hp6 ho9x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t0 with ho9x | ho9p
                              · have hv9p := S.tr1 hv0 hp6 hp9 ho9p
                                have hv9x := S.tr1 hv0 hp9 hp0 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + (2 + 1 * c + (-1) * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t6 with ho10x | ho10p
                                  · linarith only [hv6x, S.tr2 hv0 hp10 hp6 ho10x, hw10a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · have hv10p := S.tr1 hv0 hp6 hp10 ho10p
                                      have hv10x := S.tr1 hv0 hp10 hp9 ho10x
                                      obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                      have hl11 : N0 + ((7 / 4) + (1 / 2) * c + (-1) * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl8]
                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hw11a, hv8p, hw3a, hv6x, S.tr2 hv0 hp11 hp6 ho11x, fastC4_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t10 with ho11x | ho11p
                                          · linarith only [hw3a, hv9x, hv10x, S.tr1 hv0 hp11 hp10 ho11x, hw11a, hv8p, fastC4_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t9 with ho11x | ho11p
                                            · linarith only [hv9x, S.tr1 hv0 hp11 hp9 ho11x, S.tr2 hv0 hp10 hp11 ho11p, hw10a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t0 with ho11x | ho11p
                                              · linarith only [S.tr2 hv0 hp9 hp11 ho11p, hw9a, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t4 with ho11x | ho11p
                                                · linarith only [hw4b, S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, fastC4_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · have hv11p := S.tr2 hv0 hp4 hp11 ho11p
                                                  obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                  have hl12 : N0 + ((11 / 4) + (-1 / 2) * c + 1 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl0]
                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                  · rcases le_total t12 t6 with ho12x | ho12p
                                                    · linarith only [S.tr2 hv0 hp12 hp6 ho12x, hw12a, hv6x, fastC4_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t10 with ho12x | ho12p
                                                      · linarith only [hw12a, hv9x, hv10x, S.tr2 hv0 hp12 hp10 ho12x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t9 with ho12x | ho12p
                                                        · linarith only [hw12a, hv9x, S.tr1 hv0 hp12 hp9 ho12x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t0 with ho12x | ho12p
                                                          · linarith only [S.tr1 hv0 hp12 hp0 ho12x, S.tr2 hv0 hp9 hp12 ho12p, hv10x, hw10a, fastC4_neg_99 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t4 with ho12x | ho12p
                                                            · linarith only [hw11b, hv11p, S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw8b, fastC4_neg_100 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t11 with ho12x | ho12p
                                                              · have hv12p := S.tr2 hv0 hp4 hp12 ho12p
                                                                have hv12x := S.tr2 hv0 hp12 hp11 ho12x
                                                                obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                have hl13 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl6]
                                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                · rcases le_total t13 t6 with ho13x | ho13p
                                                                  · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t10 with ho13x | ho13p
                                                                    · linarith only [hv10x, S.tr2 hv0 hp13 hp10 ho13x, S.tr1 hv0 hp6 hp13 ho13p, hw6a, hw5a, hv9x, fastC4_neg_106 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t9 with ho13x | ho13p
                                                                      · linarith only [hv9x, S.tr2 hv0 hp13 hp9 ho13x, S.tr1 hv0 hp10 hp13 ho13p, hw10a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t0 with ho13x | ho13p
                                                                        · linarith only [hw13b, S.tr1 hv0 hp9 hp13 ho13p, hv9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t13 t4 with ho13x | ho13p
                                                                          · linarith only [hw13b, S.tr2 hv0 hp0 hp13 ho13p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t13 t12 with ho13x | ho13p
                                                                            · linarith only [hw13b, S.tr2 hv0 hp4 hp13 ho13p, hv4p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t13 t11 with ho13x | ho13p
                                                                              · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp12 hp13 ho13p, hv12p, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t7 with ho13x | ho13p
                                                                  · have hv13x := S.tr1s hv1 hd0 hu hw hp13 hp7 ho13x
                                                                    obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + ((3 / 4) + (-1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                    have hl14 : N0 + ((5 / 4) + (1 / 2) * c + (-3) * u + 1 * w) ≤ t14 := by linarith only [hw14a, hl6]
                                                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                    · rcases le_total t14 t6 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [S.tr2 hv0 hp14 hp6 ho14x, hw14a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [h01, hv6x, S.tr2 hv0 hp14 hp6 ho14x, hs14, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t10 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [S.tr1 hv0 hp6 hp14 ho14p, hw14b, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, h01, hv9x, hv10x, S.tr2 hv0 hp14 hp10 ho14x, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t9 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv10p, hw14b, S.tr1 hv0 hp10 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t0 with ho14x | ho14p
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hv9p, hw14b, S.tr1 hv0 hp9 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t4 with ho14x | ho14p
                                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t12 with ho14x | ho14p
                                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                  · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_115 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_115 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t11 with ho14x | ho14p
                                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                    · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                    · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_117 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_117 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t13 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, hw14a, hw7b, fastC4_neg_118 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hv7x, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, hs14, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t7 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw13a, hw14b, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, hv7x, S.tr2s hv1 hd0 hu hw hp14 hp7 ho14x, fastC4_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t1 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw13a, hw14b, S.tr1s hv1 hd0 hu hw hp7 hp14 ho14p, hv13x, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv6x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t5 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [hw14a, hw6a, S.tr2s hv2 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hs14, h01, hw2b, hv5x, S.tr2s hv2 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t2 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv2 hd0 hu hw hp5 hp14 ho14p, hw5a, fastC4_neg_121 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv2 hd0 hu hw hp5 hp14 ho14p, hw5a, fastC4_neg_121 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_122 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_122 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t3 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [hv8p, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, hw14a, hw6a, hw5a, hw8b, fastC4_neg_123 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hs14, h01, hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, fastC4_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t8 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw3a, hw8b, S.tr2s hv3 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hw3a, hw8b, S.tr2s hv3 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw8a, hv9x, hv9p, hw14b, S.tr1s hv3 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hw8a, hv9x, hv9p, hw14b, S.tr1s hv3 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t1 with ho13x | ho13p
                                                                    · have hv13p := S.tr2s hv1 hd0 hu hw hp7 hp13 ho13p
                                                                      have hv13x := S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x
                                                                      obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                      have hl14 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t14 := by linarith only [hw14a, hl6]
                                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                      · rcases le_total t14 t6 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [S.tr2 hv0 hp14 hp6 ho14x, hw14a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [h01, hv6x, S.tr2 hv0 hp14 hp6 ho14x, hs14, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t10 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv9x, hv10x, S.tr2 hv0 hp14 hp10 ho14x, S.tr1 hv0 hp6 hp14 ho14p, hw6a, hw5a, fastC4_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hs14, h01, hv9x, hv10x, S.tr2 hv0 hp14 hp10 ho14x, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t9 with ho14x | ho14p
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hw10a, hv9x, S.tr2 hv0 hp14 hp9 ho14x, S.tr1 hv0 hp10 hp14 ho14p, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [h01, hv9x, S.tr2 hv0 hp14 hp9 ho14x, hs14, fastC4_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t0 with ho14x | ho14p
                                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                · linarith only [hv9p, hw14b, S.tr1 hv0 hp9 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t4 with ho14x | ho14p
                                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                  · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t12 with ho14x | ho14p
                                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                    · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t14 t11 with ho14x | ho14p
                                                                                    · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                      · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                      · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t7 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv13p, S.tr2s hv1 hd0 hu hw hp14 hp7 ho14x, hw14a, hw13b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv13x, hv13p, S.tr2s hv1 hd0 hu hw hp14 hp7 ho14x, hs14, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t13 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw7a, hw13b, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, S.tr1s hv1 hd0 hu hw hp7 hp14 ho14p, fastC4_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hs14, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t1 with ho14x | ho14p
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hw7a, hw14b, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, hv13p, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hw7a, hw14b, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, hv13p, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hv6x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, h01, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t5 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw14a, hw6a, S.tr2s hv2 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, h01, hw2b, hv5x, S.tr2s hv2 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t2 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv2 hd0 hu hw hp5 hp14 ho14p, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv2 hd0 hu hw hp5 hp14 ho14p, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv6x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t3 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv8p, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, hw14a, hw6a, hw5a, hw8b, fastC4_neg_81 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, h01, hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp14 hp3 ho14x, fastC4_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t8 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw3a, hw8b, S.tr2s hv3 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw3a, hw8b, S.tr2s hv3 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv3 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw8a, hs14, S.tr1s hv3 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_83 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw8a, hv9x, hv9p, hw14b, S.tr1s hv3 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_125 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, hv6x, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t5 with ho13x | ho13p
                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp13 hp5 ho13x, hw13a, hw6a, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t2 with ho13x | ho13p
                                                                    · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp5 hp13 ho13p, hw5a, hv6x, fastC4_neg_110 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, hv6x, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t3 with ho13x | ho13p
                                                                  · linarith only [hv8p, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, hw13a, hw6a, hw5a, hw8b, fastC4_neg_112 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t8 with ho13x | ho13p
                                                                    · linarith only [hw8b, S.tr2s hv3 hd0 hu hw hp13 hp8 ho13x, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC4_neg_113 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp8 hp13 ho13p, hw8a, hv6x, fastC4_neg_114 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr1 hv0 hp11 hp12 ho12p, hv11p, hv4p, hw12b, fastC4_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp7 ho12x, hw12a, hv6x, hw7b, fastC4_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t1 with ho12x | ho12p
                                                      · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp7 hp12 ho12p, hw7a, hw6a, hw5a, h10, fastC4_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw12b, fastC4_neg_102 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t5 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp5 ho12x, hw12a, hv6x, hw6a, fastC4_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t2 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv2 hd0 hu hw hp5 hp12 ho12p, hw5a, hw2b, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hw12b, fastC4_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t3 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, hw8b, hv8p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t8 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp8 ho12x, S.tr1s hv3 hd0 hu hw hp3 hp12 ho12p, hw3a, hw8b, fastC4_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp12 ho12p, hv8p, hw3a, hw12b, fastC4_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t7 with ho11x | ho11p
                                        · linarith only [hw7b, S.tr1s hv1 hd0 hu hw hp11 hp7 ho11x, hw11a, hw8a, hv9x, hv9p, fastC4_neg_93 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, S.tr2s hv1 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_94 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw8b, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hw5b, S.tr2s hv2 hd0 hu hw hp11 hp5 ho11x, hw11a, hv8p, hw3a, fastC4_neg_96 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t2 with ho11x | ho11p
                                          · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp11 ho11p, hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw2a, hw8b, hw11b, S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [hv8p, S.tr2s hv3 hd0 hu hw hp11 hp3 ho11x, hw11a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t8 with ho11x | ho11p
                                          · linarith only [hw11a, S.tr2s hv3 hd0 hu hw hp11 hp8 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw11b, S.tr1s hv3 hd0 hu hw hp8 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hv9p, hw6a, hw5a, S.tr1 hv0 hp10 hp0 ho10x, S.tr2 hv0 hp9 hp10 ho10p, fastC4_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr2 hv0 hp0 hp10 ho10p, hw10b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hv6x, hw7b, S.tr1s hv1 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC4_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp7 hp10 ho10p, fastC4_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t5 with ho10x | ho10p
                                  · linarith only [hw2b, hv5x, S.tr2s hv2 hd0 hu hw hp10 hp5 ho10x, hw10a, fastC4_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp5 hp10 ho10p, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, fastC4_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · linarith only [hw8b, hv8p, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, hw10a, fastC4_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t8 with ho10x | ho10p
                                    · linarith only [hw3a, hw8b, S.tr2s hv3 hd0 hu hw hp10 hp8 ho10x, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, fastC4_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw3a, hw10b, S.tr1s hv3 hd0 hu hw hp8 hp10 ho10p, hv8p, fastC4_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t4 with ho9x | ho9p
                                · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp9 hp7 ho9x, hw9a, hv6x, hw7b, fastC4_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, S.tr2s hv1 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC4_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t5 with ho9x | ho9p
                            · linarith only [hw6a, S.tr2s hv2 hd0 hu hw hp9 hp5 ho9x, hw9a, hv6x, fastC4_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp5 hp9 ho9p, hw5a, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, hw9b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · linarith only [S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hw9a, hw8b, hv8p, fastC4_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t8 with ho9x | ho9p
                              · linarith only [S.tr2s hv3 hd0 hu hw hp9 hp8 ho9x, hw9a, hw8b, fastC4_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp9 ho9p, hw8a, hw9b, fastC4_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [h01, hv6x, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, fastC4_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp5 ho7x, hw7a, hw6a, fastC4_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp7 ho7p, hw5a, hw2b, S.tr2s hv2 hd0 hu hw hp7 hp2 ho7x, fastC4_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw2a, hv6x, hw7b, S.tr1s hv2 hd0 hu hw hp2 hp7 ho7p, fastC4_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw7a, hw6a, hw5a, hw3b, S.tr2s hv3 hd0 hu hw hp7 hp3 ho7x, fastC4_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hv6x, hw7b, S.tr1s hv3 hd0 hu hw hp3 hp7 ho7p, fastC4_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t4 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [hw6b, S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw2b, hv5x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, fastC4_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw6b, S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw2b, hv5x, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp5 ho6x, hw6a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t2 with ho6x | ho6p
                  · linarith only [S.tr2s hv2 hd0 hu hw hp5 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv2 hd0 hu hw hp2 hp6 ho6p, hv5x, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [hw5a, hw3b, S.tr1s hv3 hd0 hu hw hp6 hp3 ho6x, hw6a, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw6b, S.tr2s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, hw2b, hv5x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
            · have hv5p := S.tr1s hv2 hd0 hu hw hp2 hp5 ho5p
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t6 := by linarith only [hw6a, hl5]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · linarith only [hv5p, hw2a, S.tr1 hv0 hp6 hp0 ho6x, hw6a, fastC4_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t4 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                  · have hv6p := S.tr2 hv0 hp4 hp6 ho6p
                    obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                    have hl7 : N0 + ((1 / 2) + 2 * c + 0 * u + 1 * w) ≤ t7 := by linarith only [hw7a, hl6]
                    rcases hall i with hi | hi | hi | hi <;> subst hi
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw7a, hv6p, hv4p, S.tr1 hv0 hp7 hp0 ho7x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [S.tr1 hv0 hp7 hp4 ho7x, hw7a, hv6p, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t7 t6 with ho7x | ho7p
                          · linarith only [hw7a, S.tr2 hv0 hp7 hp6 ho7x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw7b, S.tr1 hv0 hp6 hp7 ho7p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t1 with ho7x | ho7p
                      · linarith only [hv4p, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, hv6p, fastC4_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw6b, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, hw5b, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [hv5p, S.tr2s hv2 hd0 hu hw hp7 hp2 ho7x, hw7a, hv6p, hv4p, hw5b, fastC4_neg_129 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t5 with ho7x | ho7p
                        · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp7 ho7p, hw2a, hw5b, S.tr2s hv2 hd0 hu hw hp7 hp5 ho7x, fastC4_neg_130 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw7b, S.tr1s hv2 hd0 hu hw hp5 hp7 ho7p, hw6b, fastC4_neg_131 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t3 with ho7x | ho7p
                      · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, hv6p, hv4p, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                      · have hv7p := S.tr1s hv3 hd0 hu hw hp3 hp7 ho7p
                        obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                        have hl8 : N0 + (2 + 1 * c + 1 * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl0]
                        rcases hall i with hi | hi | hi | hi <;> subst hi
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr1 hv0 hp8 hp0 ho8x, hw8a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [hw5b, hw6b, hv6p, S.tr1 hv0 hp8 hp4 ho8x, S.tr2 hv0 hp0 hp8 ho8p, fastC4_neg_132 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t6 with ho8x | ho8p
                              · linarith only [hv4p, hw8b, S.tr2 hv0 hp4 hp8 ho8p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1 hv0 hp6 hp8 ho8p, hv6p, hv4p, hw8b, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [hw8a, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [h01, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, hw8a, hw5b, hv5p, fastC4_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t5 with ho8x | ho8p
                            · linarith only [S.tr2s hv2 hd0 hu hw hp8 hp5 ho8x, S.tr1s hv2 hd0 hu hw hp2 hp8 ho8p, hw2a, hw5b, fastC4_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp8 ho8p, hv5p, hw2a, hw8b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t3 with ho8x | ho8p
                          · have hv8x := S.tr1s hv3 hd0 hu hw hp8 hp3 ho8x
                            obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 2 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                            have hl9 : N0 + ((11 / 4) + (-1 / 2) * c + 2 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl0]
                            rcases hall i with hi | hi | hi | hi <;> subst hi
                            · rcases le_total t9 t0 with ho9x | ho9p
                              · linarith only [hw9a, S.tr1 hv0 hp9 hp0 ho9x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t4 with ho9x | ho9p
                                · linarith only [hw5b, hw6b, hv6p, S.tr1 hv0 hp9 hp4 ho9x, S.tr2 hv0 hp0 hp9 ho9p, fastC4_neg_138 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t6 with ho9x | ho9p
                                  · have hv9p := S.tr2 hv0 hp4 hp9 ho9p
                                    have hv9x := S.tr2 hv0 hp9 hp6 ho9x
                                    obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl10 : N0 + (2 + 1 * c + (-1) * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · have hv10x := S.tr1 hv0 hp10 hp0 ho10x
                                        obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                        have hl11 : N0 + (1 + 2 * c + 0 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl3]
                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                        · rcases le_total t11 t10 with ho11x | ho11p
                                          · linarith only [S.tr1 hv0 hp11 hp10 ho11x, hw11a, hv8x, hw8a, hv10x, fastC4_neg_154 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t0 with ho11x | ho11p
                                            · linarith only [S.tr2 hv0 hp10 hp11 ho11p, hw10a, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t4 with ho11x | ho11p
                                              · linarith only [hv6p, S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, hw5b, hw6b, fastC4_neg_132 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t9 with ho11x | ho11p
                                                · linarith only [S.tr2 hv0 hp4 hp11 ho11p, hv4p, hw5b, hw6b, hv9x, S.tr1 hv0 hp11 hp9 ho11x, fastC4_neg_155 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t11 t6 with ho11x | ho11p
                                                  · have hv11p := S.tr2 hv0 hp9 hp11 ho11p
                                                    have hv11x := S.tr2 hv0 hp11 hp6 ho11x
                                                    obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                    have hl12 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl6]
                                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                                    · rcases le_total t12 t10 with ho12x | ho12p
                                                      · linarith only [hv4p, hv10x, S.tr2 hv0 hp12 hp10 ho12x, hw12a, hv6p, fastC4_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t0 with ho12x | ho12p
                                                        · linarith only [hv6p, hv4p, S.tr1 hv0 hp12 hp0 ho12x, hw12a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t4 with ho12x | ho12p
                                                          · linarith only [hw12a, hv6p, S.tr2 hv0 hp12 hp4 ho12x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t9 with ho12x | ho12p
                                                            · linarith only [S.tr2 hv0 hp12 hp9 ho12x, hw12a, hv9x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t11 with ho12x | ho12p
                                                              · linarith only [S.tr2 hv0 hp12 hp11 ho12x, hw12a, hv11x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t12 t6 with ho12x | ho12p
                                                                · linarith only [S.tr2 hv0 hp12 hp6 ho12x, hw12a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [S.tr1 hv0 hp6 hp12 ho12p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t1 with ho12x | ho12p
                                                      · linarith only [hv4p, h10, S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, hw12a, hv6p, fastC4_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · have hv12p := S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p
                                                        obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl13 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl6]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t13 t10 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv6p, hv4p, hv10x, S.tr2 hv0 hp13 hp10 ho13x, hw13a, fastC4_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv6p, hv4p, hv10x, S.tr2 hv0 hp13 hp10 ho13x, hw13a, fastC4_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t0 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hv4p, hs13, hw13a, hv6p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv4p, S.tr2 hv0 hp13 hp0 ho13x, hw13a, hv6p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t4 with ho13x | ho13p
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hv6p, S.tr2 hv0 hp13 hp4 ho13x, hw13a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv6p, S.tr2 hv0 hp13 hp4 ho13x, hw13a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t9 with ho13x | ho13p
                                                                · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                  · linarith only [hs13, S.tr1 hv0 hp4 hp13 ho13p, hv4p, fastC4_neg_170 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [S.tr2 hv0 hp13 hp9 ho13x, hw13a, hv9x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t11 with ho13x | ho13p
                                                                  · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                    · linarith only [hs13, S.tr1 hv0 hp9 hp13 ho13p, hv9p, hv4p, fastC4_neg_171 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [S.tr2 hv0 hp13 hp11 ho13x, hw13a, hv11x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t6 with ho13x | ho13p
                                                                    · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                      · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                      · linarith only [hs13, S.tr1 hv0 hp6 hp13 ho13p, hv6p, hv4p, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw13b, S.tr1 hv0 hp6 hp13 ho13p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t1 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv4p, hs13, hw13a, hv6p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [S.tr2s hv1 hd0 hu hw hp13 hp1 ho13x, hw13a, hw12b, hv12p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t12 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, hw13a, hv6p, hv4p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr2s hv1 hd0 hu hw hp13 hp12 ho13x, hw13a, hw12b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, S.tr1s hv1 hd0 hu hw hp12 hp13 ho13p, hv12p, h01, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp13 ho13p, hv12p, h01, hw5b, hw6b, hw13b, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t2 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv5p, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, hw13a, hv6p, hv4p, hw5b, fastC4_neg_172 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [h01, hw5b, hv5p, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, hs13, fastC4_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t5 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hw5b, S.tr2s hv2 hd0 hu hw hp13 hp5 ho13x, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw5b, S.tr2s hv2 hd0 hu hw hp13 hp5 ho13x, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, S.tr1s hv2 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC4_neg_175 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp5 hp13 ho13p, hw6b, fastC4_neg_176 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t8 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv7p, hv8x, S.tr2s hv3 hd0 hu hw hp13 hp8 ho13x, hw13a, hw7b, fastC4_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv7p, hv8x, S.tr2s hv3 hd0 hu hw hp13 hp8 ho13x, hw13a, hw7b, fastC4_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t3 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, S.tr1s hv3 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC4_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv7p, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, hw13a, hw7b, fastC4_neg_179 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t7 with ho13x | ho13p
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp13 hp7 ho13x, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, hw5b, hw6b, fastC4_neg_180 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp13 hp7 ho13x, hw13a, fastC4_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hv8x, hw8a, hs13, S.tr1s hv3 hd0 hu hw hp7 hp13 ho13p, hv7p, fastC4_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv7p, hv8x, hw8a, hw5b, hw6b, hw13b, S.tr1s hv3 hd0 hu hw hp7 hp13 ho13p, fastC4_neg_181 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t2 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, hw12a, hv6p, hv4p, hw5b, hv5p, fastC4_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t5 with ho12x | ho12p
                                                        · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp5 ho12x, S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hw5b, fastC4_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp12 ho12p, hw6b, hw12b, fastC4_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t8 with ho12x | ho12p
                                                      · linarith only [hv7p, hv8x, S.tr2s hv3 hd0 hu hw hp12 hp8 ho12x, hw12a, hw7b, fastC4_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t3 with ho12x | ho12p
                                                        · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, hw7b, hv7p, fastC4_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t7 with ho12x | ho12p
                                                          · linarith only [hv8x, hw8a, hw5b, hw6b, hw7b, S.tr2s hv3 hd0 hu hw hp12 hp7 ho12x, S.tr1s hv3 hd0 hu hw hp3 hp12 ho12p, fastC4_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv8x, hw8a, hw5b, hw6b, hw12b, S.tr1s hv3 hd0 hu hw hp7 hp12 ho12p, hv7p, fastC4_neg_136 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [hw7b, hv7p, hw11b, S.tr1 hv0 hp6 hp11 ho11p, fastC4_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, hw11a, hv8x, hw8a, fastC4_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw6b, hw7b, hv7p, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, h01, hw5b, fastC4_neg_158 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t2 with ho11x | ho11p
                                          · linarith only [hv8x, hw8a, hw5b, hv5p, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, hw11a, fastC4_neg_159 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t5 with ho11x | ho11p
                                            · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, hw2a, hw5b, S.tr2s hv2 hd0 hu hw hp11 hp5 ho11x, fastC4_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hw11b, S.tr1s hv2 hd0 hu hw hp5 hp11 ho11p, hw6b, hw7b, hv7p, fastC4_neg_160 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t8 with ho11x | ho11p
                                          · linarith only [hv8x, S.tr2s hv3 hd0 hu hw hp11 hp8 ho11x, hw11a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t3 with ho11x | ho11p
                                            · linarith only [hw11a, S.tr1s hv3 hd0 hu hw hp11 hp3 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t7 with ho11x | ho11p
                                              · linarith only [hw8a, hw5b, hw6b, hw7b, S.tr1s hv3 hd0 hu hw hp11 hp7 ho11x, S.tr2s hv3 hd0 hu hw hp3 hp11 ho11p, hv8x, fastC4_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hv7p, hw11b, S.tr2s hv3 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_161 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp4 ho10x, S.tr2 hv0 hp0 hp10 ho10p, hw5b, hw6b, hv6p, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t9 with ho10x | ho10p
                                          · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t6 with ho10x | ho10p
                                            · linarith only [hw10b, S.tr2 hv0 hp9 hp10 ho10p, hv9p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hv4p, hw10b, S.tr1 hv0 hp6 hp10 ho10p, hv6p, fastC4_neg_147 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, hw10a, fastC4_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t2 with ho10x | ho10p
                                      · linarith only [hw5b, hv5p, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, hw10a, fastC4_neg_149 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t5 with ho10x | ho10p
                                        · linarith only [hw2a, hw5b, S.tr2s hv2 hd0 hu hw hp10 hp5 ho10x, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, fastC4_neg_150 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw10b, S.tr1s hv2 hd0 hu hw hp5 hp10 ho10p, hv5p, fastC4_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t8 with ho10x | ho10p
                                      · linarith only [hw7b, hv7p, hv8x, S.tr2s hv3 hd0 hu hw hp10 hp8 ho10x, hw10a, hw5b, hw6b, fastC4_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t3 with ho10x | ho10p
                                        · linarith only [hw6b, hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, S.tr1s hv3 hd0 hu hw hp8 hp10 ho10p, hw8a, hw5b, fastC4_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t7 with ho10x | ho10p
                                          · linarith only [hw10b, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hv8x, hw8a, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp10 ho10p, hv7p, hv8x, hw8a, hw10b, fastC4_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hw9b, S.tr1 hv0 hp6 hp9 ho9p, hv6p, hv4p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [hw9a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC4_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC4_neg_140 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hv5p, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, hw9a, hw5b, fastC4_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t5 with ho9x | ho9p
                                · linarith only [hw5b, S.tr2s hv2 hd0 hu hw hp9 hp5 ho9x, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC4_neg_142 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr1s hv2 hd0 hu hw hp5 hp9 ho9p, hw5a, hw9b, fastC4_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t8 with ho9x | ho9p
                              · linarith only [hv8x, S.tr2s hv3 hd0 hu hw hp9 hp8 ho9x, hw9a, hw5b, hw6b, hw7b, hv7p, fastC4_neg_144 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t3 with ho9x | ho9p
                                · linarith only [hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, S.tr1s hv3 hd0 hu hw hp8 hp9 ho9p, hw8a, hw5b, hw6b, fastC4_neg_145 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t7 with ho9x | ho9p
                                  · linarith only [hw9b, S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, hv8x, hw8a, fastC4_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv7p, hv8x, hw8a, hw9b, S.tr2s hv3 hd0 hu hw hp7 hp9 ho9p, fastC4_neg_146 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t7 with ho8x | ho8p
                            · linarith only [hw6b, hw7b, S.tr1s hv3 hd0 hu hw hp8 hp7 ho8x, S.tr2s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, hw5b, fastC4_neg_136 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp8 ho8p, hv7p, hw3a, hw8b, fastC4_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [h10, S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, hv5p, hw2a, fastC4_neg_126 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw5b, hw6b, S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · linarith only [S.tr2s hv2 hd0 hu hw hp6 hp2 ho6x, hw6a, hv5p, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t5 with ho6x | ho6p
                  · linarith only [S.tr1s hv2 hd0 hu hw hp6 hp5 ho6x, hw6a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv2 hd0 hu hw hp5 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [hw3b, S.tr1s hv3 hd0 hu hw hp6 hp3 ho6x, hw6a, hv5p, hw2a, fastC4_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw5b, hw6b, S.tr2s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw3b, S.tr1s hv3 hd0 hu hw hp5 hp3 ho5x, hw5a, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw3a, hw5b, S.tr2s hv3 hd0 hu hw hp3 hp5 ho5p, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · have hv4x := S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t1 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl1, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + (2 + 1 * c + 0 * u + 1 * w) ≤ t5 := by linarith only [hw5a, hl1]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · linarith only [S.tr1 hv0 hp5 hp0 ho5x, hw5a, hv4x, hw4a, fastC4_neg_182 hc0 hc1 hd0 hdm hd1 hu hw]
            · have hv5p := S.tr2 hv0 hp0 hp5 ho5p
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + (2 + 0 * c + 0 * u + 1 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · have hv6x := S.tr2 hv0 hp6 hp0 ho6x
                    obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                    have hl7 : N0 + ((5 / 2) + 0 * c + 0 * u + 1 * w) ≤ t7 := by linarith only [hw7a, hl0]
                    rcases hall i with hi | hi | hi | hi <;> subst hi
                    · rcases le_total t7 t6 with ho7x | ho7p
                      · linarith only [hw6b, S.tr1 hv0 hp7 hp6 ho7x, hw7a, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t0 with ho7x | ho7p
                        · linarith only [hw6a, S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp6 hp7 ho7p, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t7 t5 with ho7x | ho7p
                          · linarith only [hw7b, S.tr2 hv0 hp0 hp7 ho7p, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw7b, S.tr2 hv0 hp5 hp7 ho7p, hv5p, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t4 with ho7x | ho7p
                      · linarith only [h10, hv4x, S.tr1s hv1 hd0 hu hw hp7 hp4 ho7x, hw7a, fastC4_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t1 with ho7x | ho7p
                        · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp7 ho7p, hw4a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, fastC4_neg_189 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · have hv7x := S.tr2s hv2 hd0 hu hw hp7 hp2 ho7x
                        obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                        have hl8 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl7]
                        rcases hall i with hi | hi | hi | hi <;> subst hi
                        · rcases le_total t8 t6 with ho8x | ho8p
                          · have hv8x := S.tr1 hv0 hp8 hp6 ho8x
                            obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                            have hl9 : N0 + ((1 / 2) + 2 * c + 2 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl8]
                            rcases hall i with hi | hi | hi | hi <;> subst hi
                            · rcases le_total t9 t8 with ho9x | ho9p
                              · linarith only [hw9a, S.tr2 hv0 hp9 hp8 ho9x, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t6 with ho9x | ho9p
                                · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t0 with ho9x | ho9p
                                  · linarith only [S.tr2 hv0 hp6 hp9 ho9p, hv8x, hw9b, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t5 with ho9x | ho9p
                                    · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hw6b, hv8x, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv5p, hw6b, hv8x, hw9b, S.tr2 hv0 hp5 hp9 ho9p, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t4 with ho9x | ho9p
                              · have hv9x := S.tr2s hv1 hd0 hu hw hp9 hp4 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + ((1 / 2) + 2 * c + 0 * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl8]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [S.tr2 hv0 hp10 hp8 ho10x, hw10a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t6 with ho10x | ho10p
                                    · linarith only [S.tr1 hv0 hp8 hp10 ho10p, hw10b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hw10b, S.tr2 hv0 hp6 hp10 ho10p, hv8x, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t5 with ho10x | ho10p
                                        · linarith only [hv8x, hw10b, S.tr2 hv0 hp0 hp10 ho10p, hw6b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [S.tr2 hv0 hp5 hp10 ho10p, hv5p, hw6b, hv8x, hw10b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t9 with ho10x | ho10p
                                  · linarith only [hv9x, S.tr1s hv1 hd0 hu hw hp10 hp9 ho10x, hw10a, hw8a, hw7a, h10, hv4x, fastC4_neg_193 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t4 with ho10x | ho10p
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp9 hp10 ho10p, hw9a, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp10 ho10p, hw4a, hw6b, hv8x, hw10b, fastC4_neg_194 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, hw6b, hv8x, hw10b, fastC4_neg_67 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hw8a, S.tr2s hv2 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC4_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw7a, hw2b, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv2 hd0 hu hw hp7 hp10 ho10p, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, hw2a, hw6b, hv8x, hw10b, fastC4_neg_69 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · have hv10x := S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + (2 + 1 * c + 1 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [hw11a, hw6b, hv8x, S.tr2 hv0 hp11 hp8 ho11x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hw11a, hw6b, S.tr1 hv0 hp11 hp6 ho11x, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t0 with ho11x | ho11p
                                          · linarith only [hw7a, S.tr1 hv0 hp11 hp0 ho11x, S.tr2 hv0 hp6 hp11 ho11p, hv8x, hw8a, fastC4_neg_196 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t5 with ho11x | ho11p
                                            · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hw11b, S.tr2 hv0 hp5 hp11 ho11p, hw5a, hv4x, hw4a, fastC4_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t9 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp9 ho11x, hw11a, h10, hv4x, hv9x, fastC4_neg_197 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t4 with ho11x | ho11p
                                        · linarith only [h10, hv4x, S.tr1s hv1 hd0 hu hw hp11 hp4 ho11x, hw11a, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp11 ho11p, hw4a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC4_neg_198 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hw8a, S.tr2s hv2 hd0 hu hw hp11 hp7 ho11x, hw11a, hw6b, hv8x, fastC4_neg_199 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp11 ho11p, hw7a, hw2b, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv7x, hw7a, hw11b, S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, fastC4_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t10 with ho11x | ho11p
                                      · linarith only [hw11a, hw3b, hv10x, S.tr1s hv3 hd0 hu hw hp11 hp10 ho11x, fastC4_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [hw3b, S.tr1s hv3 hd0 hu hw hp11 hp3 ho11x, S.tr2s hv3 hd0 hu hw hp10 hp11 ho11p, hw10a, hw8a, hw7a, fastC4_neg_70 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · have hv11p := S.tr2s hv3 hd0 hu hw hp3 hp11 ho11p
                                          obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                          have hl12 : N0 + (2 + 0 * c + 3 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl0]
                                          rcases hall i with hi | hi | hi | hi <;> subst hi
                                          · rcases le_total t12 t8 with ho12x | ho12p
                                            · linarith only [hw12a, hw6b, hv8x, S.tr2 hv0 hp12 hp8 ho12x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t6 with ho12x | ho12p
                                              · have hv12p := S.tr1 hv0 hp8 hp12 ho12p
                                                have hv12x := S.tr1 hv0 hp12 hp6 ho12x
                                                obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                have hl13 : N0 + ((11 / 4) + (-1 / 2) * c + 1 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl0]
                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                · rcases le_total t13 t8 with ho13x | ho13p
                                                  · linarith only [hv8x, S.tr2 hv0 hp13 hp8 ho13x, hw13a, hw6b, fastC4_neg_206 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t12 with ho13x | ho13p
                                                    · linarith only [hv12x, S.tr1 hv0 hp13 hp12 ho13x, hw13a, hw6b, fastC4_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t13 t6 with ho13x | ho13p
                                                      · linarith only [hw6b, S.tr1 hv0 hp13 hp6 ho13x, S.tr2 hv0 hp12 hp13 ho13p, hv12p, hw8a, hw7a, fastC4_neg_207 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t0 with ho13x | ho13p
                                                        · linarith only [hv8x, hw8a, hw7a, S.tr1 hv0 hp13 hp0 ho13x, S.tr2 hv0 hp6 hp13 ho13p, fastC4_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t5 with ho13x | ho13p
                                                          · have hv13p := S.tr2 hv0 hp0 hp13 ho13p
                                                            have hv13x := S.tr1 hv0 hp13 hp5 ho13x
                                                            obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl14 : N0 + (1 + 2 * c + 0 * u + 1 * w) ≤ t14 := by linarith only [hw14a, hl3]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t14 t8 with ho14x | ho14p
                                                              · linarith only [hw10a, S.tr2 hv0 hp14 hp8 ho14x, hw14a, hv10x, fastC4_neg_213 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t12 with ho14x | ho14p
                                                                · have hv14p := S.tr1 hv0 hp8 hp14 ho14p
                                                                  have hv14x := S.tr1 hv0 hp14 hp12 ho14x
                                                                  obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t11 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl11, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                  have hl15 : N0 + (1 + 2 * c + 1 * u + 1 * w) ≤ t15 := by linarith only [hw15a, hl11]
                                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                  · rcases le_total t15 t8 with ho15x | ho15p
                                                                    · linarith only [hw3a, hw6b, hv8x, S.tr2 hv0 hp15 hp8 ho15x, hw15a, hv11p, fastC4_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t14 with ho15x | ho15p
                                                                      · linarith only [hw15a, hv11p, hw3a, hw6b, hv12x, hv14x, S.tr2 hv0 hp15 hp14 ho15x, fastC4_neg_221 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t12 with ho15x | ho15p
                                                                        · linarith only [hv10x, hw10a, hw8a, hw7a, hw6b, hv12x, S.tr1 hv0 hp15 hp12 ho15x, hw15a, hv11p, fastC4_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t6 with ho15x | ho15p
                                                                          · linarith only [hw8a, hw7a, hw6b, S.tr1 hv0 hp15 hp6 ho15x, S.tr2 hv0 hp12 hp15 ho15p, hv12p, fastC4_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t0 with ho15x | ho15p
                                                                            · linarith only [S.tr1 hv0 hp15 hp0 ho15x, S.tr2 hv0 hp6 hp15 ho15p, hv8x, hw8a, hw7a, fastC4_neg_224 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t13 with ho15x | ho15p
                                                                              · linarith only [S.tr2 hv0 hp0 hp15 ho15p, hw13b, S.tr1 hv0 hp15 hp13 ho15x, fastC4_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t5 with ho15x | ho15p
                                                                                · have hv15p := S.tr2 hv0 hp13 hp15 ho15p
                                                                                  have hv15x := S.tr1 hv0 hp15 hp5 ho15x
                                                                                  obtain ⟨i, t16, ⟨hw16a, hw16b⟩, hp16⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                                  have hl16 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t16 := by linarith only [hw16a, hl8]
                                                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                                  · rcases le_total t16 t8 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [S.tr2 hv0 hp16 hp8 ho16x, hw16a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv8x, S.tr2 hv0 hp16 hp8 ho16x, hs16, h01, hw6b, fastC4_neg_229 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t14 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw8a, hw7a, hw12b, hv14x, S.tr2 hv0 hp16 hp14 ho16x, S.tr1 hv0 hp8 hp16 ho16p, fastC4_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv12x, hv14x, S.tr2 hv0 hp16 hp14 ho16x, hs16, hv4x, hw4a, hw6b, fastC4_neg_230 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t12 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hw6b, hv12x, S.tr2 hv0 hp16 hp12 ho16x, S.tr1 hv0 hp14 hp16 ho16p, hv14p, hw8a, hw7a, fastC4_neg_231 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv4x, hw4a, hw6b, hv12x, S.tr2 hv0 hp16 hp12 ho16x, hs16, fastC4_neg_232 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t16 t6 with ho16x | ho16p
                                                                                          · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                            · linarith only [hw16b, S.tr1 hv0 hp12 hp16 ho16p, hv12p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hw4a, hw6b, hv8x, hw16b, hs16, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t16 t0 with ho16x | ho16p
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [hw16b, S.tr2 hv0 hp6 hp16 ho16p, hv8x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hw16b, S.tr2 hv0 hp6 hp16 ho16p, hv8x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t16 t13 with ho16x | ho16p
                                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                · linarith only [S.tr2 hv0 hp0 hp16 ho16p, hw6b, hv8x, hw16b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hs16, hw5b, hv13x, fastC4_neg_233 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases le_total t16 t15 with ho16x | ho16p
                                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                  · linarith only [hs16, S.tr1 hv0 hp13 hp16 ho16p, hv13p, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                  · linarith only [S.tr2 hv0 hp16 hp15 ho16x, hs16, hw5b, hv15x, fastC4_neg_234 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · rcases le_total t16 t5 with ho16x | ho16p
                                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                    · linarith only [S.tr1 hv0 hp15 hp16 ho16p, hv15p, hv13p, hs16, fastC4_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                    · linarith only [hv13p, hw6b, hv8x, hw16b, S.tr1 hv0 hp15 hp16 ho16p, hv15p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                    · linarith only [S.tr1 hv0 hp5 hp16 ho16p, hv13x, hv13p, hs16, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                    · linarith only [hw4a, hw6b, hv8x, hw16b, hs16, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t9 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · have hv16x := S.tr2s hv1 hd0 hu hw hp16 hp9 ho16x
                                                                                        obtain ⟨i, t17, ⟨hw17a, hw17b⟩, hp17⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                                        have hl17 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t17 := by linarith only [hw17a, hl8]
                                                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                                        · rcases le_total t17 t8 with ho17x | ho17p
                                                                                          · linarith only [hw17a, S.tr2 hv0 hp17 hp8 ho17x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t14 with ho17x | ho17p
                                                                                            · linarith only [hw6b, hv12x, hv14x, S.tr2 hv0 hp17 hp14 ho17x, S.tr1 hv0 hp8 hp17 ho17p, hw8a, hw7a, fastC4_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t17 t12 with ho17x | ho17p
                                                                                              · linarith only [hv14p, hw17b, S.tr1 hv0 hp14 hp17 ho17p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases le_total t17 t6 with ho17x | ho17p
                                                                                                · linarith only [hv12p, hw17b, S.tr1 hv0 hp12 hp17 ho17p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · rcases le_total t17 t0 with ho17x | ho17p
                                                                                                  · linarith only [hv8x, hw17b, S.tr2 hv0 hp6 hp17 ho17p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                  · rcases le_total t17 t13 with ho17x | ho17p
                                                                                                    · linarith only [hw17b, S.tr2 hv0 hp0 hp17 ho17p, hw6b, hv8x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                    · rcases le_total t17 t15 with ho17x | ho17p
                                                                                                      · linarith only [hv8x, hw17b, S.tr1 hv0 hp13 hp17 ho17p, hv13p, hw6b, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                      · rcases le_total t17 t5 with ho17x | ho17p
                                                                                                        · linarith only [hv15p, hv13p, hw6b, hv8x, hw17b, S.tr1 hv0 hp15 hp17 ho17p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                        · linarith only [hv13x, hv13p, hw6b, hv8x, hw17b, S.tr2 hv0 hp5 hp17 ho17p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t17 t16 with ho17x | ho17p
                                                                                          · linarith only [S.tr1s hv1 hd0 hu hw hp17 hp16 ho17x, hw17a, hw9b, hv16x, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t9 with ho17x | ho17p
                                                                                            · linarith only [hw9b, S.tr1s hv1 hd0 hu hw hp17 hp9 ho17x, S.tr2s hv1 hd0 hu hw hp16 hp17 ho17p, hw16a, fastC4_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t17 t4 with ho17x | ho17p
                                                                                              · linarith only [hw17b, S.tr2s hv1 hd0 hu hw hp9 hp17 ho17p, hv16x, hw16a, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases le_total t17 t1 with ho17x | ho17p
                                                                                                · linarith only [hw16a, hw17b, S.tr2s hv1 hd0 hu hw hp4 hp17 ho17p, hv9x, hv16x, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [hv8x, hw17b, S.tr2s hv1 hd0 hu hw hp1 hp17 ho17p, h01, hw6b, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t17 t7 with ho17x | ho17p
                                                                                          · linarith only [hw8a, S.tr2s hv2 hd0 hu hw hp17 hp7 ho17x, hw17a, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t2 with ho17x | ho17p
                                                                                            · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp17 hp2 ho17x, S.tr1s hv2 hd0 hu hw hp7 hp17 ho17p, hw7a, fastC4_neg_237 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv8x, hw17b, S.tr1s hv2 hd0 hu hw hp2 hp17 ho17p, hw2a, hw6b, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t17 t10 with ho17x | ho17p
                                                                                          · linarith only [hw17a, hw8a, hw7a, hw6b, hv12x, hv14x, hw14a, hv10x, S.tr2s hv3 hd0 hu hw hp17 hp10 ho17x, fastC4_neg_238 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t3 with ho17x | ho17p
                                                                                            · linarith only [hw7a, hw11b, hv11p, S.tr2s hv3 hd0 hu hw hp17 hp3 ho17x, S.tr1s hv3 hd0 hu hw hp10 hp17 ho17p, hw10a, hw8a, fastC4_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t17 t11 with ho17x | ho17p
                                                                                              · linarith only [hw11b, S.tr2s hv3 hd0 hu hw hp17 hp11 ho17x, S.tr1s hv3 hd0 hu hw hp3 hp17 ho17p, hw3a, fastC4_neg_239 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hv14p, hw17b, S.tr1s hv3 hd0 hu hw hp11 hp17 ho17p, hv11p, hw14b, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp9 ho16x, hs16, hv4x, hv9x, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t4 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp16 hp4 ho16x, S.tr1s hv1 hd0 hu hw hp9 hp16 ho16p, hw9a, hw8a, hw7a, h10, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp16 hp4 ho16x, hs16, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t1 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hw16b, S.tr1s hv1 hd0 hu hw hp4 hp16 ho16p, hw4a, hw6b, hv8x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw16b, S.tr1s hv1 hd0 hu hw hp4 hp16 ho16p, hw4a, hw6b, hv8x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hw4a, hw6b, hv8x, hw16b, S.tr2s hv1 hd0 hu hw hp1 hp16 ho16p, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw4a, hw6b, hv8x, hw16b, hs16, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t7 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hw8a, S.tr2s hv2 hd0 hu hw hp16 hp7 ho16x, hw16a, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv7x, S.tr2s hv2 hd0 hu hw hp16 hp7 ho16x, hs16, h01, hw2b, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t2 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp2 ho16x, S.tr1s hv2 hd0 hu hw hp7 hp16 ho16p, hw7a, hw2b, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp2 ho16x, S.tr1s hv2 hd0 hu hw hp7 hp16 ho16p, hw7a, hw2b, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw16b, S.tr1s hv2 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, hv8x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hw16b, S.tr1s hv2 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, hv8x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t10 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hw10b, S.tr2s hv3 hd0 hu hw hp16 hp10 ho16x, hw16a, fastC4_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [h01, hw11b, hv11p, hv10x, S.tr2s hv3 hd0 hu hw hp16 hp10 ho16x, hs16, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t3 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw11b, hv11p, S.tr2s hv3 hd0 hu hw hp16 hp3 ho16x, S.tr1s hv3 hd0 hu hw hp10 hp16 ho16p, hw10a, hw8a, hw7a, fastC4_neg_235 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv11p, S.tr2s hv3 hd0 hu hw hp16 hp3 ho16x, hs16, h01, hw11b, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t11 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp11 ho16x, S.tr1s hv3 hd0 hu hw hp3 hp16 ho16p, hw3a, hw11b, fastC4_neg_236 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp11 ho16x, S.tr1s hv3 hd0 hu hw hp3 hp16 ho16p, hw3a, hw11b, fastC4_neg_236 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hs16, S.tr1s hv3 hd0 hu hw hp11 hp16 ho16p, hw11a, fastC4_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw16b, S.tr1s hv3 hd0 hu hw hp11 hp16 ho16p, hv11p, hw14b, hv14p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2 hv0 hp5 hp15 ho15p, hv13x, hv13p, hw11b, hw15b, fastC4_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t15 t9 with ho15x | ho15p
                                                                    · linarith only [hv9x, S.tr1s hv1 hd0 hu hw hp15 hp9 ho15x, hw15a, hv11p, hw3a, h10, hv4x, fastC4_neg_226 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t4 with ho15x | ho15p
                                                                      · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp15 hp4 ho15x, S.tr2s hv1 hd0 hu hw hp9 hp15 ho15p, hw9a, hw8a, hw7a, h10, fastC4_neg_94 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t1 with ho15x | ho15p
                                                                        · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp15 ho15p, hw4a, h10, S.tr1s hv1 hd0 hu hw hp15 hp1 ho15x, fastC4_neg_227 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [h01, hw11b, hw15b, S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, fastC4_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t15 t7 with ho15x | ho15p
                                                                    · linarith only [hv10x, hw10a, hw8a, S.tr2s hv2 hd0 hu hw hp15 hp7 ho15x, hw15a, hv11p, fastC4_neg_228 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t2 with ho15x | ho15p
                                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp15 ho15p, hw7a, hw2b, S.tr2s hv2 hd0 hu hw hp15 hp2 ho15x, fastC4_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw2a, hw11b, hw15b, S.tr1s hv2 hd0 hu hw hp2 hp15 ho15p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t15 t10 with ho15x | ho15p
                                                                    · linarith only [hw15a, hv11p, hv10x, S.tr1s hv3 hd0 hu hw hp15 hp10 ho15x, fastC4_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t3 with ho15x | ho15p
                                                                      · linarith only [hw15a, hv11p, S.tr2s hv3 hd0 hu hw hp15 hp3 ho15x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t11 with ho15x | ho15p
                                                                        · linarith only [hw15a, S.tr2s hv3 hd0 hu hw hp15 hp11 ho15x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hw15b, S.tr1s hv3 hd0 hu hw hp11 hp15 ho15p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t6 with ho14x | ho14p
                                                                  · linarith only [hw7a, hw6b, S.tr1 hv0 hp14 hp6 ho14x, S.tr2 hv0 hp12 hp14 ho14p, hv12p, hw8a, fastC4_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t0 with ho14x | ho14p
                                                                    · linarith only [S.tr2 hv0 hp6 hp14 ho14p, hv8x, hw8a, hw7a, S.tr1 hv0 hp14 hp0 ho14x, fastC4_neg_196 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t13 with ho14x | ho14p
                                                                      · linarith only [S.tr2 hv0 hp0 hp14 ho14p, hw13b, S.tr1 hv0 hp14 hp13 ho14x, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t5 with ho14x | ho14p
                                                                        · linarith only [hw11b, hv11p, hw14b, S.tr2 hv0 hp13 hp14 ho14p, hv13p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hv11p, hw14b, S.tr2 hv0 hp5 hp14 ho14p, hv13x, hv13p, hw11b, fastC4_neg_215 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t9 with ho14x | ho14p
                                                              · linarith only [hv8x, hw9b, S.tr1s hv1 hd0 hu hw hp14 hp9 ho14x, hw14a, hw3a, hw6b, fastC4_neg_216 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t4 with ho14x | ho14p
                                                                · linarith only [S.tr2s hv1 hd0 hu hw hp9 hp14 ho14p, hw9a, hw8a, hw7a, h10, hv4x, S.tr1s hv1 hd0 hu hw hp14 hp4 ho14x, fastC4_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t1 with ho14x | ho14p
                                                                  · linarith only [hw4a, h10, S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x, S.tr2s hv1 hd0 hu hw hp4 hp14 ho14p, fastC4_neg_198 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [h01, hw11b, hv11p, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t7 with ho14x | ho14p
                                                              · linarith only [hw14a, hv10x, hw10a, hw8a, S.tr2s hv2 hd0 hu hw hp14 hp7 ho14x, fastC4_neg_217 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t2 with ho14x | ho14p
                                                                · linarith only [hw7a, hw2b, S.tr2s hv2 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv2 hd0 hu hw hp7 hp14 ho14p, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw2a, hw11b, hv11p, hw14b, S.tr1s hv2 hd0 hu hw hp2 hp14 ho14p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t10 with ho14x | ho14p
                                                              · linarith only [hw14a, hv10x, S.tr1s hv3 hd0 hu hw hp14 hp10 ho14x, fastC4_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t3 with ho14x | ho14p
                                                                · linarith only [S.tr1s hv3 hd0 hu hw hp14 hp3 ho14x, S.tr2s hv3 hd0 hu hw hp10 hp14 ho14p, hw10a, hw8a, hw7a, hw11b, hv11p, fastC4_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t11 with ho14x | ho14p
                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp14 ho14p, hw14b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv11p, hw14b, S.tr2s hv3 hd0 hu hw hp11 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv4x, hw4a, hw13b, S.tr2 hv0 hp5 hp13 ho13p, hw5a, fastC4_neg_208 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t13 t9 with ho13x | ho13p
                                                  · linarith only [hv4x, hv9x, S.tr1s hv1 hd0 hu hw hp13 hp9 ho13x, hw13a, h10, fastC4_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                    · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp13 hp4 ho13x, hw13a, h10, fastC4_neg_210 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t13 t1 with ho13x | ho13p
                                                      · linarith only [h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, S.tr2s hv1 hd0 hu hw hp4 hp13 ho13p, hw4a, fastC4_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC4_neg_102 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t13 t7 with ho13x | ho13p
                                                  · linarith only [hv7x, S.tr2s hv2 hd0 hu hw hp13 hp7 ho13x, hw13a, hw2b, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t2 with ho13x | ho13p
                                                    · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv2 hd0 hu hw hp7 hp13 ho13p, hw7a, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t13 t10 with ho13x | ho13p
                                                  · linarith only [hw11b, hv11p, hv10x, S.tr1s hv3 hd0 hu hw hp13 hp10 ho13x, hw13a, fastC4_neg_212 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t3 with ho13x | ho13p
                                                    · linarith only [hv11p, S.tr2s hv3 hd0 hu hw hp13 hp3 ho13x, hw13a, hw11b, fastC4_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t13 t11 with ho13x | ho13p
                                                      · linarith only [hw11b, S.tr2s hv3 hd0 hu hw hp13 hp11 ho13x, S.tr1s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp11 hp13 ho13p, hv11p, hw3a, fastC4_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t0 with ho12x | ho12p
                                                · linarith only [S.tr2 hv0 hp6 hp12 ho12p, hv8x, hw8a, hw7a, S.tr1 hv0 hp12 hp0 ho12x, fastC4_neg_201 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [S.tr2 hv0 hp0 hp12 ho12p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [hw4a, hw12b, S.tr2 hv0 hp5 hp12 ho12p, hw5a, hv4x, fastC4_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t9 with ho12x | ho12p
                                            · linarith only [hv4x, hv9x, S.tr1s hv1 hd0 hu hw hp12 hp9 ho12x, hw12a, h10, fastC4_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t4 with ho12x | ho12p
                                              · linarith only [hw7a, h10, hv4x, S.tr1s hv1 hd0 hu hw hp12 hp4 ho12x, S.tr2s hv1 hd0 hu hw hp9 hp12 ho12p, hw9a, hw8a, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t1 with ho12x | ho12p
                                                · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp4 hp12 ho12p, hw4a, h10, fastC4_neg_202 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw12b, fastC4_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t7 with ho12x | ho12p
                                            · linarith only [hv8x, hw8a, S.tr2s hv2 hd0 hu hw hp12 hp7 ho12x, hw12a, hw6b, fastC4_neg_203 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t2 with ho12x | ho12p
                                              · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv2 hd0 hu hw hp7 hp12 ho12p, hw7a, hw2b, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hw12b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t10 with ho12x | ho12p
                                            · linarith only [hv10x, S.tr2s hv3 hd0 hu hw hp12 hp10 ho12x, hw12a, hw11b, hv11p, fastC4_neg_204 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t3 with ho12x | ho12p
                                              · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, hw11b, hv11p, fastC4_neg_204 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t11 with ho12x | ho12p
                                                · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp11 ho12x, S.tr1s hv3 hd0 hu hw hp3 hp12 ho12p, hw3a, hw11b, fastC4_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · linarith only [S.tr1s hv3 hd0 hu hw hp11 hp12 ho12p, hw11a, hw12b, fastC4_neg_205 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hw3a, hw6b, hv8x, hw10b, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t1 with ho9x | ho9p
                                · linarith only [hw4a, hw6b, hv8x, hw9b, S.tr1s hv1 hd0 hu hw hp4 hp9 ho9p, fastC4_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw6b, hv8x, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, hv4x, hw4a, fastC4_neg_192 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t7 with ho9x | ho9p
                              · linarith only [hw9a, hw8a, S.tr2s hv2 hd0 hu hw hp9 hp7 ho9x, fastC4_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t2 with ho9x | ho9p
                                · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv2 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC4_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw2a, hw6b, hv8x, hw9b, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, fastC4_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t3 with ho9x | ho9p
                              · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hw9a, hw8a, hw7a, fastC4_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw3a, hw6b, hv8x, hw9b, S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, fastC4_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [hw6a, S.tr1 hv0 hp8 hp0 ho8x, S.tr2 hv0 hp6 hp8 ho8p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t5 with ho8x | ho8p
                              · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw2b, hv7x, hw8b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw8b, S.tr2 hv0 hp5 hp8 ho8p, hw5a, hv4x, hw4a, hw2b, hv7x, fastC4_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t4 with ho8x | ho8p
                          · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp8 hp4 ho8x, hw8a, hw7a, h10, fastC4_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp4 hp8 ho8p, hw4a, h10, fastC4_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw2b, hv7x, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t7 with ho8x | ho8p
                          · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t2 with ho8x | ho8p
                            · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hv7x, hw8b, S.tr2s hv2 hd0 hu hw hp2 hp8 ho8p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t3 with ho8x | ho8p
                          · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, hw7a, hw3b, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw2b, hv7x, hw8b, S.tr2s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                      · have hv7p := S.tr1s hv2 hd0 hu hw hp2 hp7 ho7p
                        obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                        have hl8 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl7]
                        rcases hall i with hi | hi | hi | hi <;> subst hi
                        · rcases le_total t8 t6 with ho8x | ho8p
                          · linarith only [hw2a, hw6b, S.tr1 hv0 hp8 hp6 ho8x, hw8a, hv7p, fastC4_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [S.tr1 hv0 hp8 hp0 ho8x, hw8a, hv7p, hw2a, fastC4_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t5 with ho8x | ho8p
                              · have hv8p := S.tr2 hv0 hp0 hp8 ho8p
                                have hv8x := S.tr1 hv0 hp8 hp5 ho8x
                                obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t1 + ((3 / 4) + (-3 / 2) * c + 0 * u + 0 * w)) (by linarith only [hl1, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl9 : N0 + ((11 / 4) + (-3 / 2) * c + 0 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl1]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t9 t6 with ho9x | ho9p
                                  · linarith only [hv8x, hv8p, hw6b, S.tr1 hv0 hp9 hp6 ho9x, hw9a, hw5b, fastC4_neg_240 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t0 with ho9x | ho9p
                                    · linarith only [hv8p, S.tr1 hv0 hp9 hp0 ho9x, hw9a, hw5b, hv8x, fastC4_neg_240 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t9 t8 with ho9x | ho9p
                                      · have hv9p := S.tr2 hv0 hp0 hp9 ho9p
                                        have hv9x := S.tr2 hv0 hp9 hp8 ho9x
                                        obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t1 + ((3 / 4) + (7 / 2) * c + 0 * u + (-1) * w)) (by linarith only [hl1, hc0, hc1, hu0, hu1, hw1, hN0])
                                        have hl10 : N0 + ((11 / 4) + (7 / 2) * c + 0 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl1]
                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                        · rcases le_total t10 t6 with ho10x | ho10p
                                          · linarith only [hw5b, hv8x, hv8p, hw6b, S.tr1 hv0 hp10 hp6 ho10x, hw10a, fastC4_neg_247 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t0 with ho10x | ho10p
                                            · linarith only [S.tr1 hv0 hp10 hp0 ho10x, hw10a, hw5b, hv8x, hv8p, fastC4_neg_247 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t10 t9 with ho10x | ho10p
                                              · linarith only [h10, hw5b, hv8x, hv9x, S.tr1 hv0 hp10 hp9 ho10x, S.tr2 hv0 hp0 hp10 ho10p, fastC4_neg_248 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t10 t8 with ho10x | ho10p
                                                · have hv10p := S.tr2 hv0 hp9 hp10 ho10p
                                                  have hv10x := S.tr2 hv0 hp10 hp8 ho10x
                                                  obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                  have hl11 : N0 + ((1 / 2) + 2 * c + 2 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl8]
                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                  · rcases le_total t11 t6 with ho11x | ho11p
                                                    · linarith only [hw11a, hv8p, hw6b, S.tr1 hv0 hp11 hp6 ho11x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t0 with ho11x | ho11p
                                                      · linarith only [hw11a, hv8p, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t11 t9 with ho11x | ho11p
                                                        · linarith only [hv9x, S.tr2 hv0 hp11 hp9 ho11x, hw11a, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t11 t10 with ho11x | ho11p
                                                          · linarith only [hv10x, S.tr2 hv0 hp11 hp10 ho11x, hw11a, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t11 t8 with ho11x | ho11p
                                                            · linarith only [hw11a, S.tr2 hv0 hp11 hp8 ho11x, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t11 t5 with ho11x | ho11p
                                                              · linarith only [hw11b, S.tr1 hv0 hp8 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv8x, hw11b, S.tr2 hv0 hp5 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t4 with ho11x | ho11p
                                                    · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp11 hp4 ho11x, hw11a, hv8p, h10, fastC4_neg_255 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t1 with ho11x | ho11p
                                                      · have hv11p := S.tr1s hv1 hd0 hu hw hp4 hp11 ho11p
                                                        have hv11x := S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x
                                                        obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl12 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl8]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t12 t6 with ho12x | ho12p
                                                          · linarith only [hw12a, hv8p, hw6b, S.tr1 hv0 hp12 hp6 ho12x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t0 with ho12x | ho12p
                                                            · linarith only [hw12a, hv8p, S.tr1 hv0 hp12 hp0 ho12x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t9 with ho12x | ho12p
                                                              · linarith only [S.tr2 hv0 hp12 hp9 ho12x, hw12a, hv9x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t12 t10 with ho12x | ho12p
                                                                · linarith only [S.tr2 hv0 hp12 hp10 ho12x, hw12a, hv10x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t12 t8 with ho12x | ho12p
                                                                  · linarith only [S.tr2 hv0 hp12 hp8 ho12x, hw12a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t12 t5 with ho12x | ho12p
                                                                    · linarith only [S.tr1 hv0 hp8 hp12 ho12p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [S.tr2 hv0 hp5 hp12 ho12p, hv8x, hw12b, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t4 with ho12x | ho12p
                                                          · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp12 hp4 ho12x, hw12a, hv8p, h10, fastC4_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t11 with ho12x | ho12p
                                                            · linarith only [hv11x, S.tr1s hv1 hd0 hu hw hp12 hp11 ho12x, hw12a, hv8p, h10, fastC4_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t1 with ho12x | ho12p
                                                              · linarith only [hv8p, h10, S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp11 hp12 ho12p, hw11a, fastC4_neg_255 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, hw5b, hv8x, hw12b, fastC4_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t2 with ho12x | ho12p
                                                          · linarith only [hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp12 hp2 ho12x, hw12a, hv8p, fastC4_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t7 with ho12x | ho12p
                                                            · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp7 ho12x, S.tr1s hv2 hd0 hu hw hp2 hp12 ho12p, hw2a, hw7b, fastC4_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp12 ho12p, hw8b, hw12b, fastC4_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t3 with ho12x | ho12p
                                                          · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp3 ho12x, hw12a, hv8p, hw3b, fastC4_neg_260 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · have hv12p := S.tr1s hv3 hd0 hu hw hp3 hp12 ho12p
                                                            obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl13 : N0 + (2 + 1 * c + 1 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl0]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t13 t6 with ho13x | ho13p
                                                              · linarith only [S.tr1 hv0 hp13 hp6 ho13x, hw13a, hw6b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t0 with ho13x | ho13p
                                                                · linarith only [hw13a, S.tr1 hv0 hp13 hp0 ho13x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t9 with ho13x | ho13p
                                                                  · linarith only [hv9x, S.tr1 hv0 hp13 hp9 ho13x, S.tr2 hv0 hp0 hp13 ho13p, h10, hv11x, hw11a, fastC4_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t10 with ho13x | ho13p
                                                                    · linarith only [S.tr2 hv0 hp9 hp13 ho13p, hv9p, h10, hv11x, hw11a, hv10x, S.tr1 hv0 hp13 hp10 ho13x, fastC4_neg_261 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t8 with ho13x | ho13p
                                                                      · linarith only [hw13b, S.tr2 hv0 hp10 hp13 ho13p, hv10p, hv9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t5 with ho13x | ho13p
                                                                        · linarith only [hw13b, S.tr1 hv0 hp8 hp13 ho13p, hv8p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hw13b, S.tr2 hv0 hp5 hp13 ho13p, hv8x, hv8p, fastC4_neg_262 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t4 with ho13x | ho13p
                                                              · linarith only [S.tr1s hv1 hd0 hu hw hp13 hp4 ho13x, hw13a, h10, hv4x, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t11 with ho13x | ho13p
                                                                · linarith only [hw11b, S.tr1s hv1 hd0 hu hw hp13 hp11 ho13x, S.tr2s hv1 hd0 hu hw hp4 hp13 ho13p, hw4a, hw7b, hw8b, fastC4_neg_263 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t1 with ho13x | ho13p
                                                                  · linarith only [hw11a, hv8p, h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, S.tr2s hv1 hd0 hu hw hp11 hp13 ho13p, fastC4_neg_264 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, hw5b, hv8x, hv9x, hv9p, fastC4_neg_265 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t2 with ho13x | ho13p
                                                              · linarith only [hv7p, S.tr2s hv2 hd0 hu hw hp13 hp2 ho13x, hw13a, hw7b, fastC4_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t7 with ho13x | ho13p
                                                                · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp13 hp7 ho13x, S.tr1s hv2 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp7 hp13 ho13p, hw8b, hv8p, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t3 with ho13x | ho13p
                                                              · linarith only [hw13a, h10, hw5b, hv8x, hw12b, hv12p, S.tr1s hv3 hd0 hu hw hp13 hp3 ho13x, fastC4_neg_266 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t12 with ho13x | ho13p
                                                                · linarith only [hw12b, S.tr1s hv3 hd0 hu hw hp13 hp12 ho13x, S.tr2s hv3 hd0 hu hw hp3 hp13 ho13p, hw3a, hw7b, hw8b, fastC4_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr2s hv3 hd0 hu hw hp12 hp13 ho13p, hv12p, hw3a, fastC4_neg_239 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw5b, hv8x, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t2 with ho11x | ho11p
                                                    · linarith only [hw11a, hw8a, hv7p, S.tr2s hv2 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_256 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t7 with ho11x | ho11p
                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp11 ho11p, hw2a, hw7b, S.tr2s hv2 hd0 hu hw hp11 hp7 ho11x, fastC4_neg_257 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw8b, hw11b, S.tr1s hv2 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_258 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t3 with ho11x | ho11p
                                                    · linarith only [hw11a, hv8p, hw3b, S.tr2s hv3 hd0 hu hw hp11 hp3 ho11x, fastC4_neg_259 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [hv8x, hw11b, S.tr1s hv3 hd0 hu hw hp3 hp11 ho11p, hw3a, h10, hw5b, fastC4_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t10 t5 with ho10x | ho10p
                                                  · linarith only [h10, hw10b, S.tr1 hv0 hp8 hp10 ho10p, hv8p, fastC4_neg_249 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [S.tr2 hv0 hp5 hp10 ho10p, hv8x, hv8p, h10, hw10b, fastC4_neg_250 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t4 with ho10x | ho10p
                                          · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp10 hp4 ho10x, hw10a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t1 with ho10x | ho10p
                                            · linarith only [S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, hw10a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, hw10b, fastC4_neg_251 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t2 with ho10x | ho10p
                                          · linarith only [hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp10 hp2 ho10x, hw10a, hw5b, hv8x, hv9x, hv9p, fastC4_neg_252 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t7 with ho10x | ho10p
                                            · linarith only [hw2a, hw7b, S.tr2s hv2 hd0 hu hw hp10 hp7 ho10x, S.tr1s hv2 hd0 hu hw hp2 hp10 ho10p, fastC4_neg_253 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp10 ho10p, hw8b, hv8p, h10, hw10b, fastC4_neg_244 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t3 with ho10x | ho10p
                                          · linarith only [hw5b, hv8x, hv8p, hw3b, S.tr2s hv3 hd0 hu hw hp10 hp3 ho10x, hw10a, fastC4_neg_254 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h10, hw10b, S.tr1s hv3 hd0 hu hw hp3 hp10 ho10p, hw3a, fastC4_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t9 t5 with ho9x | ho9p
                                        · linarith only [S.tr1 hv0 hp8 hp9 ho9p, hv8p, h10, hw9b, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv8x, hv8p, h10, hw9b, S.tr2 hv0 hp5 hp9 ho9p, fastC4_neg_241 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · linarith only [hw9a, hv4x, S.tr2s hv1 hd0 hu hw hp9 hp4 ho9x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t1 with ho9x | ho9p
                                    · linarith only [hw9a, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastC4_neg_242 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t2 with ho9x | ho9p
                                  · linarith only [hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp9 hp2 ho9x, hw9a, hw5b, hv8x, hv8p, fastC4_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t7 with ho9x | ho9p
                                    · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp9 hp7 ho9x, S.tr1s hv2 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC4_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw8b, hv8p, h10, hw9b, S.tr1s hv2 hd0 hu hw hp7 hp9 ho9p, fastC4_neg_244 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t3 with ho9x | ho9p
                                  · linarith only [hv8x, hv8p, hw3b, S.tr2s hv3 hd0 hu hw hp9 hp3 ho9x, hw9a, hw5b, fastC4_neg_245 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [h10, hw9b, S.tr1s hv3 hd0 hu hw hp3 hp9 ho9p, hw3a, fastC4_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2 hv0 hp5 hp8 ho8p, hw5a, hv4x, hw4a, hw7b, hw8b, fastC4_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t4 with ho8x | ho8p
                          · linarith only [hw7a, h10, hv4x, S.tr1s hv1 hd0 hu hw hp8 hp4 ho8x, hw8a, fastC4_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp4 hp8 ho8p, hw4a, h10, fastC4_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, hw7b, hw8b, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [hv7p, S.tr2s hv2 hd0 hu hw hp8 hp2 ho8x, hw8a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t7 with ho8x | ho8p
                            · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t3 with ho8x | ho8p
                          · linarith only [hv7p, hw2a, hw3b, S.tr1s hv3 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC4_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr2s hv3 hd0 hu hw hp3 hp8 ho8p, hw3a, hw7b, hw8b, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t3 with ho7x | ho7p
                      · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp3 ho7x, hw7a, hw3b, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp3 hp7 ho7p, hw3a, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [hw4a, hw6b, hs6, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t5 with ho6x | ho6p
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [S.tr2 hv0 hp0 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr2 hv0 hp0 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [S.tr1 hv0 hp5 hp6 ho6p, hv5p, hw6b, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw4a, hw6b, hs6, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t4 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [h10, hv4x, S.tr2s hv1 hd0 hu hw hp6 hp4 ho6x, hw6a, fastC4_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv1 hd0 hu hw hp6 hp4 ho6x, hs6, hv4x, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t1 with ho6x | ho6p
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [S.tr1s hv1 hd0 hu hw hp4 hp6 ho6p, hw4a, hw6b, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr1s hv1 hd0 hu hw hp4 hp6 ho6p, hw4a, hw6b, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [hw4a, hw6b, S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw4a, hw6b, hs6, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr2s hv2 hd0 hu hw hp6 hp2 ho6x, hw6a, hw2b, fastC4_neg_188 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [h01, hw2b, S.tr2s hv2 hd0 hu hw hp6 hp2 ho6x, hs6, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp6 ho6p, hw2a, hw6b, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr1s hv2 hd0 hu hw hp2 hp6 ho6p, hw2a, hw6b, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr2s hv3 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastC4_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [h01, hw3b, S.tr2s hv3 hd0 hu hw hp6 hp3 ho6x, hs6, fastC4_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t4 with ho5x | ho5p
            · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp5 hp4 ho5x, hw5a, fastC4_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t1 with ho5x | ho5p
              · linarith only [hw5a, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · linarith only [hw5a, hv4x, hw4a, hw2b, S.tr2s hv2 hd0 hu hw hp5 hp2 ho5x, fastC4_neg_183 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw2a, h10, hw5b, S.tr1s hv2 hd0 hu hw hp2 hp5 ho5p, fastC4_neg_184 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw5a, hv4x, hw4a, hw3b, S.tr2s hv3 hd0 hu hw hp5 hp3 ho5x, fastC4_neg_185 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [S.tr1s hv3 hd0 hu hw hp3 hp5 ho5p, hw3a, h10, hw5b, fastC4_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · linarith only [hw2b, S.tr2s hv2 hd0 hu hw hp4 hp2 ho4x, hw4a, fastC4_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp2 hp4 ho4p, hw2a, fastC4_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr2s hv3 hd0 hu hw hp4 hp3 ho4x, hw4a, fastC4_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp3 hp4 ho4p, hw3a, fastC4_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
  · obtain ⟨i, t3, ⟨hw3a, hw3b⟩, hp3⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
    have hl3 : N0 + (2 + 1 * c + 0 * u + 1 * w) ≤ t3 := by linarith only [hw3a, hl0]
    rcases hall i with hi | hi | hi | hi <;> subst hi
    · rcases le_total t3 t0 with ho3x | ho3p
      · linarith only [hw3a, S.tr1 hv0 hp3 hp0 ho3x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [hw3b, S.tr2 hv0 hp0 hp3 ho3p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t1 with ho3x | ho3p
      · linarith only [hw3a, h10, S.tr1s hv1 hd0 hu hw hp3 hp1 ho3x, fastC4_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp3 ho3p, h01, hw3b, fastC4_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
    · obtain ⟨i, t4, ⟨hw4a, hw4b⟩, hp4⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (1 / 2) * c + (-2) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
      have hl4 : N0 + ((11 / 4) + (1 / 2) * c + (-2) * u + 1 * w) ≤ t4 := by linarith only [hw4a, hl0]
      rcases hall i with hi | hi | hi | hi <;> subst hi
      · rcases le_total t4 t0 with ho4x | ho4p
        · linarith only [S.tr1 hv0 hp4 hp0 ho4x, hw4a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
        · have hv4p := S.tr2 hv0 hp0 hp4 ho4p
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + ((5 / 2) + 0 * c + 0 * u + 1 * w) ≤ t5 := by linarith only [hw5a, hl0]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · linarith only [hw5a, S.tr1 hv0 hp5 hp0 ho5x, fastC4_neg_15 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t4 with ho5x | ho5p
              · linarith only [S.tr2 hv0 hp0 hp5 ho5p, hw4b, S.tr1 hv0 hp5 hp4 ho5x, fastC4_neg_16 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hv4p, hw5b, S.tr2 hv0 hp4 hp5 ho5p, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t1 with ho5x | ho5p
            · linarith only [h10, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, hw5a, fastC4_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [h01, hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw3b, S.tr1s hv2 hd0 hu hw hp5 hp3 ho5x, hw5a, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw3a, hw5b, S.tr2s hv2 hd0 hu hw hp3 hp5 ho5p, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · have hv5x := S.tr2s hv3 hd0 hu hw hp5 hp2 ho5x
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t6 := by linarith only [hw6a, hl5]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · have hv6x := S.tr1 hv0 hp6 hp0 ho6x
                  obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                  have hl7 : N0 + ((1 / 2) + 2 * c + 2 * u + 1 * w) ≤ t7 := by linarith only [hw7a, hl6]
                  rcases hall i with hi | hi | hi | hi <;> subst hi
                  · rcases le_total t7 t6 with ho7x | ho7p
                    · linarith only [hw7a, S.tr2 hv0 hp7 hp6 ho7x, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw7b, S.tr1 hv0 hp6 hp7 ho7p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [hw7b, S.tr2 hv0 hp0 hp7 ho7p, hv6x, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hv4p, hv6x, hw7b, S.tr1 hv0 hp4 hp7 ho7p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t1 with ho7x | ho7p
                    · have hv7x := S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x
                      obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                      have hl8 : N0 + ((11 / 4) + (-1 / 2) * c + (-1) * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl0]
                      rcases hall i with hi | hi | hi | hi <;> subst hi
                      · rcases le_total t8 t6 with ho8x | ho8p
                        · linarith only [hw8a, hv6x, S.tr2 hv0 hp8 hp6 ho8x, fastC4_neg_33 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr1 hv0 hp8 hp0 ho8x, hw8a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw8b, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hv4p, hw8b, S.tr2 hv0 hp4 hp8 ho8p, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t7 with ho8x | ho8p
                        · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp7 ho8x, hw8a, hv6x, hw7b, fastC4_neg_34 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp7 hp8 ho8p, hw7a, hw6a, fastC4_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [h01, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, fastC4_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t3 with ho8x | ho8p
                        · have hv8x := S.tr1s hv2 hd0 hu hw hp8 hp3 ho8x
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + (2 + 0 * c + 3 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl0]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hv6x, S.tr2 hv0 hp9 hp6 ho9x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t0 with ho9x | ho9p
                              · have hv9p := S.tr1 hv0 hp6 hp9 ho9p
                                have hv9x := S.tr1 hv0 hp9 hp0 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + (2 + 1 * c + (-1) * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t6 with ho10x | ho10p
                                  · linarith only [hv6x, S.tr2 hv0 hp10 hp6 ho10x, hw10a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · have hv10p := S.tr1 hv0 hp6 hp10 ho10p
                                      have hv10x := S.tr1 hv0 hp10 hp9 ho10x
                                      obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                      have hl11 : N0 + (1 + 2 * c + 0 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl3]
                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hv6x, S.tr2 hv0 hp11 hp6 ho11x, hw11a, hv8x, hw8a, fastC4_neg_59 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t10 with ho11x | ho11p
                                          · linarith only [hw8a, hv9x, hv10x, S.tr1 hv0 hp11 hp10 ho11x, hw11a, hv8x, fastC4_neg_60 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t9 with ho11x | ho11p
                                            · linarith only [hv9x, S.tr1 hv0 hp11 hp9 ho11x, S.tr2 hv0 hp10 hp11 ho11p, hw10a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t0 with ho11x | ho11p
                                              · linarith only [S.tr2 hv0 hp9 hp11 ho11p, hw9a, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t4 with ho11x | ho11p
                                                · linarith only [hw4b, S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · have hv11p := S.tr2 hv0 hp4 hp11 ho11p
                                                  obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                  have hl12 : N0 + ((1 / 2) + 2 * c + 0 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl6]
                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                  · rcases le_total t12 t6 with ho12x | ho12p
                                                    · linarith only [S.tr2 hv0 hp12 hp6 ho12x, hw12a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t10 with ho12x | ho12p
                                                      · linarith only [S.tr2 hv0 hp12 hp10 ho12x, S.tr1 hv0 hp6 hp12 ho12p, hw6a, hw5a, hv9x, hv10x, fastC4_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t9 with ho12x | ho12p
                                                        · linarith only [S.tr1 hv0 hp10 hp12 ho12p, hv10p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t0 with ho12x | ho12p
                                                          · linarith only [S.tr2 hv0 hp9 hp12 ho12p, hv9p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t4 with ho12x | ho12p
                                                            · linarith only [S.tr2 hv0 hp0 hp12 ho12p, hv6x, hw12b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t11 with ho12x | ho12p
                                                              · linarith only [S.tr2 hv0 hp4 hp12 ho12p, hv4p, hv6x, hw12b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv6x, hw12b, S.tr1 hv0 hp11 hp12 ho12p, hv11p, hv4p, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                    · have hv12x := S.tr1s hv1 hd0 hu hw hp12 hp7 ho12x
                                                      obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                      have hl13 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl6]
                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                      · rcases le_total t13 t6 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv6x, S.tr2 hv0 hp13 hp6 ho13x, hs13, h01, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t10 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv10x, S.tr2 hv0 hp13 hp10 ho13x, S.tr1 hv0 hp6 hp13 ho13p, hw6a, hw5a, hv9x, fastC4_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [h01, hv9x, hv10x, S.tr2 hv0 hp13 hp10 ho13x, hs13, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t9 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hv9x, S.tr2 hv0 hp13 hp9 ho13x, S.tr1 hv0 hp10 hp13 ho13p, hw10a, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv9x, S.tr2 hv0 hp13 hp9 ho13x, hs13, h01, fastC4_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t0 with ho13x | ho13p
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hw13b, S.tr1 hv0 hp9 hp13 ho13p, hv9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv12x, hw12a, hw13b, hs13, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t4 with ho13x | ho13p
                                                                · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                  · linarith only [hw13b, S.tr2 hv0 hp0 hp13 ho13p, hv6x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv12x, hw12a, hw13b, hs13, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t11 with ho13x | ho13p
                                                                  · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                    · linarith only [hw13b, S.tr1 hv0 hp4 hp13 ho13p, hv4p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr1 hv0 hp4 hp13 ho13p, hv4p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                    · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t12 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [hv12x, S.tr2s hv1 hd0 hu hw hp13 hp12 ho13x, hw13a, hw7b, fastC4_neg_75 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv12x, S.tr2s hv1 hd0 hu hw hp13 hp12 ho13x, hs13, hv7x, fastC4_neg_76 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t7 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw7b, S.tr2s hv1 hd0 hu hw hp13 hp7 ho13x, S.tr1s hv1 hd0 hu hw hp12 hp13 ho13p, hw12a, fastC4_neg_77 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv7x, S.tr2s hv1 hd0 hu hw hp13 hp7 ho13x, hs13, fastC4_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t1 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hw13b, S.tr1s hv1 hd0 hu hw hp7 hp13 ho13p, hv12x, hw12a, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw13b, S.tr1s hv1 hd0 hu hw hp7 hp13 ho13p, hv12x, hw12a, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hv12x, hw12a, hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv12x, hw12a, hw13b, hs13, hv7x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t8 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [hw6a, hw5a, hw8b, S.tr2s hv2 hd0 hu hw hp13 hp8 ho13x, hw13a, fastC4_neg_81 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [h01, hw3b, hv8x, S.tr2s hv2 hd0 hu hw hp13 hp8 ho13x, hs13, fastC4_neg_82 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t3 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hs13, S.tr1s hv2 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC4_neg_83 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, S.tr1s hv2 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC4_neg_84 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, hv6x, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, hv6x, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t5 with ho13x | ho13p
                                                        · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                          · linarith only [S.tr2s hv3 hd0 hu hw hp13 hp5 ho13x, hw13a, hw6a, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [h01, hw2b, hv5x, S.tr2s hv3 hd0 hu hw hp13 hp5 ho13x, hs13, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t2 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv3 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv3 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, hv6x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, hv6x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t1 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp7 hp12 ho12p, hw7a, hw12b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hv6x, hw12b, fastC4_neg_67 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t8 with ho12x | ho12p
                                                    · linarith only [hw6a, hw5a, hw3b, hv8x, S.tr2s hv2 hd0 hu hw hp12 hp8 ho12x, hw12a, fastC4_neg_70 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t3 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp3 ho12x, S.tr1s hv2 hd0 hu hw hp8 hp12 ho12p, hw8a, hw3b, fastC4_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp12 ho12p, hw3a, hv6x, hw12b, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t5 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp5 ho12x, hw12a, hw6a, fastC4_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t2 with ho12x | ho12p
                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp12 ho12p, hw5a, hv6x, hw12b, fastC4_neg_68 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hv6x, hw12b, fastC4_neg_69 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t7 with ho11x | ho11p
                                        · linarith only [hv8x, hw8a, hv6x, hw7b, S.tr1s hv1 hd0 hu hw hp11 hp7 ho11x, hw11a, fastC4_neg_62 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, S.tr2s hv1 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw3b, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t8 with ho11x | ho11p
                                        · linarith only [hv8x, S.tr2s hv2 hd0 hu hw hp11 hp8 ho11x, hw11a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t3 with ho11x | ho11p
                                          · linarith only [hw11a, S.tr1s hv2 hd0 hu hw hp11 hp3 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw11b, S.tr2s hv2 hd0 hu hw hp3 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hv8x, hw8a, hv6x, hw6a, S.tr2s hv3 hd0 hu hw hp11 hp5 ho11x, hw11a, fastC4_neg_63 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t2 with ho11x | ho11p
                                          · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp11 ho11p, hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw3b, hw11b, S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, hv5x, hw5a, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hv9p, hw6a, hw5a, S.tr1 hv0 hp10 hp0 ho10x, S.tr2 hv0 hp9 hp10 ho10p, fastC4_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr2 hv0 hp0 hp10 ho10p, hw10b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hv6x, hw7b, S.tr1s hv1 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC4_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp7 hp10 ho10p, fastC4_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [hw3b, hv8x, S.tr2s hv2 hd0 hu hw hp10 hp8 ho10x, hw10a, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t3 with ho10x | ho10p
                                    · linarith only [hw8a, hw3b, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, S.tr1s hv2 hd0 hu hw hp8 hp10 ho10p, fastC4_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw8a, hw10b, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hv8x, fastC4_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t5 with ho10x | ho10p
                                  · linarith only [hw2b, hv5x, S.tr2s hv3 hd0 hu hw hp10 hp5 ho10x, hw10a, fastC4_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp5 hp10 ho10p, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, fastC4_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t4 with ho9x | ho9p
                                · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp9 hp7 ho9x, hw9a, hv6x, hw7b, fastC4_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [S.tr2s hv1 hd0 hu hw hp7 hp9 ho9p, hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC4_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t8 with ho9x | ho9p
                            · linarith only [S.tr2s hv2 hd0 hu hw hp9 hp8 ho9x, hw9a, hw3b, hv8x, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t3 with ho9x | ho9p
                              · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, S.tr1s hv2 hd0 hu hw hp8 hp9 ho9p, hw8a, fastC4_neg_47 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, hw3a, hw9b, fastC4_neg_48 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t5 with ho9x | ho9p
                            · linarith only [hw6a, S.tr2s hv3 hd0 hu hw hp9 hp5 ho9x, hw9a, hv6x, fastC4_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp5 hp9 ho9p, hw5a, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, hw9b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                        · have hv8p := S.tr2s hv2 hd0 hu hw hp3 hp8 ho8p
                          obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                          have hl9 : N0 + (2 + 0 * c + 3 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl0]
                          rcases hall i with hi | hi | hi | hi <;> subst hi
                          · rcases le_total t9 t6 with ho9x | ho9p
                            · linarith only [hw9a, hv6x, S.tr2 hv0 hp9 hp6 ho9x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t0 with ho9x | ho9p
                              · have hv9p := S.tr1 hv0 hp6 hp9 ho9p
                                have hv9x := S.tr1 hv0 hp9 hp0 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + (2 + 1 * c + (-1) * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t6 with ho10x | ho10p
                                  · linarith only [hv6x, S.tr2 hv0 hp10 hp6 ho10x, hw10a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t9 with ho10x | ho10p
                                    · have hv10p := S.tr1 hv0 hp6 hp10 ho10p
                                      have hv10x := S.tr1 hv0 hp10 hp9 ho10x
                                      obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                      have hl11 : N0 + ((7 / 4) + (1 / 2) * c + (-1) * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl8]
                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hw11a, hv8p, hw3a, hv6x, S.tr2 hv0 hp11 hp6 ho11x, fastC4_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t10 with ho11x | ho11p
                                          · linarith only [hw3a, hv9x, hv10x, S.tr1 hv0 hp11 hp10 ho11x, hw11a, hv8p, fastC4_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t9 with ho11x | ho11p
                                            · linarith only [hv9x, S.tr1 hv0 hp11 hp9 ho11x, S.tr2 hv0 hp10 hp11 ho11p, hw10a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t0 with ho11x | ho11p
                                              · linarith only [S.tr2 hv0 hp9 hp11 ho11p, hw9a, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t4 with ho11x | ho11p
                                                · linarith only [hw4b, S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, fastC4_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · have hv11p := S.tr2 hv0 hp4 hp11 ho11p
                                                  obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                  have hl12 : N0 + ((11 / 4) + (-1 / 2) * c + 1 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl0]
                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                  · rcases le_total t12 t6 with ho12x | ho12p
                                                    · linarith only [S.tr2 hv0 hp12 hp6 ho12x, hw12a, hv6x, fastC4_neg_98 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t10 with ho12x | ho12p
                                                      · linarith only [hw12a, hv9x, hv10x, S.tr2 hv0 hp12 hp10 ho12x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t9 with ho12x | ho12p
                                                        · linarith only [hw12a, hv9x, S.tr1 hv0 hp12 hp9 ho12x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t0 with ho12x | ho12p
                                                          · linarith only [S.tr1 hv0 hp12 hp0 ho12x, S.tr2 hv0 hp9 hp12 ho12p, hv10x, hw10a, fastC4_neg_99 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t4 with ho12x | ho12p
                                                            · linarith only [hw11b, hv11p, S.tr1 hv0 hp12 hp4 ho12x, S.tr2 hv0 hp0 hp12 ho12p, hw8b, fastC4_neg_100 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t11 with ho12x | ho12p
                                                              · have hv12p := S.tr2 hv0 hp4 hp12 ho12p
                                                                have hv12x := S.tr2 hv0 hp12 hp11 ho12x
                                                                obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                have hl13 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl6]
                                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                · rcases le_total t13 t6 with ho13x | ho13p
                                                                  · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t10 with ho13x | ho13p
                                                                    · linarith only [hv10x, S.tr2 hv0 hp13 hp10 ho13x, S.tr1 hv0 hp6 hp13 ho13p, hw6a, hw5a, hv9x, fastC4_neg_106 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t9 with ho13x | ho13p
                                                                      · linarith only [hv9x, S.tr2 hv0 hp13 hp9 ho13x, S.tr1 hv0 hp10 hp13 ho13p, hw10a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t0 with ho13x | ho13p
                                                                        · linarith only [hw13b, S.tr1 hv0 hp9 hp13 ho13p, hv9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t13 t4 with ho13x | ho13p
                                                                          · linarith only [hw13b, S.tr2 hv0 hp0 hp13 ho13p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t13 t12 with ho13x | ho13p
                                                                            · linarith only [hw13b, S.tr2 hv0 hp4 hp13 ho13p, hv4p, hv6x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t13 t11 with ho13x | ho13p
                                                                              · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp12 hp13 ho13p, hv12p, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hv4p, hv6x, hw13b, S.tr1 hv0 hp11 hp13 ho13p, hv11p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t7 with ho13x | ho13p
                                                                  · have hv13x := S.tr1s hv1 hd0 hu hw hp13 hp7 ho13x
                                                                    obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + ((3 / 4) + (-1 / 2) * c + (-3) * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                    have hl14 : N0 + ((5 / 4) + (1 / 2) * c + (-3) * u + 1 * w) ≤ t14 := by linarith only [hw14a, hl6]
                                                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                    · rcases le_total t14 t6 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [S.tr2 hv0 hp14 hp6 ho14x, hw14a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [h01, hv6x, S.tr2 hv0 hp14 hp6 ho14x, hs14, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t10 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [S.tr1 hv0 hp6 hp14 ho14p, hw14b, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, h01, hv9x, hv10x, S.tr2 hv0 hp14 hp10 ho14x, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t9 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv10p, hw14b, S.tr1 hv0 hp10 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t0 with ho14x | ho14p
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hv9p, hw14b, S.tr1 hv0 hp9 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t4 with ho14x | ho14p
                                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t12 with ho14x | ho14p
                                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                  · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_115 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_115 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t11 with ho14x | ho14p
                                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                    · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_116 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                    · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_117 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_117 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t13 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, hw14a, hw7b, fastC4_neg_118 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hv7x, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, hs14, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t7 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw13a, hw14b, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, hv7x, S.tr2s hv1 hd0 hu hw hp14 hp7 ho14x, fastC4_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t1 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw13a, hw14b, S.tr1s hv1 hd0 hu hw hp7 hp14 ho14p, hv13x, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv6x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t3 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [hv8p, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, hw14a, hw6a, hw5a, hw8b, fastC4_neg_123 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hs14, h01, hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, fastC4_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t8 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw3a, hw8b, S.tr2s hv2 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hw3a, hw8b, S.tr2s hv2 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw8a, hv9x, hv9p, hw14b, S.tr1s hv2 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hw8a, hv9x, hv9p, hw14b, S.tr1s hv2 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t5 with ho14x | ho14p
                                                                      · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                        · linarith only [hw14a, hw6a, S.tr2s hv3 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_120 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hs14, h01, hw2b, hv5x, S.tr2s hv3 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t2 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv3 hd0 hu hw hp5 hp14 ho14p, hw5a, fastC4_neg_121 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv3 hd0 hu hw hp5 hp14 ho14p, hw5a, fastC4_neg_121 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_122 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv6x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_122 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t1 with ho13x | ho13p
                                                                    · have hv13p := S.tr2s hv1 hd0 hu hw hp7 hp13 ho13p
                                                                      have hv13x := S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x
                                                                      obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                      have hl14 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t14 := by linarith only [hw14a, hl6]
                                                                      rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                      · rcases le_total t14 t6 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [S.tr2 hv0 hp14 hp6 ho14x, hw14a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [h01, hv6x, S.tr2 hv0 hp14 hp6 ho14x, hs14, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t10 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv9x, hv10x, S.tr2 hv0 hp14 hp10 ho14x, S.tr1 hv0 hp6 hp14 ho14p, hw6a, hw5a, fastC4_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hs14, h01, hv9x, hv10x, S.tr2 hv0 hp14 hp10 ho14x, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t9 with ho14x | ho14p
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hw10a, hv9x, S.tr2 hv0 hp14 hp9 ho14x, S.tr1 hv0 hp10 hp14 ho14p, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [h01, hv9x, S.tr2 hv0 hp14 hp9 ho14x, hs14, fastC4_neg_74 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t14 t0 with ho14x | ho14p
                                                                              · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                · linarith only [hv9p, hw14b, S.tr1 hv0 hp9 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t14 t4 with ho14x | ho14p
                                                                                · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                  · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · linarith only [hv6x, hw14b, S.tr2 hv0 hp0 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · rcases le_total t14 t12 with ho14x | ho14p
                                                                                  · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                    · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · linarith only [hv6x, hw14b, S.tr1 hv0 hp4 hp14 ho14p, hv4p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t14 t11 with ho14x | ho14p
                                                                                    · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                      · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv12p, hv4p, hv6x, hw14b, S.tr1 hv0 hp12 hp14 ho14p, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                                      · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv11p, hv4p, hv6x, hw14b, S.tr1 hv0 hp11 hp14 ho14p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t7 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv13p, S.tr2s hv1 hd0 hu hw hp14 hp7 ho14x, hw14a, hw13b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hv13x, hv13p, S.tr2s hv1 hd0 hu hw hp14 hp7 ho14x, hs14, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t13 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw7a, hw13b, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, S.tr1s hv1 hd0 hu hw hp7 hp14 ho14p, fastC4_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hs14, hv13x, S.tr2s hv1 hd0 hu hw hp14 hp13 ho14x, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t14 t1 with ho14x | ho14p
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hw7a, hw14b, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, hv13p, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hw7a, hw14b, S.tr1s hv1 hd0 hu hw hp13 hp14 ho14p, hv13p, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                              · linarith only [hv6x, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, h01, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · linarith only [hv6x, hw14b, hs14, h01, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t3 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hv8p, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, hw14a, hw6a, hw5a, hw8b, fastC4_neg_81 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, h01, hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp14 hp3 ho14x, fastC4_neg_36 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t8 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw3a, hw8b, S.tr2s hv2 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw3a, hw8b, S.tr2s hv2 hd0 hu hw hp14 hp8 ho14x, S.tr1s hv2 hd0 hu hw hp3 hp14 ho14p, fastC4_neg_124 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw8a, hs14, S.tr1s hv2 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_83 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw8a, hv9x, hv9p, hw14b, S.tr1s hv2 hd0 hu hw hp8 hp14 ho14p, fastC4_neg_125 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t5 with ho14x | ho14p
                                                                        · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                          · linarith only [hw14a, hw6a, S.tr2s hv3 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · linarith only [hs14, h01, hw2b, hv5x, S.tr2s hv3 hd0 hu hw hp14 hp5 ho14x, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t14 t2 with ho14x | ho14p
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv3 hd0 hu hw hp5 hp14 ho14p, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv3 hd0 hu hw hp5 hp14 ho14p, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases quiet_side S hq (hp14.trans (by ring)) with hs14 | hs14
                                                                            · linarith only [hv6x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · linarith only [hv6x, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, hw2a, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, hv6x, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t3 with ho13x | ho13p
                                                                  · linarith only [hv8p, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, hw13a, hw6a, hw5a, hw8b, fastC4_neg_112 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t8 with ho13x | ho13p
                                                                    · linarith only [hw8b, S.tr2s hv2 hd0 hu hw hp13 hp8 ho13x, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC4_neg_113 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp8 hp13 ho13p, hw8a, hv6x, fastC4_neg_114 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t5 with ho13x | ho13p
                                                                  · linarith only [S.tr2s hv3 hd0 hu hw hp13 hp5 ho13x, hw13a, hw6a, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t2 with ho13x | ho13p
                                                                    · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp5 hp13 ho13p, hw5a, hv6x, fastC4_neg_110 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, hv6x, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr1 hv0 hp11 hp12 ho12p, hv11p, hv4p, hw12b, fastC4_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t7 with ho12x | ho12p
                                                    · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp7 ho12x, hw12a, hv6x, hw7b, fastC4_neg_101 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t1 with ho12x | ho12p
                                                      · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp7 hp12 ho12p, hw7a, hw6a, hw5a, h10, fastC4_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw12b, fastC4_neg_102 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t3 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, hw8b, hv8p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t8 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp8 ho12x, S.tr1s hv2 hd0 hu hw hp3 hp12 ho12p, hw3a, hw8b, fastC4_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp12 ho12p, hv8p, hw3a, hw12b, fastC4_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t12 t5 with ho12x | ho12p
                                                    · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp5 ho12x, hw12a, hv6x, hw6a, fastC4_neg_103 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t2 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv3 hd0 hu hw hp5 hp12 ho12p, hw5a, hw2b, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hw12b, fastC4_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t7 with ho11x | ho11p
                                        · linarith only [hw7b, S.tr1s hv1 hd0 hu hw hp11 hp7 ho11x, hw11a, hw8a, hv9x, hv9p, fastC4_neg_93 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, S.tr2s hv1 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_94 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw8b, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_95 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [hv8p, S.tr2s hv2 hd0 hu hw hp11 hp3 ho11x, hw11a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t8 with ho11x | ho11p
                                          · linarith only [hw11a, S.tr2s hv2 hd0 hu hw hp11 hp8 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw11b, S.tr1s hv2 hd0 hu hw hp8 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t5 with ho11x | ho11p
                                        · linarith only [hw5b, S.tr2s hv3 hd0 hu hw hp11 hp5 ho11x, hw11a, hv8p, hw3a, fastC4_neg_96 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t2 with ho11x | ho11p
                                          · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp11 ho11p, hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw2a, hw8b, hw11b, S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hv9p, hw6a, hw5a, S.tr1 hv0 hp10 hp0 ho10x, S.tr2 hv0 hp9 hp10 ho10p, fastC4_neg_49 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr2 hv0 hp0 hp10 ho10p, hw10b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hv6x, hw7b, S.tr1s hv1 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC4_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t1 with ho10x | ho10p
                                    · linarith only [hw7a, hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, S.tr2s hv1 hd0 hu hw hp7 hp10 ho10p, fastC4_neg_51 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · linarith only [hw8b, hv8p, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, hw10a, fastC4_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t8 with ho10x | ho10p
                                    · linarith only [hw3a, hw8b, S.tr2s hv2 hd0 hu hw hp10 hp8 ho10x, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, fastC4_neg_88 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw3a, hw10b, S.tr1s hv2 hd0 hu hw hp8 hp10 ho10p, hv8p, fastC4_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t5 with ho10x | ho10p
                                  · linarith only [hw2b, hv5x, S.tr2s hv3 hd0 hu hw hp10 hp5 ho10x, hw10a, fastC4_neg_53 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp5 hp10 ho10p, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw10b, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, fastC4_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t4 with ho9x | ho9p
                                · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr2 hv0 hp4 hp9 ho9p, hv4p, hw9b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t7 with ho9x | ho9p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp9 hp7 ho9x, hw9a, hv6x, hw7b, fastC4_neg_40 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [hw6a, hw5a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, S.tr2s hv1 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC4_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t3 with ho9x | ho9p
                            · linarith only [S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hw9a, hw8b, hv8p, fastC4_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t8 with ho9x | ho9p
                              · linarith only [S.tr2s hv2 hd0 hu hw hp9 hp8 ho9x, hw9a, hw8b, fastC4_neg_85 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp9 ho9p, hw8a, hw9b, fastC4_neg_86 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t9 t5 with ho9x | ho9p
                            · linarith only [hw6a, S.tr2s hv3 hd0 hu hw hp9 hp5 ho9x, hw9a, hv6x, fastC4_neg_43 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp5 hp9 ho9p, hw5a, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, hw9b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t8 t5 with ho8x | ho8p
                        · linarith only [hw6a, S.tr2s hv3 hd0 hu hw hp8 hp5 ho8x, hw8a, hv6x, fastC4_neg_37 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, S.tr1s hv3 hd0 hu hw hp5 hp8 ho8p, hw5a, hw2b, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw2a, hw8b, S.tr1s hv3 hd0 hu hw hp2 hp8 ho8p, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [h01, hv6x, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, fastC4_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t3 with ho7x | ho7p
                    · linarith only [hw7a, hw6a, hw5a, hw3b, S.tr2s hv2 hd0 hu hw hp7 hp3 ho7x, fastC4_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw3a, hv6x, hw7b, S.tr1s hv2 hd0 hu hw hp3 hp7 ho7p, fastC4_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases le_total t7 t5 with ho7x | ho7p
                    · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp5 ho7x, hw7a, hw6a, fastC4_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp7 ho7p, hw5a, hw2b, S.tr2s hv3 hd0 hu hw hp7 hp2 ho7x, fastC4_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw2a, hv6x, hw7b, S.tr1s hv3 hd0 hu hw hp2 hp7 ho7p, fastC4_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t4 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [hw6b, S.tr2 hv0 hp4 hp6 ho6p, hv4p, hw2b, hv5x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [hw5a, h10, S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, fastC4_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw6b, S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, hw2b, hv5x, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [hw5a, hw3b, S.tr1s hv2 hd0 hu hw hp6 hp3 ho6x, hw6a, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw6b, S.tr2s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, hw2b, hv5x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t5 with ho6x | ho6p
                · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp5 ho6x, hw6a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t2 with ho6x | ho6p
                  · linarith only [S.tr2s hv3 hd0 hu hw hp5 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv3 hd0 hu hw hp2 hp6 ho6p, hv5x, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
            · have hv5p := S.tr1s hv3 hd0 hu hw hp2 hp5 ho5p
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t5 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl5, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t6 := by linarith only [hw6a, hl5]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · linarith only [hv5p, hw2a, S.tr1 hv0 hp6 hp0 ho6x, hw6a, fastC4_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t4 with ho6x | ho6p
                  · linarith only [S.tr1 hv0 hp6 hp4 ho6x, S.tr2 hv0 hp0 hp6 ho6p, hw4b, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                  · have hv6p := S.tr2 hv0 hp4 hp6 ho6p
                    obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                    have hl7 : N0 + ((1 / 2) + 2 * c + 0 * u + 1 * w) ≤ t7 := by linarith only [hw7a, hl6]
                    rcases hall i with hi | hi | hi | hi <;> subst hi
                    · rcases le_total t7 t0 with ho7x | ho7p
                      · linarith only [hw7a, hv6p, hv4p, S.tr1 hv0 hp7 hp0 ho7x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t4 with ho7x | ho7p
                        · linarith only [S.tr1 hv0 hp7 hp4 ho7x, hw7a, hv6p, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t7 t6 with ho7x | ho7p
                          · linarith only [hw7a, S.tr2 hv0 hp7 hp6 ho7x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw7b, S.tr1 hv0 hp6 hp7 ho7p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t1 with ho7x | ho7p
                      · linarith only [hv4p, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, hw7a, hv6p, fastC4_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw6b, hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, hw5b, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t3 with ho7x | ho7p
                      · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, hv6p, hv4p, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                      · have hv7p := S.tr1s hv2 hd0 hu hw hp3 hp7 ho7p
                        obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                        have hl8 : N0 + (2 + 1 * c + 1 * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl0]
                        rcases hall i with hi | hi | hi | hi <;> subst hi
                        · rcases le_total t8 t0 with ho8x | ho8p
                          · linarith only [S.tr1 hv0 hp8 hp0 ho8x, hw8a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t4 with ho8x | ho8p
                            · linarith only [hw5b, hw6b, hv6p, S.tr1 hv0 hp8 hp4 ho8x, S.tr2 hv0 hp0 hp8 ho8p, fastC4_neg_132 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t6 with ho8x | ho8p
                              · linarith only [hv4p, hw8b, S.tr2 hv0 hp4 hp8 ho8p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr1 hv0 hp6 hp8 ho8p, hv6p, hv4p, hw8b, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t1 with ho8x | ho8p
                          · linarith only [hw8a, h10, S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [h01, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t3 with ho8x | ho8p
                          · have hv8x := S.tr1s hv2 hd0 hu hw hp8 hp3 ho8x
                            obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (1 * c + (-2) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 2 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                            have hl9 : N0 + ((11 / 4) + (-1 / 2) * c + 2 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl0]
                            rcases hall i with hi | hi | hi | hi <;> subst hi
                            · rcases le_total t9 t0 with ho9x | ho9p
                              · linarith only [hw9a, S.tr1 hv0 hp9 hp0 ho9x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t4 with ho9x | ho9p
                                · linarith only [hw5b, hw6b, hv6p, S.tr1 hv0 hp9 hp4 ho9x, S.tr2 hv0 hp0 hp9 ho9p, fastC4_neg_138 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t6 with ho9x | ho9p
                                  · have hv9p := S.tr2 hv0 hp4 hp9 ho9p
                                    have hv9x := S.tr2 hv0 hp9 hp6 ho9x
                                    obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + (-1) * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl10 : N0 + (2 + 1 * c + (-1) * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · have hv10x := S.tr1 hv0 hp10 hp0 ho10x
                                        obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                        have hl11 : N0 + (1 + 2 * c + 0 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl3]
                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                        · rcases le_total t11 t10 with ho11x | ho11p
                                          · linarith only [S.tr1 hv0 hp11 hp10 ho11x, hw11a, hv8x, hw8a, hv10x, fastC4_neg_154 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t0 with ho11x | ho11p
                                            · linarith only [S.tr2 hv0 hp10 hp11 ho11p, hw10a, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t4 with ho11x | ho11p
                                              · linarith only [hv6p, S.tr1 hv0 hp11 hp4 ho11x, S.tr2 hv0 hp0 hp11 ho11p, hw5b, hw6b, fastC4_neg_132 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t11 t9 with ho11x | ho11p
                                                · linarith only [S.tr2 hv0 hp4 hp11 ho11p, hv4p, hw5b, hw6b, hv9x, S.tr1 hv0 hp11 hp9 ho11x, fastC4_neg_155 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t11 t6 with ho11x | ho11p
                                                  · have hv11p := S.tr2 hv0 hp9 hp11 ho11p
                                                    have hv11x := S.tr2 hv0 hp11 hp6 ho11x
                                                    obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                    have hl12 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl6]
                                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                                    · rcases le_total t12 t10 with ho12x | ho12p
                                                      · linarith only [hv4p, hv10x, S.tr2 hv0 hp12 hp10 ho12x, hw12a, hv6p, fastC4_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t0 with ho12x | ho12p
                                                        · linarith only [hv6p, hv4p, S.tr1 hv0 hp12 hp0 ho12x, hw12a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t4 with ho12x | ho12p
                                                          · linarith only [hw12a, hv6p, S.tr2 hv0 hp12 hp4 ho12x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t9 with ho12x | ho12p
                                                            · linarith only [S.tr2 hv0 hp12 hp9 ho12x, hw12a, hv9x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t11 with ho12x | ho12p
                                                              · linarith only [S.tr2 hv0 hp12 hp11 ho12x, hw12a, hv11x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t12 t6 with ho12x | ho12p
                                                                · linarith only [S.tr2 hv0 hp12 hp6 ho12x, hw12a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [S.tr1 hv0 hp6 hp12 ho12p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t1 with ho12x | ho12p
                                                      · linarith only [hv4p, h10, S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, hw12a, hv6p, fastC4_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · have hv12p := S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p
                                                        obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t6 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl6, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl13 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl6]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t13 t10 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv6p, hv4p, hv10x, S.tr2 hv0 hp13 hp10 ho13x, hw13a, fastC4_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv6p, hv4p, hv10x, S.tr2 hv0 hp13 hp10 ho13x, hw13a, fastC4_neg_169 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t0 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hv4p, hs13, hw13a, hv6p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv4p, S.tr2 hv0 hp13 hp0 ho13x, hw13a, hv6p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t4 with ho13x | ho13p
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hv6p, S.tr2 hv0 hp13 hp4 ho13x, hw13a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv6p, S.tr2 hv0 hp13 hp4 ho13x, hw13a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t9 with ho13x | ho13p
                                                                · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                  · linarith only [hs13, S.tr1 hv0 hp4 hp13 ho13p, hv4p, fastC4_neg_170 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [S.tr2 hv0 hp13 hp9 ho13x, hw13a, hv9x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t11 with ho13x | ho13p
                                                                  · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                    · linarith only [hs13, S.tr1 hv0 hp9 hp13 ho13p, hv9p, hv4p, fastC4_neg_171 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [S.tr2 hv0 hp13 hp11 ho13x, hw13a, hv11x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t6 with ho13x | ho13p
                                                                    · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                      · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw13a, S.tr2 hv0 hp13 hp6 ho13x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                      · linarith only [hs13, S.tr1 hv0 hp6 hp13 ho13p, hv6p, hv4p, fastC4_neg_71 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw13b, S.tr1 hv0 hp6 hp13 ho13p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t1 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv4p, hs13, hw13a, hv6p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [S.tr2s hv1 hd0 hu hw hp13 hp1 ho13x, hw13a, hw12b, hv12p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t12 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, hw13a, hv6p, hv4p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr2s hv1 hd0 hu hw hp13 hp12 ho13x, hw13a, hw12b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, S.tr1s hv1 hd0 hu hw hp12 hp13 ho13p, hv12p, h01, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp13 ho13p, hv12p, h01, hw5b, hw6b, hw13b, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t8 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv7p, hv8x, S.tr2s hv2 hd0 hu hw hp13 hp8 ho13x, hw13a, hw7b, fastC4_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [hv7p, hv8x, S.tr2s hv2 hd0 hu hw hp13 hp8 ho13x, hw13a, hw7b, fastC4_neg_177 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t3 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, S.tr1s hv2 hd0 hu hw hp8 hp13 ho13p, hw8a, fastC4_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv7p, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, hw13a, hw7b, fastC4_neg_179 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t7 with ho13x | ho13p
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp13 hp7 ho13x, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, hw5b, hw6b, fastC4_neg_180 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp13 hp7 ho13x, hw13a, fastC4_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                                · linarith only [hv8x, hw8a, hs13, S.tr1s hv2 hd0 hu hw hp7 hp13 ho13p, hv7p, fastC4_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hv7p, hv8x, hw8a, hw5b, hw6b, hw13b, S.tr1s hv2 hd0 hu hw hp7 hp13 ho13p, fastC4_neg_181 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t2 with ho13x | ho13p
                                                          · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                            · linarith only [hv5p, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, hw13a, hv6p, hv4p, hw5b, fastC4_neg_172 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [h01, hw5b, hv5p, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, hs13, fastC4_neg_173 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t13 t5 with ho13x | ho13p
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hw5b, S.tr2s hv3 hd0 hu hw hp13 hp5 ho13x, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw5b, S.tr2s hv3 hd0 hu hw hp13 hp5 ho13x, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_174 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases quiet_side S hq (hp13.trans (by ring)) with hs13 | hs13
                                                              · linarith only [hs13, S.tr1s hv3 hd0 hu hw hp5 hp13 ho13p, hw5a, fastC4_neg_175 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp5 hp13 ho13p, hw6b, fastC4_neg_176 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t8 with ho12x | ho12p
                                                      · linarith only [hv7p, hv8x, S.tr2s hv2 hd0 hu hw hp12 hp8 ho12x, hw12a, hw7b, fastC4_neg_167 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t3 with ho12x | ho12p
                                                        · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, hw7b, hv7p, fastC4_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t7 with ho12x | ho12p
                                                          · linarith only [hv8x, hw8a, hw5b, hw6b, hw7b, S.tr2s hv2 hd0 hu hw hp12 hp7 ho12x, S.tr1s hv2 hd0 hu hw hp3 hp12 ho12p, fastC4_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv8x, hw8a, hw5b, hw6b, hw12b, S.tr1s hv2 hd0 hu hw hp7 hp12 ho12p, hv7p, fastC4_neg_136 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t12 t2 with ho12x | ho12p
                                                      · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, hw12a, hv6p, hv4p, hw5b, hv5p, fastC4_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t12 t5 with ho12x | ho12p
                                                        · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp5 ho12x, S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hw5b, fastC4_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp12 ho12p, hw6b, hw12b, fastC4_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [hw7b, hv7p, hw11b, S.tr1 hv0 hp6 hp11 ho11p, fastC4_neg_156 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, hw11a, hv8x, hw8a, fastC4_neg_157 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [hw6b, hw7b, hv7p, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, h01, hw5b, fastC4_neg_158 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t8 with ho11x | ho11p
                                          · linarith only [hv8x, S.tr2s hv2 hd0 hu hw hp11 hp8 ho11x, hw11a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t3 with ho11x | ho11p
                                            · linarith only [hw11a, S.tr1s hv2 hd0 hu hw hp11 hp3 ho11x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t11 t7 with ho11x | ho11p
                                              · linarith only [hw8a, hw5b, hw6b, hw7b, S.tr1s hv2 hd0 hu hw hp11 hp7 ho11x, S.tr2s hv2 hd0 hu hw hp3 hp11 ho11p, hv8x, fastC4_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [hv7p, hw11b, S.tr2s hv2 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_161 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t2 with ho11x | ho11p
                                          · linarith only [hv8x, hw8a, hw5b, hv5p, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, hw11a, fastC4_neg_159 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t5 with ho11x | ho11p
                                            · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, hw2a, hw5b, S.tr2s hv3 hd0 hu hw hp11 hp5 ho11x, fastC4_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hw11b, S.tr1s hv3 hd0 hu hw hp5 hp11 ho11p, hw6b, hw7b, hv7p, fastC4_neg_160 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t4 with ho10x | ho10p
                                        · linarith only [S.tr1 hv0 hp10 hp4 ho10x, S.tr2 hv0 hp0 hp10 ho10p, hw5b, hw6b, hv6p, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t9 with ho10x | ho10p
                                          · linarith only [hw10b, S.tr2 hv0 hp4 hp10 ho10p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t6 with ho10x | ho10p
                                            · linarith only [hw10b, S.tr2 hv0 hp9 hp10 ho10p, hv9p, hv4p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hv4p, hw10b, S.tr1 hv0 hp6 hp10 ho10p, hv6p, fastC4_neg_147 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [h10, S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, hw10a, fastC4_neg_148 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t8 with ho10x | ho10p
                                      · linarith only [hw7b, hv7p, hv8x, S.tr2s hv2 hd0 hu hw hp10 hp8 ho10x, hw10a, hw5b, hw6b, fastC4_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t3 with ho10x | ho10p
                                        · linarith only [hw6b, hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, S.tr1s hv2 hd0 hu hw hp8 hp10 ho10p, hw8a, hw5b, fastC4_neg_152 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t7 with ho10x | ho10p
                                          · linarith only [hw10b, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hv8x, hw8a, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp10 ho10p, hv7p, hv8x, hw8a, hw10b, fastC4_neg_153 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t2 with ho10x | ho10p
                                      · linarith only [hw5b, hv5p, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, hw10a, fastC4_neg_149 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t5 with ho10x | ho10p
                                        · linarith only [hw2a, hw5b, S.tr2s hv3 hd0 hu hw hp10 hp5 ho10x, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, fastC4_neg_150 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hw2a, hw10b, S.tr1s hv3 hd0 hu hw hp5 hp10 ho10p, hv5p, fastC4_neg_55 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hw9b, S.tr1 hv0 hp6 hp9 ho9p, hv6p, hv4p, fastC4_neg_22 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t1 with ho9x | ho9p
                              · linarith only [hw9a, h10, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC4_neg_139 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, h01, hw9b, fastC4_neg_140 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t8 with ho9x | ho9p
                              · linarith only [hv8x, S.tr2s hv2 hd0 hu hw hp9 hp8 ho9x, hw9a, hw5b, hw6b, hw7b, hv7p, fastC4_neg_144 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t3 with ho9x | ho9p
                                · linarith only [hw7b, hv7p, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, S.tr1s hv2 hd0 hu hw hp8 hp9 ho9p, hw8a, hw5b, hw6b, fastC4_neg_145 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t7 with ho9x | ho9p
                                  · linarith only [hw9b, S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, hv8x, hw8a, fastC4_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [hv7p, hv8x, hw8a, hw9b, S.tr2s hv2 hd0 hu hw hp7 hp9 ho9p, fastC4_neg_146 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t2 with ho9x | ho9p
                              · linarith only [hv5p, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, hw9a, hw5b, fastC4_neg_141 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t5 with ho9x | ho9p
                                · linarith only [hw5b, S.tr2s hv3 hd0 hu hw hp9 hp5 ho9x, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC4_neg_142 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp9 ho9p, hw5a, hw9b, fastC4_neg_143 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t7 with ho8x | ho8p
                            · linarith only [hw6b, hw7b, S.tr1s hv2 hd0 hu hw hp8 hp7 ho8x, S.tr2s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, hw5b, fastC4_neg_136 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr2s hv2 hd0 hu hw hp7 hp8 ho8p, hv7p, hw3a, hw8b, fastC4_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, hw8a, hw5b, hv5p, fastC4_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t5 with ho8x | ho8p
                            · linarith only [S.tr2s hv3 hd0 hu hw hp8 hp5 ho8x, S.tr1s hv3 hd0 hu hw hp2 hp8 ho8p, hw2a, hw5b, fastC4_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr1s hv3 hd0 hu hw hp5 hp8 ho8p, hv5p, hw2a, hw8b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · linarith only [hv5p, S.tr2s hv3 hd0 hu hw hp7 hp2 ho7x, hw7a, hv6p, hv4p, hw5b, fastC4_neg_129 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t5 with ho7x | ho7p
                        · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp7 ho7p, hw2a, hw5b, S.tr2s hv3 hd0 hu hw hp7 hp5 ho7x, fastC4_neg_130 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw7b, S.tr1s hv3 hd0 hu hw hp5 hp7 ho7p, hw6b, fastC4_neg_131 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t1 with ho6x | ho6p
                · linarith only [h10, S.tr1s hv1 hd0 hu hw hp6 hp1 ho6x, hw6a, hv5p, hw2a, fastC4_neg_126 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw5b, hw6b, S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, h01, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · linarith only [hw3b, S.tr1s hv2 hd0 hu hw hp6 hp3 ho6x, hw6a, hv5p, hw2a, fastC4_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                · linarith only [hw5b, hw6b, S.tr2s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · linarith only [S.tr2s hv3 hd0 hu hw hp6 hp2 ho6x, hw6a, hv5p, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t5 with ho6x | ho6p
                  · linarith only [S.tr1s hv3 hd0 hu hw hp6 hp5 ho6x, hw6a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv3 hd0 hu hw hp5 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t1 with ho4x | ho4p
        · have hv4x := S.tr1s hv1 hd0 hu hw hp4 hp1 ho4x
          obtain ⟨i, t5, ⟨hw5a, hw5b⟩, hp5⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t1 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl1, hc0, hc1, hu0, hu1, hw1, hN0])
          have hl5 : N0 + (2 + 1 * c + 0 * u + 1 * w) ≤ t5 := by linarith only [hw5a, hl1]
          rcases hall i with hi | hi | hi | hi <;> subst hi
          · rcases le_total t5 t0 with ho5x | ho5p
            · linarith only [S.tr1 hv0 hp5 hp0 ho5x, hw5a, hv4x, hw4a, fastC4_neg_182 hc0 hc1 hd0 hdm hd1 hu hw]
            · have hv5p := S.tr2 hv0 hp0 hp5 ho5p
              obtain ⟨i, t6, ⟨hw6a, hw6b⟩, hp6⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
              have hl6 : N0 + (2 + 0 * c + 0 * u + 1 * w) ≤ t6 := by linarith only [hw6a, hl0]
              rcases hall i with hi | hi | hi | hi <;> subst hi
              · rcases le_total t6 t0 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · have hv6x := S.tr2 hv0 hp6 hp0 ho6x
                    obtain ⟨i, t7, ⟨hw7a, hw7b⟩, hp7⟩ := h (1 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((1 / 2) + 0 * c + 0 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                    have hl7 : N0 + ((5 / 2) + 0 * c + 0 * u + 1 * w) ≤ t7 := by linarith only [hw7a, hl0]
                    rcases hall i with hi | hi | hi | hi <;> subst hi
                    · rcases le_total t7 t6 with ho7x | ho7p
                      · linarith only [hw6b, S.tr1 hv0 hp7 hp6 ho7x, hw7a, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t0 with ho7x | ho7p
                        · linarith only [hw6a, S.tr1 hv0 hp7 hp0 ho7x, S.tr2 hv0 hp6 hp7 ho7p, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t7 t5 with ho7x | ho7p
                          · linarith only [hw7b, S.tr2 hv0 hp0 hp7 ho7p, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw7b, S.tr2 hv0 hp5 hp7 ho7p, hv5p, fastC4_neg_17 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t4 with ho7x | ho7p
                      · linarith only [h10, hv4x, S.tr1s hv1 hd0 hu hw hp7 hp4 ho7x, hw7a, fastC4_neg_18 hc0 hc1 hd0 hdm hd1 hu hw]
                      · rcases le_total t7 t1 with ho7x | ho7p
                        · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp7 ho7p, hw4a, h10, S.tr1s hv1 hd0 hu hw hp7 hp1 ho7x, fastC4_neg_189 hc0 hc1 hd0 hdm hd1 hu hw]
                        · linarith only [hw7b, S.tr2s hv1 hd0 hu hw hp1 hp7 ho7p, h01, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t3 with ho7x | ho7p
                      · linarith only [S.tr1s hv2 hd0 hu hw hp7 hp3 ho7x, hw7a, hw3b, fastC4_neg_20 hc0 hc1 hd0 hdm hd1 hu hw]
                      · linarith only [hw7b, S.tr2s hv2 hd0 hu hw hp3 hp7 ho7p, hw3a, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                    · rcases le_total t7 t2 with ho7x | ho7p
                      · have hv7x := S.tr2s hv3 hd0 hu hw hp7 hp2 ho7x
                        obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                        have hl8 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl7]
                        rcases hall i with hi | hi | hi | hi <;> subst hi
                        · rcases le_total t8 t6 with ho8x | ho8p
                          · have hv8x := S.tr1 hv0 hp8 hp6 ho8x
                            obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                            have hl9 : N0 + ((1 / 2) + 2 * c + 2 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl8]
                            rcases hall i with hi | hi | hi | hi <;> subst hi
                            · rcases le_total t9 t8 with ho9x | ho9p
                              · linarith only [hw9a, S.tr2 hv0 hp9 hp8 ho9x, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t6 with ho9x | ho9p
                                · linarith only [hw9b, S.tr1 hv0 hp8 hp9 ho9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t0 with ho9x | ho9p
                                  · linarith only [S.tr2 hv0 hp6 hp9 ho9p, hv8x, hw9b, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t5 with ho9x | ho9p
                                    · linarith only [hw9b, S.tr2 hv0 hp0 hp9 ho9p, hw6b, hv8x, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hv5p, hw6b, hv8x, hw9b, S.tr2 hv0 hp5 hp9 ho9p, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t4 with ho9x | ho9p
                              · have hv9x := S.tr2s hv1 hd0 hu hw hp9 hp4 ho9x
                                obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl10 : N0 + ((1 / 2) + 2 * c + 0 * u + 1 * w) ≤ t10 := by linarith only [hw10a, hl8]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t10 t8 with ho10x | ho10p
                                  · linarith only [S.tr2 hv0 hp10 hp8 ho10x, hw10a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t6 with ho10x | ho10p
                                    · linarith only [S.tr1 hv0 hp8 hp10 ho10p, hw10b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t0 with ho10x | ho10p
                                      · linarith only [hw10b, S.tr2 hv0 hp6 hp10 ho10p, hv8x, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t10 t5 with ho10x | ho10p
                                        · linarith only [hv8x, hw10b, S.tr2 hv0 hp0 hp10 ho10p, hw6b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [S.tr2 hv0 hp5 hp10 ho10p, hv5p, hw6b, hv8x, hw10b, fastC4_neg_64 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t9 with ho10x | ho10p
                                  · linarith only [hv9x, S.tr1s hv1 hd0 hu hw hp10 hp9 ho10x, hw10a, hw8a, hw7a, h10, hv4x, fastC4_neg_193 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t4 with ho10x | ho10p
                                    · linarith only [hw10b, S.tr2s hv1 hd0 hu hw hp9 hp10 ho10p, hw9a, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t10 t1 with ho10x | ho10p
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp10 ho10p, hw4a, hw6b, hv8x, hw10b, fastC4_neg_194 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, h01, hw6b, hv8x, hw10b, fastC4_neg_67 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t3 with ho10x | ho10p
                                  · have hv10x := S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x
                                    obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                    have hl11 : N0 + (2 + 1 * c + 1 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl0]
                                    rcases hall i with hi | hi | hi | hi <;> subst hi
                                    · rcases le_total t11 t8 with ho11x | ho11p
                                      · linarith only [hw11a, hw6b, hv8x, S.tr2 hv0 hp11 hp8 ho11x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t6 with ho11x | ho11p
                                        · linarith only [hw11a, hw6b, S.tr1 hv0 hp11 hp6 ho11x, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t0 with ho11x | ho11p
                                          · linarith only [hw7a, S.tr1 hv0 hp11 hp0 ho11x, S.tr2 hv0 hp6 hp11 ho11p, hv8x, hw8a, fastC4_neg_196 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t11 t5 with ho11x | ho11p
                                            · linarith only [hw11b, S.tr2 hv0 hp0 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [hw11b, S.tr2 hv0 hp5 hp11 ho11p, hw5a, hv4x, hw4a, fastC4_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t9 with ho11x | ho11p
                                      · linarith only [S.tr1s hv1 hd0 hu hw hp11 hp9 ho11x, hw11a, h10, hv4x, hv9x, fastC4_neg_197 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t4 with ho11x | ho11p
                                        · linarith only [h10, hv4x, S.tr1s hv1 hd0 hu hw hp11 hp4 ho11x, hw11a, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t11 t1 with ho11x | ho11p
                                          · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp11 ho11p, hw4a, h10, S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x, fastC4_neg_198 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h01, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t10 with ho11x | ho11p
                                      · linarith only [hw11a, hw3b, hv10x, S.tr1s hv2 hd0 hu hw hp11 hp10 ho11x, fastC4_neg_168 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t3 with ho11x | ho11p
                                        · linarith only [hw3b, S.tr1s hv2 hd0 hu hw hp11 hp3 ho11x, S.tr2s hv2 hd0 hu hw hp10 hp11 ho11p, hw10a, hw8a, hw7a, fastC4_neg_70 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · have hv11p := S.tr2s hv2 hd0 hu hw hp3 hp11 ho11p
                                          obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 0 * c + 3 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                          have hl12 : N0 + (2 + 0 * c + 3 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl0]
                                          rcases hall i with hi | hi | hi | hi <;> subst hi
                                          · rcases le_total t12 t8 with ho12x | ho12p
                                            · linarith only [hw12a, hw6b, hv8x, S.tr2 hv0 hp12 hp8 ho12x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t6 with ho12x | ho12p
                                              · have hv12p := S.tr1 hv0 hp8 hp12 ho12p
                                                have hv12x := S.tr1 hv0 hp12 hp6 ho12x
                                                obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + (-1) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + ((3 / 4) + (-1 / 2) * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                have hl13 : N0 + ((11 / 4) + (-1 / 2) * c + 1 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl0]
                                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                                · rcases le_total t13 t8 with ho13x | ho13p
                                                  · linarith only [hv8x, S.tr2 hv0 hp13 hp8 ho13x, hw13a, hw6b, fastC4_neg_206 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t12 with ho13x | ho13p
                                                    · linarith only [hv12x, S.tr1 hv0 hp13 hp12 ho13x, hw13a, hw6b, fastC4_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t13 t6 with ho13x | ho13p
                                                      · linarith only [hw6b, S.tr1 hv0 hp13 hp6 ho13x, S.tr2 hv0 hp12 hp13 ho13p, hv12p, hw8a, hw7a, fastC4_neg_207 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t13 t0 with ho13x | ho13p
                                                        · linarith only [hv8x, hw8a, hw7a, S.tr1 hv0 hp13 hp0 ho13x, S.tr2 hv0 hp6 hp13 ho13p, fastC4_neg_72 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t13 t5 with ho13x | ho13p
                                                          · have hv13p := S.tr2 hv0 hp0 hp13 ho13p
                                                            have hv13x := S.tr1 hv0 hp13 hp5 ho13x
                                                            obtain ⟨i, t14, ⟨hw14a, hw14b⟩, hp14⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t3 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl3, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl14 : N0 + (1 + 2 * c + 0 * u + 1 * w) ≤ t14 := by linarith only [hw14a, hl3]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t14 t8 with ho14x | ho14p
                                                              · linarith only [hw10a, S.tr2 hv0 hp14 hp8 ho14x, hw14a, hv10x, fastC4_neg_213 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t12 with ho14x | ho14p
                                                                · have hv14p := S.tr1 hv0 hp8 hp14 ho14p
                                                                  have hv14x := S.tr1 hv0 hp14 hp12 ho14x
                                                                  obtain ⟨i, t15, ⟨hw15a, hw15b⟩, hp15⟩ := h (1 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t11 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl11, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                  have hl15 : N0 + (1 + 2 * c + 1 * u + 1 * w) ≤ t15 := by linarith only [hw15a, hl11]
                                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                  · rcases le_total t15 t8 with ho15x | ho15p
                                                                    · linarith only [hw3a, hw6b, hv8x, S.tr2 hv0 hp15 hp8 ho15x, hw15a, hv11p, fastC4_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t14 with ho15x | ho15p
                                                                      · linarith only [hw15a, hv11p, hw3a, hw6b, hv12x, hv14x, S.tr2 hv0 hp15 hp14 ho15x, fastC4_neg_221 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t12 with ho15x | ho15p
                                                                        · linarith only [hv10x, hw10a, hw8a, hw7a, hw6b, hv12x, S.tr1 hv0 hp15 hp12 ho15x, hw15a, hv11p, fastC4_neg_222 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · rcases le_total t15 t6 with ho15x | ho15p
                                                                          · linarith only [hw8a, hw7a, hw6b, S.tr1 hv0 hp15 hp6 ho15x, S.tr2 hv0 hp12 hp15 ho15p, hv12p, fastC4_neg_223 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                          · rcases le_total t15 t0 with ho15x | ho15p
                                                                            · linarith only [S.tr1 hv0 hp15 hp0 ho15x, S.tr2 hv0 hp6 hp15 ho15p, hv8x, hw8a, hw7a, fastC4_neg_224 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                            · rcases le_total t15 t13 with ho15x | ho15p
                                                                              · linarith only [S.tr2 hv0 hp0 hp15 ho15p, hw13b, S.tr1 hv0 hp15 hp13 ho15x, fastC4_neg_92 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                              · rcases le_total t15 t5 with ho15x | ho15p
                                                                                · have hv15p := S.tr2 hv0 hp13 hp15 ho15p
                                                                                  have hv15x := S.tr1 hv0 hp15 hp5 ho15x
                                                                                  obtain ⟨i, t16, ⟨hw16a, hw16b⟩, hp16⟩ := h (0 * c + 0 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 3 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                                  have hl16 : N0 + ((1 / 2) + 2 * c + 3 * u + 1 * w) ≤ t16 := by linarith only [hw16a, hl8]
                                                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                                  · rcases le_total t16 t8 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [S.tr2 hv0 hp16 hp8 ho16x, hw16a, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv8x, S.tr2 hv0 hp16 hp8 ho16x, hs16, h01, hw6b, fastC4_neg_229 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t14 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw8a, hw7a, hw12b, hv14x, S.tr2 hv0 hp16 hp14 ho16x, S.tr1 hv0 hp8 hp16 ho16p, fastC4_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv12x, hv14x, S.tr2 hv0 hp16 hp14 ho16x, hs16, hv4x, hw4a, hw6b, fastC4_neg_230 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t12 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hw6b, hv12x, S.tr2 hv0 hp16 hp12 ho16x, S.tr1 hv0 hp14 hp16 ho16p, hv14p, hw8a, hw7a, fastC4_neg_231 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hv4x, hw4a, hw6b, hv12x, S.tr2 hv0 hp16 hp12 ho16x, hs16, fastC4_neg_232 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t16 t6 with ho16x | ho16p
                                                                                          · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                            · linarith only [hw16b, S.tr1 hv0 hp12 hp16 ho16p, hv12p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hw4a, hw6b, hv8x, hw16b, hs16, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t16 t0 with ho16x | ho16p
                                                                                            · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                              · linarith only [hw16b, S.tr2 hv0 hp6 hp16 ho16p, hv8x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hw16b, S.tr2 hv0 hp6 hp16 ho16p, hv8x, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t16 t13 with ho16x | ho16p
                                                                                              · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                · linarith only [S.tr2 hv0 hp0 hp16 ho16p, hw6b, hv8x, hw16b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [S.tr2 hv0 hp16 hp13 ho16x, hs16, hw5b, hv13x, fastC4_neg_233 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases le_total t16 t15 with ho16x | ho16p
                                                                                                · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                  · linarith only [hs16, S.tr1 hv0 hp13 hp16 ho16p, hv13p, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                  · linarith only [S.tr2 hv0 hp16 hp15 ho16x, hs16, hw5b, hv15x, fastC4_neg_234 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · rcases le_total t16 t5 with ho16x | ho16p
                                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                    · linarith only [S.tr1 hv0 hp15 hp16 ho16p, hv15p, hv13p, hs16, fastC4_neg_78 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                    · linarith only [hv13p, hw6b, hv8x, hw16b, S.tr1 hv0 hp15 hp16 ho16p, hv15p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                  · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                                    · linarith only [S.tr1 hv0 hp5 hp16 ho16p, hv13x, hv13p, hs16, fastC4_neg_73 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                    · linarith only [hw4a, hw6b, hv8x, hw16b, hs16, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t9 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · have hv16x := S.tr2s hv1 hd0 hu hw hp16 hp9 ho16x
                                                                                        obtain ⟨i, t17, ⟨hw17a, hw17b⟩, hp17⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                                                        have hl17 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t17 := by linarith only [hw17a, hl8]
                                                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                                                        · rcases le_total t17 t8 with ho17x | ho17p
                                                                                          · linarith only [hw17a, S.tr2 hv0 hp17 hp8 ho17x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t14 with ho17x | ho17p
                                                                                            · linarith only [hw6b, hv12x, hv14x, S.tr2 hv0 hp17 hp14 ho17x, S.tr1 hv0 hp8 hp17 ho17p, hw8a, hw7a, fastC4_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t17 t12 with ho17x | ho17p
                                                                                              · linarith only [hv14p, hw17b, S.tr1 hv0 hp14 hp17 ho17p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases le_total t17 t6 with ho17x | ho17p
                                                                                                · linarith only [hv12p, hw17b, S.tr1 hv0 hp12 hp17 ho17p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · rcases le_total t17 t0 with ho17x | ho17p
                                                                                                  · linarith only [hv8x, hw17b, S.tr2 hv0 hp6 hp17 ho17p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                  · rcases le_total t17 t13 with ho17x | ho17p
                                                                                                    · linarith only [hw17b, S.tr2 hv0 hp0 hp17 ho17p, hw6b, hv8x, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                    · rcases le_total t17 t15 with ho17x | ho17p
                                                                                                      · linarith only [hv8x, hw17b, S.tr1 hv0 hp13 hp17 ho17p, hv13p, hw6b, fastC4_neg_107 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                      · rcases le_total t17 t5 with ho17x | ho17p
                                                                                                        · linarith only [hv15p, hv13p, hw6b, hv8x, hw17b, S.tr1 hv0 hp15 hp17 ho17p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                        · linarith only [hv13x, hv13p, hw6b, hv8x, hw17b, S.tr2 hv0 hp5 hp17 ho17p, fastC4_neg_108 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t17 t16 with ho17x | ho17p
                                                                                          · linarith only [S.tr1s hv1 hd0 hu hw hp17 hp16 ho17x, hw17a, hw9b, hv16x, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t9 with ho17x | ho17p
                                                                                            · linarith only [hw9b, S.tr1s hv1 hd0 hu hw hp17 hp9 ho17x, S.tr2s hv1 hd0 hu hw hp16 hp17 ho17p, hw16a, fastC4_neg_89 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t17 t4 with ho17x | ho17p
                                                                                              · linarith only [hw17b, S.tr2s hv1 hd0 hu hw hp9 hp17 ho17p, hv16x, hw16a, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · rcases le_total t17 t1 with ho17x | ho17p
                                                                                                · linarith only [hw16a, hw17b, S.tr2s hv1 hd0 hu hw hp4 hp17 ho17p, hv9x, hv16x, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                                · linarith only [hv8x, hw17b, S.tr2s hv1 hd0 hu hw hp1 hp17 ho17p, h01, hw6b, fastC4_neg_65 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t17 t10 with ho17x | ho17p
                                                                                          · linarith only [hw17a, hw8a, hw7a, hw6b, hv12x, hv14x, hw14a, hv10x, S.tr2s hv2 hd0 hu hw hp17 hp10 ho17x, fastC4_neg_238 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t3 with ho17x | ho17p
                                                                                            · linarith only [hw7a, hw11b, hv11p, S.tr2s hv2 hd0 hu hw hp17 hp3 ho17x, S.tr1s hv2 hd0 hu hw hp10 hp17 ho17p, hw10a, hw8a, fastC4_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · rcases le_total t17 t11 with ho17x | ho17p
                                                                                              · linarith only [hw11b, S.tr2s hv2 hd0 hu hw hp17 hp11 ho17x, S.tr1s hv2 hd0 hu hw hp3 hp17 ho17p, hw3a, fastC4_neg_239 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                              · linarith only [hv14p, hw17b, S.tr1s hv2 hd0 hu hw hp11 hp17 ho17p, hv11p, hw14b, fastC4_neg_52 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases le_total t17 t7 with ho17x | ho17p
                                                                                          · linarith only [hw8a, S.tr2s hv3 hd0 hu hw hp17 hp7 ho17x, hw17a, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · rcases le_total t17 t2 with ho17x | ho17p
                                                                                            · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp17 hp2 ho17x, S.tr1s hv3 hd0 hu hw hp7 hp17 ho17p, hw7a, fastC4_neg_237 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                            · linarith only [hv8x, hw17b, S.tr1s hv3 hd0 hu hw hp2 hp17 ho17p, hw2a, hw6b, fastC4_neg_111 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [S.tr2s hv1 hd0 hu hw hp16 hp9 ho16x, hs16, hv4x, hv9x, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t4 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp16 hp4 ho16x, S.tr1s hv1 hd0 hu hw hp9 hp16 ho16p, hw9a, hw8a, hw7a, h10, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp16 hp4 ho16x, hs16, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t1 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hw16b, S.tr1s hv1 hd0 hu hw hp4 hp16 ho16p, hw4a, hw6b, hv8x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw16b, S.tr1s hv1 hd0 hu hw hp4 hp16 ho16p, hw4a, hw6b, hv8x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hw4a, hw6b, hv8x, hw16b, S.tr2s hv1 hd0 hu hw hp1 hp16 ho16p, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw4a, hw6b, hv8x, hw16b, hs16, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t10 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hw10b, S.tr2s hv2 hd0 hu hw hp16 hp10 ho16x, hw16a, fastC4_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [h01, hw11b, hv11p, hv10x, S.tr2s hv2 hd0 hu hw hp16 hp10 ho16x, hs16, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t3 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw11b, hv11p, S.tr2s hv2 hd0 hu hw hp16 hp3 ho16x, S.tr1s hv2 hd0 hu hw hp10 hp16 ho16p, hw10a, hw8a, hw7a, fastC4_neg_235 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hv11p, S.tr2s hv2 hd0 hu hw hp16 hp3 ho16x, hs16, h01, hw11b, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases le_total t16 t11 with ho16x | ho16p
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp11 ho16x, S.tr1s hv2 hd0 hu hw hp3 hp16 ho16p, hw3a, hw11b, fastC4_neg_236 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [S.tr2s hv2 hd0 hu hw hp16 hp11 ho16x, S.tr1s hv2 hd0 hu hw hp3 hp16 ho16p, hw3a, hw11b, fastC4_neg_236 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                          · linarith only [hs16, S.tr1s hv2 hd0 hu hw hp11 hp16 ho16p, hw11a, fastC4_neg_178 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                          · linarith only [hw16b, S.tr1s hv2 hd0 hu hw hp11 hp16 ho16p, hv11p, hw14b, hv14p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                  · rcases le_total t16 t7 with ho16x | ho16p
                                                                                    · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                      · linarith only [hw8a, S.tr2s hv3 hd0 hu hw hp16 hp7 ho16x, hw16a, fastC4_neg_2 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · linarith only [hv7x, S.tr2s hv3 hd0 hu hw hp16 hp7 ho16x, hs16, h01, hw2b, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                    · rcases le_total t16 t2 with ho16x | ho16p
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp2 ho16x, S.tr1s hv3 hd0 hu hw hp7 hp16 ho16p, hw7a, hw2b, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [S.tr2s hv3 hd0 hu hw hp16 hp2 ho16x, S.tr1s hv3 hd0 hu hw hp7 hp16 ho16p, hw7a, hw2b, fastC4_neg_79 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                      · rcases quiet_side S hq (hp16.trans (by ring)) with hs16 | hs16
                                                                                        · linarith only [hw16b, S.tr1s hv3 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, hv8x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                        · linarith only [hw16b, S.tr1s hv3 hd0 hu hw hp2 hp16 ho16p, hw2a, hw6b, hv8x, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                                · linarith only [S.tr2 hv0 hp5 hp15 ho15p, hv13x, hv13p, hw11b, hw15b, fastC4_neg_225 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t15 t9 with ho15x | ho15p
                                                                    · linarith only [hv9x, S.tr1s hv1 hd0 hu hw hp15 hp9 ho15x, hw15a, hv11p, hw3a, h10, hv4x, fastC4_neg_226 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t4 with ho15x | ho15p
                                                                      · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp15 hp4 ho15x, S.tr2s hv1 hd0 hu hw hp9 hp15 ho15p, hw9a, hw8a, hw7a, h10, fastC4_neg_94 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t1 with ho15x | ho15p
                                                                        · linarith only [S.tr2s hv1 hd0 hu hw hp4 hp15 ho15p, hw4a, h10, S.tr1s hv1 hd0 hu hw hp15 hp1 ho15x, fastC4_neg_227 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [h01, hw11b, hw15b, S.tr2s hv1 hd0 hu hw hp1 hp15 ho15p, fastC4_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t15 t10 with ho15x | ho15p
                                                                    · linarith only [hw15a, hv11p, hv10x, S.tr1s hv2 hd0 hu hw hp15 hp10 ho15x, fastC4_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t3 with ho15x | ho15p
                                                                      · linarith only [hw15a, hv11p, S.tr2s hv2 hd0 hu hw hp15 hp3 ho15x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t15 t11 with ho15x | ho15p
                                                                        · linarith only [hw15a, S.tr2s hv2 hd0 hu hw hp15 hp11 ho15x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hw15b, S.tr1s hv2 hd0 hu hw hp11 hp15 ho15p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t15 t7 with ho15x | ho15p
                                                                    · linarith only [hv10x, hw10a, hw8a, S.tr2s hv3 hd0 hu hw hp15 hp7 ho15x, hw15a, hv11p, fastC4_neg_228 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t15 t2 with ho15x | ho15p
                                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp15 ho15p, hw7a, hw2b, S.tr2s hv3 hd0 hu hw hp15 hp2 ho15x, fastC4_neg_97 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · linarith only [hw2a, hw11b, hw15b, S.tr1s hv3 hd0 hu hw hp2 hp15 ho15p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t6 with ho14x | ho14p
                                                                  · linarith only [hw7a, hw6b, S.tr1 hv0 hp14 hp6 ho14x, S.tr2 hv0 hp12 hp14 ho14p, hv12p, hw8a, fastC4_neg_214 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t14 t0 with ho14x | ho14p
                                                                    · linarith only [S.tr2 hv0 hp6 hp14 ho14p, hv8x, hw8a, hw7a, S.tr1 hv0 hp14 hp0 ho14x, fastC4_neg_196 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t14 t13 with ho14x | ho14p
                                                                      · linarith only [S.tr2 hv0 hp0 hp14 ho14p, hw13b, S.tr1 hv0 hp14 hp13 ho14x, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t14 t5 with ho14x | ho14p
                                                                        · linarith only [hw11b, hv11p, hw14b, S.tr2 hv0 hp13 hp14 ho14p, hv13p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hv11p, hw14b, S.tr2 hv0 hp5 hp14 ho14p, hv13x, hv13p, hw11b, fastC4_neg_215 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t9 with ho14x | ho14p
                                                              · linarith only [hv8x, hw9b, S.tr1s hv1 hd0 hu hw hp14 hp9 ho14x, hw14a, hw3a, hw6b, fastC4_neg_216 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t4 with ho14x | ho14p
                                                                · linarith only [S.tr2s hv1 hd0 hu hw hp9 hp14 ho14p, hw9a, hw8a, hw7a, h10, hv4x, S.tr1s hv1 hd0 hu hw hp14 hp4 ho14x, fastC4_neg_35 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t1 with ho14x | ho14p
                                                                  · linarith only [hw4a, h10, S.tr1s hv1 hd0 hu hw hp14 hp1 ho14x, S.tr2s hv1 hd0 hu hw hp4 hp14 ho14p, fastC4_neg_198 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [h01, hw11b, hv11p, hw14b, S.tr2s hv1 hd0 hu hw hp1 hp14 ho14p, fastC4_neg_133 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t10 with ho14x | ho14p
                                                              · linarith only [hw14a, hv10x, S.tr1s hv2 hd0 hu hw hp14 hp10 ho14x, fastC4_neg_218 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t3 with ho14x | ho14p
                                                                · linarith only [S.tr1s hv2 hd0 hu hw hp14 hp3 ho14x, S.tr2s hv2 hd0 hu hw hp10 hp14 ho14p, hw10a, hw8a, hw7a, hw11b, hv11p, fastC4_neg_219 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t14 t11 with ho14x | ho14p
                                                                  · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp14 ho14p, hw14b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hv11p, hw14b, S.tr2s hv2 hd0 hu hw hp11 hp14 ho14p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t14 t7 with ho14x | ho14p
                                                              · linarith only [hw14a, hv10x, hw10a, hw8a, S.tr2s hv3 hd0 hu hw hp14 hp7 ho14x, fastC4_neg_217 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t14 t2 with ho14x | ho14p
                                                                · linarith only [hw7a, hw2b, S.tr2s hv3 hd0 hu hw hp14 hp2 ho14x, S.tr1s hv3 hd0 hu hw hp7 hp14 ho14p, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw2a, hw11b, hv11p, hw14b, S.tr1s hv3 hd0 hu hw hp2 hp14 ho14p, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · linarith only [hv4x, hw4a, hw13b, S.tr2 hv0 hp5 hp13 ho13p, hw5a, fastC4_neg_208 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t13 t9 with ho13x | ho13p
                                                  · linarith only [hv4x, hv9x, S.tr1s hv1 hd0 hu hw hp13 hp9 ho13x, hw13a, h10, fastC4_neg_209 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t4 with ho13x | ho13p
                                                    · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp13 hp4 ho13x, hw13a, h10, fastC4_neg_210 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t13 t1 with ho13x | ho13p
                                                      · linarith only [h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, S.tr2s hv1 hd0 hu hw hp4 hp13 ho13p, hw4a, fastC4_neg_211 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, h01, fastC4_neg_102 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t13 t10 with ho13x | ho13p
                                                  · linarith only [hw11b, hv11p, hv10x, S.tr1s hv2 hd0 hu hw hp13 hp10 ho13x, hw13a, fastC4_neg_212 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t3 with ho13x | ho13p
                                                    · linarith only [hv11p, S.tr2s hv2 hd0 hu hw hp13 hp3 ho13x, hw13a, hw11b, fastC4_neg_58 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t13 t11 with ho13x | ho13p
                                                      · linarith only [hw11b, S.tr2s hv2 hd0 hu hw hp13 hp11 ho13x, S.tr1s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, fastC4_neg_56 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw13b, S.tr1s hv2 hd0 hu hw hp11 hp13 ho13p, hv11p, hw3a, fastC4_neg_105 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t13 t7 with ho13x | ho13p
                                                  · linarith only [hv7x, S.tr2s hv3 hd0 hu hw hp13 hp7 ho13x, hw13a, hw2b, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t13 t2 with ho13x | ho13p
                                                    · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, S.tr1s hv3 hd0 hu hw hp7 hp13 ho13p, hw7a, fastC4_neg_54 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_104 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t0 with ho12x | ho12p
                                                · linarith only [S.tr2 hv0 hp6 hp12 ho12p, hv8x, hw8a, hw7a, S.tr1 hv0 hp12 hp0 ho12x, fastC4_neg_201 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t12 t5 with ho12x | ho12p
                                                  · linarith only [S.tr2 hv0 hp0 hp12 ho12p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [hw4a, hw12b, S.tr2 hv0 hp5 hp12 ho12p, hw5a, hv4x, fastC4_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t9 with ho12x | ho12p
                                            · linarith only [hv4x, hv9x, S.tr1s hv1 hd0 hu hw hp12 hp9 ho12x, hw12a, h10, fastC4_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t4 with ho12x | ho12p
                                              · linarith only [hw7a, h10, hv4x, S.tr1s hv1 hd0 hu hw hp12 hp4 ho12x, S.tr2s hv1 hd0 hu hw hp9 hp12 ho12p, hw9a, hw8a, fastC4_neg_41 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t1 with ho12x | ho12p
                                                · linarith only [S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp4 hp12 ho12p, hw4a, h10, fastC4_neg_202 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, h01, hw12b, fastC4_neg_42 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t10 with ho12x | ho12p
                                            · linarith only [hv10x, S.tr2s hv2 hd0 hu hw hp12 hp10 ho12x, hw12a, hw11b, hv11p, fastC4_neg_204 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t3 with ho12x | ho12p
                                              · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, hw11b, hv11p, fastC4_neg_204 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t12 t11 with ho12x | ho12p
                                                · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp11 ho12x, S.tr1s hv2 hd0 hu hw hp3 hp12 ho12p, hw3a, hw11b, fastC4_neg_137 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · linarith only [S.tr1s hv2 hd0 hu hw hp11 hp12 ho12p, hw11a, hw12b, fastC4_neg_205 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t12 t7 with ho12x | ho12p
                                            · linarith only [hv8x, hw8a, S.tr2s hv3 hd0 hu hw hp12 hp7 ho12x, hw12a, hw6b, fastC4_neg_203 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t12 t2 with ho12x | ho12p
                                              · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, S.tr1s hv3 hd0 hu hw hp7 hp12 ho12p, hw7a, hw2b, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hw12b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t11 t7 with ho11x | ho11p
                                      · linarith only [hw8a, S.tr2s hv3 hd0 hu hw hp11 hp7 ho11x, hw11a, hw6b, hv8x, fastC4_neg_199 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t11 t2 with ho11x | ho11p
                                        · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp11 ho11p, hw7a, hw2b, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_38 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv7x, hw7a, hw11b, S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, fastC4_neg_200 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hw3a, hw6b, hv8x, hw10b, fastC4_neg_46 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t10 t7 with ho10x | ho10p
                                  · linarith only [hw8a, S.tr2s hv3 hd0 hu hw hp10 hp7 ho10x, hw10a, fastC4_neg_5 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t10 t2 with ho10x | ho10p
                                    · linarith only [hw7a, hw2b, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, S.tr1s hv3 hd0 hu hw hp7 hp10 ho10p, fastC4_neg_44 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, hw2a, hw6b, hv8x, hw10b, fastC4_neg_69 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t1 with ho9x | ho9p
                                · linarith only [hw4a, hw6b, hv8x, hw9b, S.tr1s hv1 hd0 hu hw hp4 hp9 ho9p, fastC4_neg_57 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw6b, hv8x, hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, hv4x, hw4a, fastC4_neg_192 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t3 with ho9x | ho9p
                              · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hw9a, hw8a, hw7a, fastC4_neg_31 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw3a, hw6b, hv8x, hw9b, S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, fastC4_neg_32 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t9 t7 with ho9x | ho9p
                              · linarith only [hw9a, hw8a, S.tr2s hv3 hd0 hu hw hp9 hp7 ho9x, fastC4_neg_28 hc0 hc1 hd0 hdm hd1 hu hw]
                              · rcases le_total t9 t2 with ho9x | ho9p
                                · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, S.tr1s hv3 hd0 hu hw hp7 hp9 ho9p, hw7a, fastC4_neg_29 hc0 hc1 hd0 hdm hd1 hu hw]
                                · linarith only [hw2a, hw6b, hv8x, hw9b, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, fastC4_neg_30 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [hw6a, S.tr1 hv0 hp8 hp0 ho8x, S.tr2 hv0 hp6 hp8 ho8p, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t5 with ho8x | ho8p
                              · linarith only [S.tr2 hv0 hp0 hp8 ho8p, hw2b, hv7x, hw8b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [hw8b, S.tr2 hv0 hp5 hp8 ho8p, hw5a, hv4x, hw4a, hw2b, hv7x, fastC4_neg_190 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t4 with ho8x | ho8p
                          · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp8 hp4 ho8x, hw8a, hw7a, h10, fastC4_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp4 hp8 ho8p, hw4a, h10, fastC4_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hw2b, hv7x, hw8b, S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t3 with ho8x | ho8p
                          · linarith only [S.tr1s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, hw7a, hw3b, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [hw2b, hv7x, hw8b, S.tr2s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t7 with ho8x | ho8p
                          · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t2 with ho8x | ho8p
                            · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [hv7x, hw8b, S.tr2s hv3 hd0 hu hw hp2 hp8 ho8p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                      · have hv7p := S.tr1s hv3 hd0 hu hw hp2 hp7 ho7p
                        obtain ⟨i, t8, ⟨hw8a, hw8b⟩, hp8⟩ := h (1 * c + 3 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t7 + (0 + 1 * c + 0 * u + 0 * w)) (by linarith only [hl7, hc0, hc1, hu0, hu1, hw1, hN0])
                        have hl8 : N0 + ((3 / 2) + 1 * c + 0 * u + 1 * w) ≤ t8 := by linarith only [hw8a, hl7]
                        rcases hall i with hi | hi | hi | hi <;> subst hi
                        · rcases le_total t8 t6 with ho8x | ho8p
                          · linarith only [hw2a, hw6b, S.tr1 hv0 hp8 hp6 ho8x, hw8a, hv7p, fastC4_neg_220 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t0 with ho8x | ho8p
                            · linarith only [S.tr1 hv0 hp8 hp0 ho8x, hw8a, hv7p, hw2a, fastC4_neg_90 hc0 hc1 hd0 hdm hd1 hu hw]
                            · rcases le_total t8 t5 with ho8x | ho8p
                              · have hv8p := S.tr2 hv0 hp0 hp8 ho8p
                                have hv8x := S.tr1 hv0 hp8 hp5 ho8x
                                obtain ⟨i, t9, ⟨hw9a, hw9b⟩, hp9⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t1 + ((3 / 4) + (-3 / 2) * c + 0 * u + 0 * w)) (by linarith only [hl1, hc0, hc1, hu0, hu1, hw1, hN0])
                                have hl9 : N0 + ((11 / 4) + (-3 / 2) * c + 0 * u + 1 * w) ≤ t9 := by linarith only [hw9a, hl1]
                                rcases hall i with hi | hi | hi | hi <;> subst hi
                                · rcases le_total t9 t6 with ho9x | ho9p
                                  · linarith only [hv8x, hv8p, hw6b, S.tr1 hv0 hp9 hp6 ho9x, hw9a, hw5b, fastC4_neg_240 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t0 with ho9x | ho9p
                                    · linarith only [hv8p, S.tr1 hv0 hp9 hp0 ho9x, hw9a, hw5b, hv8x, fastC4_neg_240 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · rcases le_total t9 t8 with ho9x | ho9p
                                      · have hv9p := S.tr2 hv0 hp0 hp9 ho9p
                                        have hv9x := S.tr2 hv0 hp9 hp8 ho9x
                                        obtain ⟨i, t10, ⟨hw10a, hw10b⟩, hp10⟩ := h (1 * c + (-3) * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t1 + ((3 / 4) + (7 / 2) * c + 0 * u + (-1) * w)) (by linarith only [hl1, hc0, hc1, hu0, hu1, hw1, hN0])
                                        have hl10 : N0 + ((11 / 4) + (7 / 2) * c + 0 * u + 0 * w) ≤ t10 := by linarith only [hw10a, hl1]
                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                        · rcases le_total t10 t6 with ho10x | ho10p
                                          · linarith only [hw5b, hv8x, hv8p, hw6b, S.tr1 hv0 hp10 hp6 ho10x, hw10a, fastC4_neg_247 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t0 with ho10x | ho10p
                                            · linarith only [S.tr1 hv0 hp10 hp0 ho10x, hw10a, hw5b, hv8x, hv8p, fastC4_neg_247 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · rcases le_total t10 t9 with ho10x | ho10p
                                              · linarith only [h10, hw5b, hv8x, hv9x, S.tr1 hv0 hp10 hp9 ho10x, S.tr2 hv0 hp0 hp10 ho10p, fastC4_neg_248 hc0 hc1 hd0 hdm hd1 hu hw]
                                              · rcases le_total t10 t8 with ho10x | ho10p
                                                · have hv10p := S.tr2 hv0 hp9 hp10 ho10p
                                                  have hv10x := S.tr2 hv0 hp10 hp8 ho10x
                                                  obtain ⟨i, t11, ⟨hw11a, hw11b⟩, hp11⟩ := h (0 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 2 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                  have hl11 : N0 + ((1 / 2) + 2 * c + 2 * u + 1 * w) ≤ t11 := by linarith only [hw11a, hl8]
                                                  rcases hall i with hi | hi | hi | hi <;> subst hi
                                                  · rcases le_total t11 t6 with ho11x | ho11p
                                                    · linarith only [hw11a, hv8p, hw6b, S.tr1 hv0 hp11 hp6 ho11x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t0 with ho11x | ho11p
                                                      · linarith only [hw11a, hv8p, S.tr1 hv0 hp11 hp0 ho11x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · rcases le_total t11 t9 with ho11x | ho11p
                                                        · linarith only [hv9x, S.tr2 hv0 hp11 hp9 ho11x, hw11a, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t11 t10 with ho11x | ho11p
                                                          · linarith only [hv10x, S.tr2 hv0 hp11 hp10 ho11x, hw11a, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t11 t8 with ho11x | ho11p
                                                            · linarith only [hw11a, S.tr2 hv0 hp11 hp8 ho11x, fastC4_neg_24 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t11 t5 with ho11x | ho11p
                                                              · linarith only [hw11b, S.tr1 hv0 hp8 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [hv8x, hw11b, S.tr2 hv0 hp5 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t4 with ho11x | ho11p
                                                    · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp11 hp4 ho11x, hw11a, hv8p, h10, fastC4_neg_255 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t1 with ho11x | ho11p
                                                      · have hv11p := S.tr1s hv1 hd0 hu hw hp4 hp11 ho11p
                                                        have hv11x := S.tr1s hv1 hd0 hu hw hp11 hp1 ho11x
                                                        obtain ⟨i, t12, ⟨hw12a, hw12b⟩, hp12⟩ := h (0 * c + 2 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t8 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl8, hc0, hc1, hu0, hu1, hw1, hN0])
                                                        have hl12 : N0 + ((1 / 2) + 2 * c + 1 * u + 1 * w) ≤ t12 := by linarith only [hw12a, hl8]
                                                        rcases hall i with hi | hi | hi | hi <;> subst hi
                                                        · rcases le_total t12 t6 with ho12x | ho12p
                                                          · linarith only [hw12a, hv8p, hw6b, S.tr1 hv0 hp12 hp6 ho12x, fastC4_neg_195 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t0 with ho12x | ho12p
                                                            · linarith only [hw12a, hv8p, S.tr1 hv0 hp12 hp0 ho12x, fastC4_neg_0 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t9 with ho12x | ho12p
                                                              · linarith only [S.tr2 hv0 hp12 hp9 ho12x, hw12a, hv9x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t12 t10 with ho12x | ho12p
                                                                · linarith only [S.tr2 hv0 hp12 hp10 ho12x, hw12a, hv10x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t12 t8 with ho12x | ho12p
                                                                  · linarith only [S.tr2 hv0 hp12 hp8 ho12x, hw12a, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t12 t5 with ho12x | ho12p
                                                                    · linarith only [S.tr1 hv0 hp8 hp12 ho12p, hw12b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · linarith only [S.tr2 hv0 hp5 hp12 ho12p, hv8x, hw12b, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t4 with ho12x | ho12p
                                                          · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp12 hp4 ho12x, hw12a, hv8p, h10, fastC4_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t11 with ho12x | ho12p
                                                            · linarith only [hv11x, S.tr1s hv1 hd0 hu hw hp12 hp11 ho12x, hw12a, hv8p, h10, fastC4_neg_163 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t12 t1 with ho12x | ho12p
                                                              · linarith only [hv8p, h10, S.tr1s hv1 hd0 hu hw hp12 hp1 ho12x, S.tr2s hv1 hd0 hu hw hp11 hp12 ho12p, hw11a, fastC4_neg_255 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp12 ho12p, hw5b, hv8x, hw12b, fastC4_neg_27 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t3 with ho12x | ho12p
                                                          · linarith only [S.tr2s hv2 hd0 hu hw hp12 hp3 ho12x, hw12a, hv8p, hw3b, fastC4_neg_260 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · have hv12p := S.tr1s hv2 hd0 hu hw hp3 hp12 ho12p
                                                            obtain ⟨i, t13, ⟨hw13a, hw13b⟩, hp13⟩ := h (1 * c + 1 * u) ⟨by linarith only [hc0, hu0, hu1, hu2], by linarith only [hL, hc0, hu0, hu1, hu2]⟩ (t0 + (0 + 1 * c + 1 * u + 0 * w)) (by linarith only [hl0, hc0, hc1, hu0, hu1, hw1, hN0])
                                                            have hl13 : N0 + (2 + 1 * c + 1 * u + 1 * w) ≤ t13 := by linarith only [hw13a, hl0]
                                                            rcases hall i with hi | hi | hi | hi <;> subst hi
                                                            · rcases le_total t13 t6 with ho13x | ho13p
                                                              · linarith only [S.tr1 hv0 hp13 hp6 ho13x, hw13a, hw6b, fastC4_neg_66 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t0 with ho13x | ho13p
                                                                · linarith only [hw13a, S.tr1 hv0 hp13 hp0 ho13x, fastC4_neg_61 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t9 with ho13x | ho13p
                                                                  · linarith only [hv9x, S.tr1 hv0 hp13 hp9 ho13x, S.tr2 hv0 hp0 hp13 ho13p, h10, hv11x, hw11a, fastC4_neg_128 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · rcases le_total t13 t10 with ho13x | ho13p
                                                                    · linarith only [S.tr2 hv0 hp9 hp13 ho13p, hv9p, h10, hv11x, hw11a, hv10x, S.tr1 hv0 hp13 hp10 ho13x, fastC4_neg_261 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                    · rcases le_total t13 t8 with ho13x | ho13p
                                                                      · linarith only [hw13b, S.tr2 hv0 hp10 hp13 ho13p, hv10p, hv9p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                      · rcases le_total t13 t5 with ho13x | ho13p
                                                                        · linarith only [hw13b, S.tr1 hv0 hp8 hp13 ho13p, hv8p, fastC4_neg_26 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                        · linarith only [hw13b, S.tr2 hv0 hp5 hp13 ho13p, hv8x, hv8p, fastC4_neg_262 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t4 with ho13x | ho13p
                                                              · linarith only [S.tr1s hv1 hd0 hu hw hp13 hp4 ho13x, hw13a, h10, hv4x, fastC4_neg_109 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t11 with ho13x | ho13p
                                                                · linarith only [hw11b, S.tr1s hv1 hd0 hu hw hp13 hp11 ho13x, S.tr2s hv1 hd0 hu hw hp4 hp13 ho13p, hw4a, hw7b, hw8b, fastC4_neg_263 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · rcases le_total t13 t1 with ho13x | ho13p
                                                                  · linarith only [hw11a, hv8p, h10, S.tr1s hv1 hd0 hu hw hp13 hp1 ho13x, S.tr2s hv1 hd0 hu hw hp11 hp13 ho13p, fastC4_neg_264 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                  · linarith only [hw13b, S.tr2s hv1 hd0 hu hw hp1 hp13 ho13p, hw5b, hv8x, hv9x, hv9p, fastC4_neg_265 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t3 with ho13x | ho13p
                                                              · linarith only [hw13a, h10, hw5b, hv8x, hw12b, hv12p, S.tr1s hv2 hd0 hu hw hp13 hp3 ho13x, fastC4_neg_266 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t12 with ho13x | ho13p
                                                                · linarith only [hw12b, S.tr1s hv2 hd0 hu hw hp13 hp12 ho13x, S.tr2s hv2 hd0 hu hw hp3 hp13 ho13p, hw3a, hw7b, hw8b, fastC4_neg_151 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr2s hv2 hd0 hu hw hp12 hp13 ho13p, hv12p, hw3a, fastC4_neg_239 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · rcases le_total t13 t2 with ho13x | ho13p
                                                              · linarith only [hv7p, S.tr2s hv3 hd0 hu hw hp13 hp2 ho13x, hw13a, hw7b, fastC4_neg_134 hc0 hc1 hd0 hdm hd1 hu hw]
                                                              · rcases le_total t13 t7 with ho13x | ho13p
                                                                · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp13 hp7 ho13x, S.tr1s hv3 hd0 hu hw hp2 hp13 ho13p, hw2a, fastC4_neg_135 hc0 hc1 hd0 hdm hd1 hu hw]
                                                                · linarith only [hw13b, S.tr1s hv3 hd0 hu hw hp7 hp13 ho13p, hw8b, hv8p, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                                                        · rcases le_total t12 t2 with ho12x | ho12p
                                                          · linarith only [hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp12 hp2 ho12x, hw12a, hv8p, fastC4_neg_164 hc0 hc1 hd0 hdm hd1 hu hw]
                                                          · rcases le_total t12 t7 with ho12x | ho12p
                                                            · linarith only [S.tr2s hv3 hd0 hu hw hp12 hp7 ho12x, S.tr1s hv3 hd0 hu hw hp2 hp12 ho12p, hw2a, hw7b, fastC4_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                                            · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp12 ho12p, hw8b, hw12b, fastC4_neg_166 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw5b, hv8x, hw11b, S.tr2s hv1 hd0 hu hw hp1 hp11 ho11p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t3 with ho11x | ho11p
                                                    · linarith only [hw11a, hv8p, hw3b, S.tr2s hv2 hd0 hu hw hp11 hp3 ho11x, fastC4_neg_259 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · linarith only [hv8x, hw11b, S.tr1s hv2 hd0 hu hw hp3 hp11 ho11p, hw3a, h10, hw5b, fastC4_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · rcases le_total t11 t2 with ho11x | ho11p
                                                    · linarith only [hw11a, hw8a, hv7p, S.tr2s hv3 hd0 hu hw hp11 hp2 ho11x, fastC4_neg_256 hc0 hc1 hd0 hdm hd1 hu hw]
                                                    · rcases le_total t11 t7 with ho11x | ho11p
                                                      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp11 ho11p, hw2a, hw7b, S.tr2s hv3 hd0 hu hw hp11 hp7 ho11x, fastC4_neg_257 hc0 hc1 hd0 hdm hd1 hu hw]
                                                      · linarith only [hw8b, hw11b, S.tr1s hv3 hd0 hu hw hp7 hp11 ho11p, fastC4_neg_258 hc0 hc1 hd0 hdm hd1 hu hw]
                                                · rcases le_total t10 t5 with ho10x | ho10p
                                                  · linarith only [h10, hw10b, S.tr1 hv0 hp8 hp10 ho10p, hv8p, fastC4_neg_249 hc0 hc1 hd0 hdm hd1 hu hw]
                                                  · linarith only [S.tr2 hv0 hp5 hp10 ho10p, hv8x, hv8p, h10, hw10b, fastC4_neg_250 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t4 with ho10x | ho10p
                                          · linarith only [hv4x, S.tr1s hv1 hd0 hu hw hp10 hp4 ho10x, hw10a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t1 with ho10x | ho10p
                                            · linarith only [S.tr1s hv1 hd0 hu hw hp10 hp1 ho10x, hw10a, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp10 ho10p, hw10b, fastC4_neg_251 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t3 with ho10x | ho10p
                                          · linarith only [hw5b, hv8x, hv8p, hw3b, S.tr2s hv2 hd0 hu hw hp10 hp3 ho10x, hw10a, fastC4_neg_254 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · linarith only [h10, hw10b, S.tr1s hv2 hd0 hu hw hp3 hp10 ho10p, hw3a, fastC4_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · rcases le_total t10 t2 with ho10x | ho10p
                                          · linarith only [hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp10 hp2 ho10x, hw10a, hw5b, hv8x, hv9x, hv9p, fastC4_neg_252 hc0 hc1 hd0 hdm hd1 hu hw]
                                          · rcases le_total t10 t7 with ho10x | ho10p
                                            · linarith only [hw2a, hw7b, S.tr2s hv3 hd0 hu hw hp10 hp7 ho10x, S.tr1s hv3 hd0 hu hw hp2 hp10 ho10p, fastC4_neg_253 hc0 hc1 hd0 hdm hd1 hu hw]
                                            · linarith only [S.tr1s hv3 hd0 hu hw hp7 hp10 ho10p, hw8b, hv8p, h10, hw10b, fastC4_neg_244 hc0 hc1 hd0 hdm hd1 hu hw]
                                      · rcases le_total t9 t5 with ho9x | ho9p
                                        · linarith only [S.tr1 hv0 hp8 hp9 ho9p, hv8p, h10, hw9b, fastC4_neg_39 hc0 hc1 hd0 hdm hd1 hu hw]
                                        · linarith only [hv8x, hv8p, h10, hw9b, S.tr2 hv0 hp5 hp9 ho9p, fastC4_neg_241 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t4 with ho9x | ho9p
                                  · linarith only [hw9a, hv4x, S.tr2s hv1 hd0 hu hw hp9 hp4 ho9x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t1 with ho9x | ho9p
                                    · linarith only [hw9a, S.tr1s hv1 hd0 hu hw hp9 hp1 ho9x, fastC4_neg_9 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw9b, S.tr2s hv1 hd0 hu hw hp1 hp9 ho9p, fastC4_neg_242 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t3 with ho9x | ho9p
                                  · linarith only [hv8x, hv8p, hw3b, S.tr2s hv2 hd0 hu hw hp9 hp3 ho9x, hw9a, hw5b, fastC4_neg_245 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · linarith only [h10, hw9b, S.tr1s hv2 hd0 hu hw hp3 hp9 ho9p, hw3a, fastC4_neg_246 hc0 hc1 hd0 hdm hd1 hu hw]
                                · rcases le_total t9 t2 with ho9x | ho9p
                                  · linarith only [hw7b, hv7p, S.tr2s hv3 hd0 hu hw hp9 hp2 ho9x, hw9a, hw5b, hv8x, hv8p, fastC4_neg_243 hc0 hc1 hd0 hdm hd1 hu hw]
                                  · rcases le_total t9 t7 with ho9x | ho9p
                                    · linarith only [hw7b, S.tr2s hv3 hd0 hu hw hp9 hp7 ho9x, S.tr1s hv3 hd0 hu hw hp2 hp9 ho9p, hw2a, fastC4_neg_165 hc0 hc1 hd0 hdm hd1 hu hw]
                                    · linarith only [hw8b, hv8p, h10, hw9b, S.tr1s hv3 hd0 hu hw hp7 hp9 ho9p, fastC4_neg_244 hc0 hc1 hd0 hdm hd1 hu hw]
                              · linarith only [S.tr2 hv0 hp5 hp8 ho8p, hw5a, hv4x, hw4a, hw7b, hw8b, fastC4_neg_87 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t4 with ho8x | ho8p
                          · linarith only [hw7a, h10, hv4x, S.tr1s hv1 hd0 hu hw hp8 hp4 ho8x, hw8a, fastC4_neg_23 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t1 with ho8x | ho8p
                            · linarith only [S.tr1s hv1 hd0 hu hw hp8 hp1 ho8x, S.tr2s hv1 hd0 hu hw hp4 hp8 ho8p, hw4a, h10, fastC4_neg_191 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr2s hv1 hd0 hu hw hp1 hp8 ho8p, h01, hw7b, hw8b, fastC4_neg_19 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t3 with ho8x | ho8p
                          · linarith only [hv7p, hw2a, hw3b, S.tr1s hv2 hd0 hu hw hp8 hp3 ho8x, hw8a, fastC4_neg_127 hc0 hc1 hd0 hdm hd1 hu hw]
                          · linarith only [S.tr2s hv2 hd0 hu hw hp3 hp8 ho8p, hw3a, hw7b, hw8b, fastC4_neg_21 hc0 hc1 hd0 hdm hd1 hu hw]
                        · rcases le_total t8 t2 with ho8x | ho8p
                          · linarith only [hv7p, S.tr2s hv3 hd0 hu hw hp8 hp2 ho8x, hw8a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                          · rcases le_total t8 t7 with ho8x | ho8p
                            · linarith only [S.tr1s hv3 hd0 hu hw hp8 hp7 ho8x, hw8a, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
                            · linarith only [S.tr2s hv3 hd0 hu hw hp7 hp8 ho8p, hw8b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [hw4a, hw6b, hs6, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t5 with ho6x | ho6p
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [S.tr2 hv0 hp0 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr2 hv0 hp0 hp6 ho6p, hw6b, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [S.tr1 hv0 hp5 hp6 ho6p, hv5p, hw6b, fastC4_neg_25 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw4a, hw6b, hs6, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t4 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [h10, hv4x, S.tr2s hv1 hd0 hu hw hp6 hp4 ho6x, hw6a, fastC4_neg_91 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr2s hv1 hd0 hu hw hp6 hp4 ho6x, hs6, hv4x, fastC4_neg_119 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases le_total t6 t1 with ho6x | ho6p
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [S.tr1s hv1 hd0 hu hw hp4 hp6 ho6p, hw4a, hw6b, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [S.tr1s hv1 hd0 hu hw hp4 hp6 ho6p, hw4a, hw6b, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                  · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                    · linarith only [hw4a, hw6b, S.tr2s hv1 hd0 hu hw hp1 hp6 ho6p, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
                    · linarith only [hw4a, hw6b, hs6, hv4x, fastC4_neg_187 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t3 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr2s hv2 hd0 hu hw hp6 hp3 ho6x, hw6a, hw3b, fastC4_neg_50 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [h01, hw3b, S.tr2s hv2 hd0 hu hw hp6 hp3 ho6x, hs6, fastC4_neg_6 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp6 ho6p, hw3a, hw6b, fastC4_neg_45 hc0 hc1 hd0 hdm hd1 hu hw]
              · rcases le_total t6 t2 with ho6x | ho6p
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr2s hv3 hd0 hu hw hp6 hp2 ho6x, hw6a, hw2b, fastC4_neg_188 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [h01, hw2b, S.tr2s hv3 hd0 hu hw hp6 hp2 ho6x, hs6, fastC4_neg_3 hc0 hc1 hd0 hdm hd1 hu hw]
                · rcases quiet_side S hq (hp6.trans (by ring)) with hs6 | hs6
                  · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp6 ho6p, hw2a, hw6b, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
                  · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp6 ho6p, hw2a, hw6b, fastC4_neg_80 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t4 with ho5x | ho5p
            · linarith only [hv4x, S.tr2s hv1 hd0 hu hw hp5 hp4 ho5x, hw5a, fastC4_neg_162 hc0 hc1 hd0 hdm hd1 hu hw]
            · rcases le_total t5 t1 with ho5x | ho5p
              · linarith only [hw5a, S.tr1s hv1 hd0 hu hw hp5 hp1 ho5x, fastC4_neg_4 hc0 hc1 hd0 hdm hd1 hu hw]
              · linarith only [hw5b, S.tr2s hv1 hd0 hu hw hp1 hp5 ho5p, fastC4_neg_1 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t3 with ho5x | ho5p
            · linarith only [hw5a, hv4x, hw4a, hw3b, S.tr2s hv2 hd0 hu hw hp5 hp3 ho5x, fastC4_neg_185 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [S.tr1s hv2 hd0 hu hw hp3 hp5 ho5p, hw3a, h10, hw5b, fastC4_neg_186 hc0 hc1 hd0 hdm hd1 hu hw]
          · rcases le_total t5 t2 with ho5x | ho5p
            · linarith only [hw5a, hv4x, hw4a, hw2b, S.tr2s hv3 hd0 hu hw hp5 hp2 ho5x, fastC4_neg_183 hc0 hc1 hd0 hdm hd1 hu hw]
            · linarith only [hw2a, h10, hw5b, S.tr1s hv3 hd0 hu hw hp2 hp5 ho5p, fastC4_neg_184 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr2s hv1 hd0 hu hw hp1 hp4 ho4p, h01, fastC4_neg_10 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t3 with ho4x | ho4p
        · linarith only [hw3b, S.tr2s hv2 hd0 hu hw hp4 hp3 ho4x, hw4a, fastC4_neg_13 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv2 hd0 hu hw hp3 hp4 ho4p, hw3a, fastC4_neg_14 hc0 hc1 hd0 hdm hd1 hu hw]
      · rcases le_total t4 t2 with ho4x | ho4p
        · linarith only [hw2b, S.tr2s hv3 hd0 hu hw hp4 hp2 ho4x, hw4a, fastC4_neg_11 hc0 hc1 hd0 hdm hd1 hu hw]
        · linarith only [hw4b, S.tr1s hv3 hd0 hu hw hp2 hp4 ho4p, hw2a, fastC4_neg_12 hc0 hc1 hd0 hdm hd1 hu hw]
    · rcases le_total t3 t2 with ho3x | ho3p
      · linarith only [hw3a, hw2b, S.tr2s hv3 hd0 hu hw hp3 hp2 ho3x, fastC4_neg_7 hc0 hc1 hd0 hdm hd1 hu hw]
      · linarith only [S.tr1s hv3 hd0 hu hw hp2 hp3 ho3p, hw2a, hw3b, fastC4_neg_8 hc0 hc1 hd0 hdm hd1 hu hw]

theorem fastC4_noRoot (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1977 / 10621) ≤ d) (hd1 : d ≤ (1 / 5))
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
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 1 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastC4_root01 S h 0 1 2 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv1 hv2 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 1 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastC4_root01 S h 0 2 1 3 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv2 hv1 hv3 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩
  · exact ⟨0 + (3 + 0 * c + 0 * (c * d) + 1 * (c / d)), fun hr => by
      obtain ⟨_, ta, tb, hN, h1, h2, hpa, hpb, hq⟩ := hr
      exact fastC4_root01 S h 0 3 1 2 (by decide) c d (c * d) (c / d) hc0 hc1 hd0 hdm hd1 rfl rfl hL
        hv0 hv3 hv1 hv2 0 le_rfl ta tb hN h1 h2 hpa hpb hq⟩

end Patrolling
