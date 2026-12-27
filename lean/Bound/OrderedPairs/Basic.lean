import Mathlib

namespace Patrolling.OrderedPairs

structure Pair where
  p : ℝ
  q : ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  p_pos : 0 < p
  p_le_q : p ≤ q
  lipP : ∀ s t, |P s - P t| ≤ p * |s - t|
  lipQ : ∀ s t, |Q s - Q t| ≤ q * |s - t|
  P_nonneg : ∀ t, 0 ≤ P t
  Q_nonneg : ∀ t, 0 ≤ Q t
  home : ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), P u = 0 ∨ Q u = 0
  meet : ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), ∃ w ∈ Set.Icc t (t + 1), P u = Q w

namespace Pair

variable (X : Pair)

noncomputable def c : ℝ := (X.p + X.q) / 2

noncomputable def b : ℝ := X.p * (X.q - X.p) / (2 * (X.p + X.q))

noncomputable def K : ℝ := X.q * (X.q - X.p) / (2 * (X.p + X.q))

noncomputable def D : ℝ := min X.K (X.p / 2)

theorem q_pos : 0 < X.q := X.p_pos.trans_le X.p_le_q

theorem P_le_of_zero {z : ℝ} (hz : X.P z = 0) (s : ℝ) : X.P s ≤ X.p * |s - z| := by
  have h := X.lipP s z
  rw [hz, sub_zero] at h
  exact (le_abs_self _).trans h

theorem Q_le_of_zero {z : ℝ} (hz : X.Q z = 0) (s : ℝ) : X.Q s ≤ X.q * |s - z| := by
  have h := X.lipQ s z
  rw [hz, sub_zero] at h
  exact (le_abs_self _).trans h

theorem slow_le_share {s : ℝ} (hs : 1 ≤ s) : X.P s ≤ X.c := by
  unfold c
  by_contra! hbig
  obtain ⟨u, hu, w, hw, huw⟩ := X.meet (s - 1 / 2) (by linarith)
  have du : |s - u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have dw : |s - w| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hPu : X.P s - X.p * (1 / 2) ≤ X.P u := by
    have h := X.lipP s u
    have h2 := mul_le_mul_of_nonneg_left du X.p_pos.le
    linarith [le_abs_self (X.P s - X.P u)]
  obtain ⟨z, hz, hzero⟩ := X.home (w - 1 / 2) (by linarith [hw.1])
  have dz : |w - z| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rcases hzero with hP | hQ
  · have h := X.P_le_of_zero hP s
    have d : |s - z| ≤ 1 := by
      have := abs_sub_le s w z
      linarith
    have h2 := mul_le_mul_of_nonneg_left d X.p_pos.le
    linarith [X.p_le_q]
  · have h := X.Q_le_of_zero hQ w
    have h2 := mul_le_mul_of_nonneg_left dz X.q_pos.le
    linarith

end Pair

def Pair.Within (X : Pair) (t y : ℝ) : Prop := ∀ u ∈ Set.Icc t (t + 1), X.P u ≤ y ∧ X.Q u ≤ y

def Coupled (X Y : Pair) (L : ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ y y' : ℝ, X.Within t y → Y.Within t y' → L ≤ y + y'

end Patrolling.OrderedPairs
