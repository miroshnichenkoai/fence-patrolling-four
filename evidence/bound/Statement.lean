import Mathlib

namespace Patrolling

structure Schedule (k : ℕ) where
  L : ℝ
  v : Fin k → ℝ
  pos : Fin k → ℝ → ℝ
  speed : ∀ i s t, |pos i s - pos i t| ≤ v i * |s - t|
  inside : ∀ i t, pos i t ∈ Set.Icc 0 L

def Patrols {k : ℕ} (S : Schedule k) : Prop :=
  ∀ x ∈ Set.Icc 0 S.L, ∀ T : ℝ, 1 ≤ T → ∃ i, ∃ t ∈ Set.Ico (T - 1) T, S.pos i t = x

def PartitionOptimal (k : ℕ) : Prop :=
  ∀ S : Schedule k, Patrols S → S.L ≤ (∑ i, S.v i) / 2

theorem four_agents_limit (S : Schedule 4) (h : Patrols S) :
    S.L ≤ 81 / 76 * ((∑ i, S.v i) / 2) := by
  sorry

theorem four_agents_lead (S : Schedule 4) (h : Patrols S) :
    ∃ i, ∀ j, j ≠ i → S.L - (∑ k, S.v k) / 2 ≤ (S.v i - S.v j) / 2 := by
  sorry

theorem four_agents_three_equal_speeds (S : Schedule 4) (h : Patrols S) (j : Fin 4) (b : ℝ)
    (others : ∀ i, i ≠ j → S.v i = b) : S.L ≤ (∑ i, S.v i) / 2 := by
  sorry

theorem four_agents_slow (S : Schedule 4) (h : Patrols S) (i : Fin 4) :
    S.L ≤ (∑ j, S.v j) / 2 + 6 * S.v i := by
  sorry

end Patrolling
