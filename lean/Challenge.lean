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

theorem partition_optimal_iff (k : ℕ) : PartitionOptimal k ↔ k ≤ 3 := by
  sorry

theorem partition_attains (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ S : Schedule k, S.v = v ∧ S.L = (∑ i, v i) / 2 ∧ Patrols S := by
  sorry

theorem four_agents_strong :
    ∃ S : Schedule 4, S.v = ![3, 3, 35, 45] ∧ S.L = 699 / 16 ∧
      (∀ i, Function.Periodic (S.pos i) (43 / 10)) ∧ Patrols S := by
  sorry

theorem four_agents_simple :
    ∃ S : Schedule 4, S.v = ![1, 1, 2, 4] ∧ S.L = 1201 / 300 ∧
      (∀ i, Function.Periodic (S.pos i) (2881 / 600)) ∧ Patrols S := by
  sorry

theorem distinct_speeds (k : ℕ) (hk : 4 ≤ k) :
    ∃ S : Schedule k, (∀ i, 0 < S.v i) ∧ Function.Injective S.v ∧ Patrols S ∧ (∑ i, S.v i) / 2 < S.L := by
  sorry

end Patrolling
