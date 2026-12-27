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

end Patrolling
