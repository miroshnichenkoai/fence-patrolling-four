import Patrolling.Extend
import Patrolling.Tables
import Patrolling.ThreeAgents

namespace Patrolling

theorem four_agents_strong :
    ∃ S : Schedule 4, S.v = ![3, 3, 35, 45] ∧ S.L = 699 / 16 ∧
      (∀ i, Function.Periodic (S.pos i) (43 / 10)) ∧ Patrols S := by
  obtain ⟨S, v, len, per, pat⟩ := strong.sound strongStrips strong_checked
  refine ⟨S, ?_, ?_, fun i => ?_, pat⟩
  · funext i
    rw [v i]
    fin_cases i <;> norm_num [strong]
  · rw [len]
    norm_num [strong]
  · have h := per i
    norm_num [strong] at h
    exact h

theorem four_agents_simple :
    ∃ S : Schedule 4, S.v = ![1, 1, 2, 4] ∧ S.L = 1201 / 300 ∧
      (∀ i, Function.Periodic (S.pos i) (2881 / 600)) ∧ Patrols S := by
  obtain ⟨S, v, len, per, pat⟩ := simple.sound simpleStrips simple_checked
  refine ⟨S, ?_, ?_, fun i => ?_, pat⟩
  · funext i
    rw [v i]
    fin_cases i <;> norm_num [simple]
  · rw [len]
    norm_num [simple]
  · have h := per i
    norm_num [simple] at h
    exact h

theorem six_agents_known :
    ∃ S : Schedule 6, S.v = ![6, 6, 6, 6, 14, 3] ∧ S.L = 21 ∧ Patrols S := by
  obtain ⟨S, v, len, _, pat⟩ := sixKnown.sound sixKnownStrips sixKnown_checked
  refine ⟨S, ?_, ?_, pat⟩
  · funext i
    rw [v i]
    fin_cases i <;> norm_num [sixKnown]
  · rw [len]
    norm_num [sixKnown]

def Schedule.faster {k : ℕ} (S : Schedule k) (v : Fin k → ℝ) (h : ∀ i, S.v i ≤ v i) : Schedule k where
  L := S.L
  v := v
  pos := S.pos
  speed i s t := (S.speed i s t).trans (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _))
  inside := S.inside

theorem distinct_speeds (k : ℕ) (hk : 4 ≤ k) :
    ∃ S : Schedule k, (∀ i, 0 < S.v i) ∧ Function.Injective S.v ∧ Patrols S ∧ (∑ i, S.v i) / 2 < S.L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨S, v, len, _, pat⟩ := four_agents_strong
  let u : Fin 4 → ℝ := ![3, 3 + 1 / 4, 35, 45]
  have up : ∀ i, S.v i ≤ u i := by
    intro i
    rw [v]
    fin_cases i <;> norm_num [u]
  let w : Fin m → ℝ := fun j => (1 / 2) ^ (j.val + 1)
  have w0 : ∀ j, 0 < w j := fun j => by positivity
  have w1 : ∀ j, w j ≤ 1 / 2 := fun j => by
    show (1 / 2 : ℝ) ^ (j.val + 1) ≤ 1 / 2
    calc (1 / 2 : ℝ) ^ (j.val + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have base : ∑ i, u i = 86 + 1 / 4 := by
    norm_num [u, Fin.sum_univ_succ]
  obtain ⟨R, old, new, long, all⟩ := extend (S.faster u up) (by show 0 ≤ S.L; rw [len]; norm_num) pat w (fun j => (w0 j).le)
  have old' : ∀ i, R.v (Fin.castAdd m i) = u i := old
  have long' : R.L = 699 / 16 + (∑ j, w j) / 2 := by rw [long]; show S.L + _ = _; rw [len]
  have big : ∀ i, 3 ≤ u i := by
    intro i
    fin_cases i <;> norm_num [u]
  have uinj : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [u] at h
  refine ⟨R, fun i => ?_, fun i j h => ?_, all, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [old']
      linarith [big i]
    · rw [new]
      exact w0 j
  · revert h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h
    · rw [old', old'] at h
      rw [uinj h]
    · rw [old', new] at h
      linarith [big i, w1 j]
    · rw [new, old'] at h
      linarith [big j, w1 i]
    · rw [new, new] at h
      have same := pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h
      have : i = j := Fin.ext (by simpa using same)
      rw [this]
  · rw [long', Fin.sum_univ_add]
    simp only [old', new]
    rw [base]
    linarith

theorem partition_optimal_iff (k : ℕ) : PartitionOptimal k ↔ k ≤ 3 := by
  constructor
  · intro best
    by_contra h
    obtain ⟨S, _, _, pat, gain⟩ := distinct_speeds k (by omega)
    exact gain.not_ge (best S pat)
  · intro h S pat
    interval_cases k
    · by_contra gain
      push Not at gain
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div] at gain
      obtain ⟨i, _⟩ := pat 0 ⟨le_rfl, gain.le⟩ 1 le_rfl
      exact i.elim0
    · simpa using one_agent S pat (S.L_nonneg 0)
    · simpa [Fin.sum_univ_two] using two_agents S pat
    · exact three_agents_all S pat

end Patrolling
