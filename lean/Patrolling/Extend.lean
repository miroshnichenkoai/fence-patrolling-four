import Patrolling.Model

namespace Patrolling

noncomputable def wave (t : ℝ) : ℝ := |t - round t|

theorem wave_step (s t : ℝ) : wave s ≤ wave t + |s - t| := by
  have h := round_le s (round t)
  have g := abs_sub_le s t (round t)
  unfold wave
  linarith

theorem wave_lipschitz (s t : ℝ) : |wave s - wave t| ≤ |s - t| := by
  have one := wave_step s t
  have two := wave_step t s
  rw [abs_sub_comm t s] at two
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem wave_hits (u T : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : ∃ t ∈ Set.Ico (T - 1) T, wave t = u := by
  refine ⟨⌈T - 1 - u⌉ + u, ⟨?_, ?_⟩, ?_⟩
  · linarith [Int.le_ceil (T - 1 - u)]
  · linarith [Int.ceil_lt_add_one (T - 1 - u)]
  · generalize ⌈T - 1 - u⌉ = n
    unfold wave
    apply le_antisymm
    · refine (round_le _ n).trans ?_
      rw [add_sub_cancel_left, abs_of_nonneg h0]
    · generalize round ((n : ℝ) + u) = m
      rcases eq_or_ne n m with rfl | h
      · rw [add_sub_cancel_left]
        exact le_abs_self u
      have far : (1 : ℝ) ≤ |(n : ℝ) - m| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
      have split := abs_sub_abs_le_abs_sub ((n : ℝ) - m) (-u)
      rw [abs_neg, abs_of_nonneg h0] at split
      have same : (n : ℝ) - m - -u = n + u - m := by ring
      rw [same] at split
      linarith

noncomputable def Schedule.join {k : ℕ} (S : Schedule k) (hL : 0 ≤ S.L) (w : ℝ) (hw : 0 ≤ w) : Schedule (k + 1) where
  L := S.L + w / 2
  v := Fin.snoc (α := fun _ => ℝ) S.v w
  pos := Fin.snoc (α := fun _ => ℝ → ℝ) S.pos (fun t => S.L + w * wave t)
  speed i s t := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (wave_lipschitz s t) hw
    · simp only [Fin.snoc_castSucc]
      exact S.speed j s t
  inside i t := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      have low : 0 ≤ wave t := abs_nonneg _
      have high : wave t ≤ 1 / 2 := abs_sub_round t
      constructor
      · positivity
      · linarith [mul_le_mul_of_nonneg_left high hw]
    · simp only [Fin.snoc_castSucc]
      have h := S.inside j t
      exact ⟨h.1, by linarith [h.2]⟩

theorem Schedule.join_patrols {k : ℕ} (S : Schedule k) (hL : 0 ≤ S.L) (w : ℝ) (hw : 0 ≤ w)
    (h : ∀ x ∈ Set.Ico 0 S.L, ∀ T : ℝ, 1 ≤ T → ∃ i, ∃ t ∈ Set.Ico (T - 1) T, S.pos i t = x) :
    Patrols (S.join hL w hw) := by
  intro x hx T hT
  rcases lt_or_ge x S.L with low | high
  · obtain ⟨i, t, ht, hit⟩ := h x ⟨hx.1, low⟩ T hT
    refine ⟨i.castSucc, t, ht, ?_⟩
    simpa only [Schedule.join, Fin.snoc_castSucc] using hit
  · have top : x ≤ S.L + w / 2 := hx.2
    obtain ⟨u, h0, h1, hu⟩ : ∃ u, 0 ≤ u ∧ u ≤ 1 / 2 ∧ S.L + w * u = x := by
      rcases hw.eq_or_lt with zero | pos
      · subst zero
        exact ⟨0, le_rfl, by norm_num, by linarith⟩
      · refine ⟨(x - S.L) / w, div_nonneg (by linarith) hw, ?_, ?_⟩
        · rw [div_le_iff₀ pos]
          linarith
        · field_simp
          ring
    obtain ⟨t, ht, hit⟩ := wave_hits u T h0 h1
    refine ⟨Fin.last k, t, ht, ?_⟩
    simp only [Schedule.join, Fin.snoc_last, hit]
    exact hu

theorem extend {k : ℕ} (S : Schedule k) (hL : 0 ≤ S.L) (h : Patrols S) {m : ℕ} (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ R : Schedule (k + m), (∀ i, R.v (Fin.castAdd m i) = S.v i) ∧ (∀ j, R.v (Fin.natAdd k j) = w j) ∧
      R.L = S.L + (∑ j, w j) / 2 ∧ Patrols R := by
  induction m with
  | zero => exact ⟨S, fun _ => rfl, fun j => j.elim0, by simp, h⟩
  | succ m ih =>
    obtain ⟨R, old, new, len, pat⟩ := ih (fun j => w j.castSucc) (fun j => hw _)
    have sum : 0 ≤ ∑ j, w (Fin.castSucc j) := Finset.sum_nonneg fun j _ => hw _
    have R0 : 0 ≤ R.L := by rw [len]; positivity
    refine ⟨R.join R0 (w (Fin.last m)) (hw _), fun i => ?_, fun j => ?_, ?_, ?_⟩
    · exact (Fin.snoc_castSucc (α := fun _ => ℝ) (w (Fin.last m)) R.v (Fin.castAdd m i)).trans (old i)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact Fin.snoc_last (α := fun _ => ℝ) (w (Fin.last m)) R.v
      · exact (Fin.snoc_castSucc (α := fun _ => ℝ) (w (Fin.last m)) R.v (Fin.natAdd k j)).trans (new j)
    · show R.L + w (Fin.last m) / 2 = _
      rw [len, Fin.sum_univ_castSucc]
      ring
    · exact R.join_patrols R0 _ _ fun x hx => pat x ⟨hx.1, hx.2.le⟩

theorem partition_attains (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ S : Schedule k, S.v = v ∧ S.L = (∑ i, v i) / 2 ∧ Patrols S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let none : Schedule 0 :=
    { L := 0, v := fun i => i.elim0, pos := fun i => i.elim0, speed := fun i => i.elim0, inside := fun i => i.elim0 }
  let one := none.join le_rfl (v (Fin.castAdd m 0)) (hv _)
  have one_patrols : Patrols one := none.join_patrols le_rfl _ _ fun x hx => absurd hx.2 (not_lt.mpr hx.1)
  have one_length : one.L = v (Fin.castAdd m 0) / 2 := zero_add _
  obtain ⟨S, old, new, len, pat⟩ := extend one (by rw [one_length]; exact div_nonneg (hv _) (by norm_num)) one_patrols
    (fun j => v (Fin.natAdd 1 j)) (fun j => hv _)
  refine ⟨S, funext fun i => ?_, ?_, pat⟩
  · refine Fin.addCases (fun i => ?_) (fun j => new j) i
    rw [old i, Subsingleton.elim i 0]
    exact Fin.snoc_last (α := fun _ => ℝ) (v (Fin.castAdd m 0)) none.v
  · rw [len, one_length, Fin.sum_univ_add]
    simp only [Fin.sum_univ_one]
    ring

end Patrolling
