import Bound.Border
import Bound.Partition

namespace Patrolling

noncomputable def pairBorderCost {k : ℕ} (v : Fin k → ℝ) (W : ℝ) (a b : Fin k) : ℝ :=
  max (max (v a) (v b) / 2) (2 * v a * v b / (v a + v b)) +
    ∑ i ∈ (Finset.univ.erase a).erase b, v i * W / (v i + W)

private theorem pair_time_ordered {u v s t : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hst : |s - t| ≤ 1) :
    ∃ r : ℝ, |r - s| ≤ 1 ∧ |r - t| ≤ 1 ∧
      u * (1 / 2 + |r - s|) ≤ max (v / 2) (2 * u * v / (u + v)) ∧
      v * (1 / 2 + |r - t|) ≤ max (v / 2) (2 * u * v / (u + v)) := by
  have hv := hu.trans huv
  by_cases hsmall : 3 * u ≤ v
  · refine ⟨t, by simpa [abs_sub_comm t s] using hst, by simp, ?_, ?_⟩
    · apply le_trans _ (le_max_left _ _)
      rw [abs_sub_comm t s]
      nlinarith only [hsmall, mul_le_mul_of_nonneg_left hst hu]
    · apply le_trans _ (le_max_left _ _)
      rw [sub_self, abs_zero]; linarith
  · have hpos : 0 < u + v := by linarith
    let g := (3 * v - u) / (2 * (u + v))
    have hg0 : 0 ≤ g := by dsimp [g]; apply div_nonneg <;> linarith
    have hg1 : g ≤ 1 := by
      apply (div_le_iff₀ (by linarith : 0 < 2 * (u + v))).2
      linarith
    let r := s + g * (t - s)
    have hrs : |r - s| ≤ g := by
      have he : r - s = g * (t - s) := by dsimp [r]; ring
      rw [he, abs_mul, abs_of_nonneg hg0, abs_sub_comm t s]
      simpa using mul_le_mul_of_nonneg_left hst hg0
    have hrt : |r - t| ≤ 1 - g := by
      have he : r - t = (1 - g) * (s - t) := by dsimp [r]; ring
      rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hg1)]
      simpa using mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hg1)
    refine ⟨r, hrs.trans hg1, by linarith, ?_, ?_⟩
    · apply le_trans _ (le_max_right _ _)
      calc u * (1 / 2 + |r-s|) ≤ u * (1 / 2 + g) := mul_le_mul_of_nonneg_left (by linarith only [hrs]) hu
           _ = _ := by dsimp [g]; field_simp [hpos.ne']; ring
    · apply le_trans _ (le_max_right _ _)
      calc v * (1 / 2 + |r-t|) ≤ v * (1 / 2 + (1-g)) := mul_le_mul_of_nonneg_left (by linarith only [hrt]) hv
           _ = _ := by dsimp [g]; field_simp [hpos.ne']; ring

theorem pair_visit_center {u v s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hst : |s - t| ≤ 1) :
    ∃ r : ℝ, |r - s| ≤ 1 ∧ |r - t| ≤ 1 ∧
      u * (1 / 2 + |r - s|) ≤ max (max u v / 2) (2 * u * v / (u + v)) ∧
      v * (1 / 2 + |r - t|) ≤ max (max u v / 2) (2 * u * v / (u + v)) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]
    exact pair_time_ordered hu huv hst
  · have hts : |t - s| ≤ 1 := by rw [abs_sub_comm]; exact hst
    obtain ⟨r, hrt, hrs, hb, ha⟩ := pair_time_ordered hv hvu hts
    rw [max_eq_left hvu, add_comm u v, show 2 * u * v = 2 * v * u by ring]
    exact ⟨r, hrs, hrt, ha, hb⟩

theorem pair_border_bound {k : ℕ} (S : Schedule k) (h : Patrols S) (W : ℝ) (hW : ∀ i, S.v i ≤ W)
    (a b : Fin k) (hab : a ≠ b) (s t : ℝ) (hs : (k : ℝ) + 2 ≤ s) (hst : |s - t| ≤ 1)
    (ha : S.pos a s = 0) (hb : S.pos b t = 0) : S.L ≤ pairBorderCost S.v W a b := by
  let x := max (max (S.v a) (S.v b) / 2) (2 * S.v a * S.v b / (S.v a + S.v b))
  obtain ⟨r, hrs, _, hax, hbx⟩ := pair_visit_center (S.v_nonneg a) (S.v_nonneg b) hst
  have hx : 0 ≤ x := (show 0 ≤ max (S.v a) (S.v b) / 2 by
    have := (S.v_nonneg a).trans (le_max_left (S.v a) (S.v b)); linarith).trans (le_max_left _ _)
  let A : Finset (Fin k) := {a, b}
  have hcomp : Aᶜ = (Finset.univ.erase a).erase b := by ext i; simp [A]; tauto
  have hcard : (Aᶜ.card : ℝ) ≤ k := by
    exact_mod_cast (show Aᶜ.card ≤ k by simpa using Finset.card_le_univ Aᶜ)
  have htime : 1 + (Aᶜ.card : ℝ) / 2 ≤ r + 1 / 2 := by linarith [(abs_le.1 hrs).1]
  have hin : ∀ i ∈ A, S.wmax i (r + 1 / 2) ≤ x := by
    intro i hi
    have hi' : i = a ∨ i = b := by simpa [A] using hi
    rcases hi' with rfl | rfl
    · have hmax := S.wmax_le_of_visit i ha (r + 1 / 2)
      rw [add_sub_add_right_eq_sub, zero_add] at hmax
      exact hmax.trans hax
    · have hmax := S.wmax_le_of_visit i hb (r + 1 / 2)
      rw [add_sub_add_right_eq_sub, zero_add] at hmax
      exact hmax.trans hbx
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let η := ε / ((k : ℝ) + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have key := border_chain S h (S.L_nonneg a) W hW η hη Aᶜ.card A (r + 1 / 2) x rfl hx hin htime
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at key
  have herror : (Aᶜ.card : ℝ) * η ≤ ε := calc
    _ ≤ ((k : ℝ) + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = ε := by dsimp [η]; field_simp
  change S.L ≤ x + _ + ε
  rw [← hcomp]
  linarith only [key, herror]

theorem four_agents_bound_of_pairs (S : Schedule 4) (h : Patrols S) (W U : ℝ)
    (hW : ∀ i, S.v i ≤ W) (hpart : (∑ i, S.v i) / 2 ≤ U) (x y : Fin 4) (hxy : x ≠ y)
    (hc : ∀ a, a = x ∨ a = y → ∀ b, b ≠ a → pairBorderCost S.v W a b ≤ U) : S.L ≤ U := by
  by_contra! hcon
  have hL := hpart.trans_lt hcon
  have off (T : Schedule 4) (hp : Patrols T) (hTv : T.v = S.v) (hTL : T.L = S.L) (a : Fin 4)
      (ha : a = x ∨ a = y) : OffEnd0 T a := by
    refine off_end0_of_out T hp (twoAtEnd0_four T hp (by rw [hTv, hTL]; exact hL)) a (fun _ => False)
      (fun _ hf => hf.elim) ?_
    intro b hba _
    refine ⟨6, fun ⟨_, s, t, hs, hst, ht, hsa, htb, _⟩ => ?_⟩
    have htime : |s-t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hcost := pair_border_bound T hp W (hTv ▸ hW) a b hba.symm s t (by norm_num; exact hs) htime hsa htb
    rw [hTv, hTL] at hcost
    exact (not_le_of_gt hcon) (hcost.trans (hc a ha b hba))
  exact offEnds_two S h hL x y hxy
    ⟨off S h rfl rfl x (Or.inl rfl), off S.reflect h.reflect rfl rfl x (Or.inl rfl)⟩
    ⟨off S h rfl rfl y (Or.inr rfl), off S.reflect h.reflect rfl rfl y (Or.inr rfl)⟩

end Patrolling
