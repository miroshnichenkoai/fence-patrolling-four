import Bound.Points

namespace Patrolling

theorem other_visits_interval {k : ℕ} (S : Schedule k) (h : Patrols S) (e : Fin 2 → Fin k) {a b t₀ : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ S.L) (ht₀ : 0 ≤ t₀) (hwide : (S.v (e 0) + S.v (e 1)) / 2 < b - a) :
    ∃ i, (∀ j, e j ≠ i) ∧ ∃ t ∈ Set.Ico t₀ (t₀ + 4), S.pos i t ∈ Set.Icc a b := by
  by_contra hno
  have hw : 0 ≤ b - a := by linarith [S.v_nonneg (e 0), S.v_nonneg (e 1)]
  have hal : a ≤ S.L := by linarith
  let P := (((S.shift t₀).clip e a hal).shorten (b - a) hw)
  have hp : PatrolsThrough P 4 := by
    intro x hx T hT
    have hx0 : 0 ≤ x := hx.1
    have hxw : x ≤ b - a := hx.2
    obtain ⟨i, t, ht, hit⟩ := h (x + a) ⟨by linarith, by linarith⟩ (T + t₀) (by linarith [hT.1])
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨j, t - t₀, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      change min (max (S.pos (e j) (t - t₀ + t₀)) a - a) (b - a) = x
      rw [sub_add_cancel, hit, max_eq_left (by linarith), add_sub_cancel_right, min_eq_left hxw]
    · push Not at hi
      exact False.elim (hno ⟨i, hi, t, ⟨by linarith [ht.1, hT.1], by linarith [ht.2, hT.2]⟩,
        by rw [hit]; exact ⟨by linarith, by linarith⟩⟩)
  exact (not_lt_of_ge (two_agents_through_four P hp)) hwide

private theorem near_of_five (S : Schedule 4) (i : Fin 4) {t₀ x t : ℝ}
    (h : ∀ T ∈ Set.Icc (t₀ + 1) (t₀ + 5), ∃ s ∈ Set.Ico (T - 1) T, S.pos i s = x)
    (ht : t ∈ Set.Ico (t₀ + 1 / 2) (t₀ + 1 / 2 + 4)) : |S.pos i t - x| ≤ S.v i / 2 := by
  obtain ⟨s, hs, hsx⟩ := h (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : |t - s| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  calc |S.pos i t - x| = |S.pos i t - S.pos i s| := by rw [hsx]
    _ ≤ S.v i * |t - s| := S.speed i t s
    _ ≤ S.v i * (1 / 2) := mul_le_mul_of_nonneg_left hd (S.v_nonneg i)
    _ = S.v i / 2 := by ring

theorem four_agents_of_endpoint_windows (S : Schedule 4) (h : Patrols S) (a b : Fin 4) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ha : ∀ T ∈ Set.Icc (t₀ + 1) (t₀ + 5), ∃ s ∈ Set.Ico (T - 1) T, S.pos a s = 0)
    (hb : ∀ T ∈ Set.Icc (t₀ + 1) (t₀ + 5), ∃ s ∈ Set.Ico (T - 1) T, S.pos b s = S.L) :
    S.L ≤ (∑ i, S.v i) / 2 := by
  rcases eq_or_ne a b with rfl | hab
  · obtain ⟨t, ht, hp⟩ := hb (t₀ + 2) (by constructor <;> linarith)
    have hnear := near_of_five S a ha (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hp, sub_zero, abs_of_nonneg (S.L_nonneg a)] at hnear
    have hv : S.v a ≤ ∑ j, S.v j := Finset.single_le_sum (fun j _ => S.v_nonneg j) (Finset.mem_univ a)
    linarith
  by_contra! hL
  obtain ⟨c, d, hcd, hca, hcb, hda, hdb, hall⟩ := fin4_others a b hab
  have huniv : (Finset.univ : Finset (Fin 4)) = {c, d, a, b} := by
    ext j
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using hall j
  have hsum : ∑ j, S.v j = S.v c + S.v d + S.v a + S.v b := by
    rw [huniv, Finset.sum_insert (by simp [hcd, hca, hcb]), Finset.sum_insert (by simp [hda, hdb]),
      Finset.sum_insert (by simp [hab]), Finset.sum_singleton]; ring
  set δ := (S.L - (∑ j, S.v j) / 2) / 4 with hδ
  have hd : 0 < δ := by rw [hδ]; linarith
  let e : Fin 2 → Fin 4 := ![c, d]
  obtain ⟨i, hi, t, ht, hx⟩ := other_visits_interval S h e (a := S.v a / 2 + δ) (b := S.L - S.v b / 2 - δ)
    (t₀ := t₀ + 1 / 2) (by linarith [S.v_nonneg a]) (by linarith [S.v_nonneg b]) (by linarith)
    (by change (S.v c + S.v d) / 2 < _; linarith)
  rcases hall i with rfl | rfl | rfl | rfl
  · exact hi 0 rfl
  · exact hi 1 rfl
  · have hn := near_of_five S i ha ht
    rw [sub_zero, abs_of_nonneg (S.inside i t).1] at hn
    linarith [hx.1]
  · have hn := near_of_five S i hb ht
    rw [abs_of_nonpos (by linarith [(S.inside i t).2])] at hn
    linarith [hx.2]

def SwitchWithin {k : ℕ} (S : Schedule k) (x start stop : ℝ) (a b : Fin k) : Prop :=
  ∃ u v : ℝ, a ≠ b ∧ start ≤ u ∧ u ≤ v ∧ v < stop ∧ v ≤ u + 1 ∧
    S.pos a u = x ∧ S.pos b v = x ∧ ∀ j t, u < t → t < v → S.pos j t ≠ x

def HasSwitch {k : ℕ} (S : Schedule k) (x start stop : ℝ) : Prop := ∃ a b, SwitchWithin S x start stop a b

private theorem switch_of_visits {k : ℕ} (S : Schedule k) (h : Patrols S) {x u v start stop : ℝ}
    (hx : x ∈ Set.Icc 0 S.L) (hs : 0 ≤ start) (a b : Fin k) (hab : a ≠ b)
    (hu : u ∈ Set.Ico start stop) (hv : v ∈ Set.Ico start stop) (huv : u ≤ v)
    (ha : S.pos a u = x) (hb : S.pos b v = x) : HasSwitch S x start stop := by
  obtain ⟨ta, tb, j, hja, hut, hatb, htv, hgap, h0, h1, hquiet⟩ :=
    consecutive_between S h x hx a u v (hs.trans hu.1) huv ha ⟨b, hab.symm, hb⟩
  exact ⟨a, j, ta, tb, hja.symm, hu.1.trans hut, hatb, htv.trans_lt hv.2, hgap, h0, h1, hquiet⟩

private theorem keeper_of_no_switch {k : ℕ} (S : Schedule k) (h : Patrols S) {x t₀ : ℝ}
    (hx : x ∈ Set.Icc 0 S.L) (ht₀ : 0 ≤ t₀) (hno : ¬ HasSwitch S x t₀ (t₀ + 5)) :
    ∃ a, ∀ T ∈ Set.Icc (t₀ + 1) (t₀ + 5), ∃ s ∈ Set.Ico (T - 1) T, S.pos a s = x := by
  obtain ⟨a, u, hu, ha⟩ := h x hx (t₀ + 1) (by linarith)
  have hus : u ∈ Set.Ico t₀ (t₀ + 5) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨a, ?_⟩
  intro T hT
  obtain ⟨b, v, hv, hb⟩ := h x hx T (by linarith [hT.1])
  by_cases hab : a = b
  · exact ⟨v, hv, hab ▸ hb⟩
  have hvs : v ∈ Set.Ico t₀ (t₀ + 5) := ⟨by linarith [hv.1, hT.1], by linarith [hv.2, hT.2]⟩
  rcases le_total u v with huv | hvu
  · exact (hno (switch_of_visits S h hx ht₀ a b hab hus hvs huv ha hb)).elim
  · exact (hno (switch_of_visits S h hx ht₀ b a (Ne.symm hab) hvs hus hvu hb ha)).elim

theorem four_agents_switch_in_five (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) : HasSwitch S 0 t₀ (t₀ + 5) ∨ HasSwitch S S.L t₀ (t₀ + 5) := by
  by_contra! hno
  obtain ⟨a, ha⟩ := keeper_of_no_switch S h ⟨le_rfl, S.L_nonneg 0⟩ ht₀ hno.1
  obtain ⟨b, hb⟩ := keeper_of_no_switch S h ⟨S.L_nonneg 0, le_rfl⟩ ht₀ hno.2
  exact (not_le_of_gt hL) (four_agents_of_endpoint_windows S h a b ht₀ ha hb)

end Patrolling
