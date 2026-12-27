import Bound.ThreeAgents
import Bound.OrderedPairs.Main

namespace Patrolling

open OrderedPairs

def KeepEnd0 (S : Schedule 4) (a b : Fin 4) : Prop :=
  ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), S.pos a u = 0 ∨ S.pos b u = 0

def KeepEndL (S : Schedule 4) (c d : Fin 4) : Prop :=
  ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), S.pos c u = S.L ∨ S.pos d u = S.L

def RangesMeet (S : Schedule 4) (a b : Fin 4) : Prop :=
  ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), ∃ w ∈ Set.Icc t (t + 1), S.pos a u = S.pos b w

private theorem sum_four (v : Fin 4 → ℝ) (a b c d : Fin 4) (hall : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) :
    ∑ i, v i = v a + v b + v c + v d := by
  have hs : Function.Surjective ![a, b, c, d] := by
    intro i
    rcases hall i with e | e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨2, by simp [e]⟩
    · exact ⟨3, by simp [e]⟩
  have hb : Function.Bijective ![a, b, c, d] := ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  rw [← hb.sum_comp v, Fin.sum_univ_four]
  simp

private theorem exists_pair (f g : ℝ → ℝ) (vf vg : ℝ) (hvf : 0 < vf) (hvg : 0 < vg)
    (lf : ∀ s t, |f s - f t| ≤ vf * |s - t|) (lg : ∀ s t, |g s - g t| ≤ vg * |s - t|)
    (f0 : ∀ t, 0 ≤ f t) (g0 : ∀ t, 0 ≤ g t)
    (home : ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), f u = 0 ∨ g u = 0)
    (meet : ∀ t, 0 ≤ t → ∃ u ∈ Set.Icc t (t + 1), ∃ w ∈ Set.Icc t (t + 1), f u = g w) :
    ∃ X : Pair, X.c = (vf + vg) / 2 ∧
      ∀ t y, X.Within t y ↔ ∀ u ∈ Set.Icc t (t + 1), f u ≤ y ∧ g u ≤ y := by
  rcases le_total vf vg with hle | hle
  · exact ⟨⟨vf, vg, f, g, hvf, hle, lf, lg, f0, g0, home, meet⟩, rfl, fun t y => Iff.rfl⟩
  · refine ⟨⟨vg, vf, g, f, hvg, hle, lg, lf, g0, f0, ?_, ?_⟩, ?_, ?_⟩
    · intro t ht
      obtain ⟨u, hu, hz⟩ := home t ht
      exact ⟨u, hu, hz.symm⟩
    · intro t ht
      obtain ⟨u, hu, w, hw, huw⟩ := meet t ht
      exact ⟨w, hw, u, hu, huw.symm⟩
    · show (vg + vf) / 2 = (vf + vg) / 2
      ring
    · intro t y
      constructor <;> intro H u hu <;> exact (H u hu).symm

private theorem separated_of_no_meet {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {s e : ℝ}
    (hse : s ≤ e) (hno : ∀ u ∈ Set.Icc s e, ∀ w ∈ Set.Icc s e, f u ≠ g w) :
    (∃ y, (∀ u ∈ Set.Icc s e, f u < y) ∧ ∀ w ∈ Set.Icc s e, y < g w) ∨
      ∃ y, (∀ u ∈ Set.Icc s e, g u < y) ∧ ∀ w ∈ Set.Icc s e, y < f w := by
  have hne : (Set.Icc s e).Nonempty := Set.nonempty_Icc.2 hse
  obtain ⟨um, hum, hfm⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  obtain ⟨uM, huM, hfM⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuousOn
  obtain ⟨wm, hwm, hgm⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  obtain ⟨wM, hwM, hgM⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  rw [isMinOn_iff] at hfm hgm
  rw [isMaxOn_iff] at hfM hgM
  rcases lt_or_ge (f uM) (g wm) with h1 | h1
  · left
    refine ⟨(f uM + g wm) / 2, fun u hu => ?_, fun w hw => ?_⟩
    · linarith [hfM u hu]
    · linarith [hgm w hw]
  rcases lt_or_ge (g wM) (f um) with h2 | h2
  · right
    refine ⟨(g wM + f um) / 2, fun u hu => ?_, fun w hw => ?_⟩
    · linarith [hgM u hu]
    · linarith [hfm w hw]
  exfalso

  have hz1 : max (f um) (g wm) ∈ Set.Icc (f um) (f uM) := ⟨le_max_left _ _, max_le (hfm uM huM) h1⟩
  have hz2 : max (f um) (g wm) ∈ Set.Icc (g wm) (g wM) := ⟨le_max_right _ _, max_le h2 (hgm wM hwM)⟩
  obtain ⟨u, hu, hfu⟩ := isPreconnected_Icc.intermediate_value hum huM hf.continuousOn hz1
  obtain ⟨w, hw, hgw⟩ := isPreconnected_Icc.intermediate_value hwm hwM hg.continuousOn hz2
  exact hno u hu w hw (hfu.trans hgw.symm)

private theorem left_pair (S : Schedule 4) (hv : ∀ i, 0 < S.v i) (a b : Fin 4)
    (h0 : KeepEnd0 S a b) (hm : RangesMeet S a b) :
    ∃ X : Pair, X.c = (S.v a + S.v b) / 2 ∧
      ∀ t y, X.Within t y ↔ ∀ u ∈ Set.Icc t (t + 1), S.pos a u ≤ y ∧ S.pos b u ≤ y :=
  exists_pair (S.pos a) (S.pos b) (S.v a) (S.v b) (hv a) (hv b) (S.speed a) (S.speed b)
    (fun t => (S.inside a t).1) (fun t => (S.inside b t).1) h0 hm

private theorem keepEnd0_reflect_iff (S : Schedule 4) (c d : Fin 4) :
    KeepEnd0 S.reflect c d ↔ KeepEndL S c d := by
  constructor
  · intro H t ht
    obtain ⟨u, hu, hz⟩ := H t ht
    have hz' : S.L - S.pos c u = 0 ∨ S.L - S.pos d u = 0 := hz
    rcases hz' with e | e
    · exact ⟨u, hu, Or.inl (by linarith)⟩
    · exact ⟨u, hu, Or.inr (by linarith)⟩
  · intro H t ht
    obtain ⟨u, hu, hz⟩ := H t ht
    refine ⟨u, hu, ?_⟩
    show S.L - S.pos c u = 0 ∨ S.L - S.pos d u = 0
    rcases hz with e | e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

private theorem rangesMeet_reflect_iff (S : Schedule 4) (c d : Fin 4) :
    RangesMeet S.reflect c d ↔ RangesMeet S c d := by
  constructor
  · intro H t ht
    obtain ⟨u, hu, w, hw, e⟩ := H t ht
    have e' : S.L - S.pos c u = S.L - S.pos d w := e
    exact ⟨u, hu, w, hw, by linarith⟩
  · intro H t ht
    obtain ⟨u, hu, w, hw, e⟩ := H t ht
    refine ⟨u, hu, w, hw, ?_⟩
    show S.L - S.pos c u = S.L - S.pos d w
    rw [e]

private theorem pairs_pos (S : Schedule 4) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (a b c d : Fin 4)
    (hall : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (h0 : KeepEnd0 S a b) (hm : RangesMeet S a b) (hL : KeepEndL S c d) (hm' : RangesMeet S c d) :
    S.L ≤ (S.v a + S.v b + S.v c + S.v d) / 2 := by
  obtain ⟨X, hXc, hXW⟩ := left_pair S hv a b h0 hm

  obtain ⟨Y, hYc, hYW⟩ : ∃ Y : Pair, Y.c = (S.v c + S.v d) / 2 ∧
      ∀ t y, Y.Within t y ↔ ∀ u ∈ Set.Icc t (t + 1), S.L - S.pos c u ≤ y ∧ S.L - S.pos d u ≤ y :=
    left_pair S.reflect hv c d ((keepEnd0_reflect_iff S c d).2 hL) ((rangesMeet_reflect_iff S c d).2 hm')
  have hC : Coupled X Y S.L := by
    intro t ht y y' hX hY
    have hX' := (hXW t y).1 hX
    have hY' := (hYW t y').1 hY
    by_contra hlt
    have hlt' : y + y' < S.L := not_le.1 hlt
    have ht' : t ∈ Set.Icc t (t + 1) := ⟨le_rfl, by linarith⟩
    have hy0 : 0 ≤ y := (S.inside a t).1.trans (hX' t ht').1
    have hy0' : 0 ≤ y' := by
      have h1 := (hY' t ht').1
      have h2 := (S.inside c t).2
      linarith

    obtain ⟨i, r, hr, hi⟩ := h ((y + (S.L - y')) / 2) ⟨by linarith, by linarith⟩ (t + 1) (by linarith)
    have hr' : r ∈ Set.Icc t (t + 1) := ⟨by linarith [hr.1], hr.2.le⟩
    have hXr := hX' r hr'
    have hYr := hY' r hr'
    rcases hall i with e | e | e | e <;> rw [e] at hi <;> linarith [hXr.1, hXr.2, hYr.1, hYr.2]
  have hb := pairs_bound X Y S.L hC
  rw [hXc, hYc] at hb
  linarith

theorem pairs_partition (S : Schedule 4) (h : Patrols S) (a b c d : Fin 4)
    (hall : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (h0 : KeepEnd0 S a b) (hm : RangesMeet S a b) (hL : KeepEndL S c d) (hm' : RangesMeet S c d) :
    S.L ≤ (∑ i, S.v i) / 2 := by
  rw [sum_four S.v a b c d hall]
  by_contra hgain
  have hgain' : (S.v a + S.v b + S.v c + S.v d) / 2 < S.L := not_le.1 hgain

  set δ := (S.L - (S.v a + S.v b + S.v c + S.v d) / 2) / 4 with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by norm_num)
  have h' : S.L ≤ (S.v a + δ + (S.v b + δ) + (S.v c + δ) + (S.v d + δ)) / 2 :=
    pairs_pos (S.bump δ hδ0.le) h (fun i => by show 0 < S.v i + δ; linarith [S.v_nonneg i]) a b c d hall
      h0 hm hL hm'
  linarith

theorem pair_split_fails_late (S : Schedule 4) (h : Patrols S) (hgain : (∑ i, S.v i) / 2 < S.L)
    (a b c d : Fin 4) (hall : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) (N : ℝ) :
    ∃ t, N ≤ t ∧
      ((∀ u ∈ Set.Icc t (t + 1), S.pos a u ≠ 0 ∧ S.pos b u ≠ 0) ∨
       (∀ u ∈ Set.Icc t (t + 1), ∀ w ∈ Set.Icc t (t + 1), S.pos a u ≠ S.pos b w) ∨
       (∀ u ∈ Set.Icc t (t + 1), S.pos c u ≠ S.L ∧ S.pos d u ≠ S.L) ∨
       (∀ u ∈ Set.Icc t (t + 1), ∀ w ∈ Set.Icc t (t + 1), S.pos c u ≠ S.pos d w)) := by
  by_contra hno
  obtain ⟨t₀, h0, hN⟩ : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ N ≤ t₀ := ⟨max 0 N, le_max_left _ _, le_max_right _ _⟩

  have hwin : ∀ t u : ℝ, u ∈ Set.Icc (t + t₀) (t + t₀ + 1) → u - t₀ ∈ Set.Icc t (t + 1) :=
    fun t u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hpos : ∀ (i : Fin 4) (u : ℝ), (S.shift t₀).pos i (u - t₀) = S.pos i u := by
    intro i u
    show S.pos i (u - t₀ + t₀) = S.pos i u
    rw [sub_add_cancel]

  refine not_le.mpr hgain (pairs_partition (S.shift t₀) (h.shift h0) a b c d hall ?_ ?_ ?_ ?_)
  · intro t ht
    by_contra hA
    refine hno ⟨t + t₀, by linarith, Or.inl fun u hu => ⟨fun e => hA ?_, fun e => hA ?_⟩⟩
    · exact ⟨u - t₀, hwin t u hu, Or.inl ((hpos a u).trans e)⟩
    · exact ⟨u - t₀, hwin t u hu, Or.inr ((hpos b u).trans e)⟩
  · intro t ht
    by_contra hB
    refine hno ⟨t + t₀, by linarith, Or.inr (Or.inl fun u hu w hw e => hB ?_)⟩
    exact ⟨u - t₀, hwin t u hu, w - t₀, hwin t w hw, ((hpos a u).trans e).trans (hpos b w).symm⟩
  · intro t ht
    by_contra hC
    refine hno ⟨t + t₀, by linarith, Or.inr (Or.inr (Or.inl fun u hu => ⟨fun e => hC ?_, fun e => hC ?_⟩))⟩
    · exact ⟨u - t₀, hwin t u hu, Or.inl ((hpos c u).trans e)⟩
    · exact ⟨u - t₀, hwin t u hu, Or.inr ((hpos d u).trans e)⟩
  · intro t ht
    by_contra hD
    refine hno ⟨t + t₀, by linarith, Or.inr (Or.inr (Or.inr fun u hu w hw e => hD ?_))⟩
    exact ⟨u - t₀, hwin t u hu, w - t₀, hwin t w hw, ((hpos c u).trans e).trans (hpos d w).symm⟩

end Patrolling
