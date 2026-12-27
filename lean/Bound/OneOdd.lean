import Bound.Points

namespace Patrolling

theorem Schedule.tr2s {k : ℕ} (S : Schedule k) {i : Fin k} {s t c d u w a₀ m₀ a₁ m₁ : ℝ} (hv : S.v i = d)
    (hd : 0 < d) (hu : u = c * d) (hw : w = c / d) (hs : S.pos i s = a₀ * c + m₀ * u)
    (ht : S.pos i t = a₁ * c + m₁ * u) (hst : s ≤ t) : (a₁ - a₀) * w + (m₁ - m₀) * c ≤ t - s := by
  have h := S.tr2 hv hs ht hst
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((a₁ - a₀) * w + (m₁ - m₀) * c) * d = a₁ * c + m₁ * u - (a₀ * c + m₀ * u) := by
    rw [hu]; linear_combination (a₁ - a₀) * hwd
  have h2 : ((a₁ - a₀) * w + (m₁ - m₀) * c) * d ≤ (t - s) * d := by rw [e]; linarith
  exact le_of_mul_le_mul_right h2 hd

theorem Schedule.tr1s {k : ℕ} (S : Schedule k) {i : Fin k} {s t c d u w a₀ m₀ a₁ m₁ : ℝ} (hv : S.v i = d)
    (hd : 0 < d) (hu : u = c * d) (hw : w = c / d) (hs : S.pos i s = a₀ * c + m₀ * u)
    (ht : S.pos i t = a₁ * c + m₁ * u) (hst : s ≤ t) : (a₀ - a₁) * w + (m₀ - m₁) * c ≤ t - s := by
  have h := S.tr1 hv hs ht hst
  have hwd : w * d = c := by rw [hw]; field_simp
  have e : ((a₀ - a₁) * w + (m₀ - m₁) * c) * d = a₀ * c + m₀ * u - (a₁ * c + m₁ * u) := by
    rw [hu]; linear_combination (a₀ - a₁) * hwd
  have h2 : ((a₀ - a₁) * w + (m₀ - m₁) * c) * d ≤ (t - s) * d := by rw [e]; linarith
  exact le_of_mul_le_mul_right h2 hd

open Finset in
theorem lemmaA_of' {k : ℕ} (hk : ∀ S : Schedule k, Patrols S → S.L ≤ (∑ i, S.v i) / 2)
    (S : Schedule (k + 1)) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (i : Fin (k + 1)) (honly : ∀ j s, t₀ ≤ s → S.pos j s = 0 → S.pos i s = 0) : False := by
  have hvi := S.v_nonneg i
  have hsum : ∑ j, S.v j = S.v i + ∑ j : Fin k, S.v (i.succAbove j) := Fin.sum_univ_succAbove _ i
  set ε := (S.L - (∑ j, S.v j) / 2) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hrest : 0 ≤ ∑ j : Fin k, S.v (i.succAbove j) :=
    Finset.sum_nonneg (fun j _ => S.v_nonneg _)
  set a := S.v i / 2 + ε with ha
  have haL : a ≤ S.L := by linarith
  have ha0 : 0 ≤ a := by positivity
  have hstay : ∀ t, t₀ + 1 / 2 ≤ t → S.pos i t < a := by
    intro t ht
    obtain ⟨j, s, hs, hjs⟩ := h 0 ⟨le_refl _, S.L_nonneg i⟩ (t + 1 / 2) (by linarith)
    have his := honly j s (by linarith [hs.1]) hjs
    have hsp := S.speed i t s
    rw [his, sub_zero, abs_of_nonneg (S.inside i t).1] at hsp
    have hd : |t - s| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have := mul_le_mul_of_nonneg_left hd hvi
    linarith
  set S' := (S.shift (t₀ + 1 / 2)).clip i.succAbove a haL with hS'
  have hS'p : Patrols S' := by
    refine (h.shift (by linarith)).clip i.succAbove haL ha0 ?_
    intro j t ht hne
    have hji : j = i := by
      by_contra hji
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hji
      exact hne m hm
    subst hji
    exact hstay (t + (t₀ + 1 / 2)) (by linarith)
  have := hk S' hS'p
  have hL' : S'.L = S.L - a := rfl
  have hv' : ∑ j, S'.v j = ∑ j : Fin k, S.v (i.succAbove j) := rfl
  rw [hL', hv'] at this
  linarith

def Schedule.sort2 {k : ℕ} (S : Schedule k) (i j : Fin k) (hv : S.v i = S.v j) : Schedule k where
  L := S.L
  v := S.v
  pos a t := if a = i then min (S.pos i t) (S.pos j t) else if a = j then max (S.pos i t) (S.pos j t) else S.pos a t
  speed a s t := by
    have hi := S.speed i s t
    have hj := S.speed j s t
    show |(if a = i then min (S.pos i s) (S.pos j s) else if a = j then max (S.pos i s) (S.pos j s) else S.pos a s)
        - (if a = i then min (S.pos i t) (S.pos j t) else if a = j then max (S.pos i t) (S.pos j t) else S.pos a t)|
        ≤ S.v a * |s - t|
    split_ifs with hai haj
    · rw [hai]
      rw [← hv] at hj
      exact le_trans (abs_min_sub_min_le_max _ _ _ _) (max_le hi hj)
    · rw [haj]
      rw [hv] at hi
      exact le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le hi hj)
    · exact S.speed a s t
  inside a t := by
    have hi := S.inside i t
    have hj := S.inside j t
    show (if a = i then min (S.pos i t) (S.pos j t) else if a = j then max (S.pos i t) (S.pos j t) else S.pos a t)
        ∈ Set.Icc 0 S.L
    split_ifs with hai haj
    · exact ⟨le_min hi.1 hj.1, le_trans (min_le_left _ _) hi.2⟩
    · exact ⟨le_trans hi.1 (le_max_left _ _), max_le hi.2 hj.2⟩
    · exact S.inside a t

theorem Schedule.sort2_pos_left {k : ℕ} (S : Schedule k) (i j : Fin k) (hv : S.v i = S.v j) (t : ℝ) :
    (S.sort2 i j hv).pos i t = min (S.pos i t) (S.pos j t) := by
  show (if i = i then min (S.pos i t) (S.pos j t) else _) = _
  simp

theorem Schedule.sort2_pos_right {k : ℕ} (S : Schedule k) {i j : Fin k} (hij : i ≠ j) (hv : S.v i = S.v j) (t : ℝ) :
    (S.sort2 i j hv).pos j t = max (S.pos i t) (S.pos j t) := by
  show (if j = i then _ else if j = j then max (S.pos i t) (S.pos j t) else _) = _
  simp [Ne.symm hij]

theorem Schedule.sort2_pos_other {k : ℕ} (S : Schedule k) {i j a : Fin k} (hai : a ≠ i) (haj : a ≠ j)
    (hv : S.v i = S.v j) (t : ℝ) : (S.sort2 i j hv).pos a t = S.pos a t := by
  show (if a = i then _ else if a = j then _ else S.pos a t) = _
  simp [hai, haj]

theorem Patrols.sort2 {k : ℕ} {S : Schedule k} (h : Patrols S) {i j : Fin k} (hij : i ≠ j) (hv : S.v i = S.v j) :
    Patrols (S.sort2 i j hv) := by
  intro x hx T hT
  obtain ⟨a, t, ht, hp⟩ := h x hx T hT
  by_cases hai : a = i
  · subst hai
    rcases le_total (S.pos a t) (S.pos j t) with hle | hle
    · exact ⟨a, t, ht, by rw [S.sort2_pos_left, min_eq_left hle]; exact hp⟩
    · exact ⟨j, t, ht, by rw [S.sort2_pos_right hij, max_eq_left hle]; exact hp⟩
  · by_cases haj : a = j
    · subst haj
      rcases le_total (S.pos i t) (S.pos a t) with hle | hle
      · exact ⟨a, t, ht, by rw [S.sort2_pos_right hij, max_eq_right hle]; exact hp⟩
      · exact ⟨i, t, ht, by rw [S.sort2_pos_left, min_eq_right hle]; exact hp⟩
    · exact ⟨a, t, ht, by rw [S.sort2_pos_other hai haj]; exact hp⟩

theorem odd_at_end0 (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L) (h12 : S.v 1 = S.v 2)
    (h13 : S.v 1 = S.v 3) (hoff : OffEnd0 S 0) : False := by
  obtain ⟨N, hN⟩ := hoff
  have hp1 : Patrols (S.sort2 1 2 h12) := h.sort2 (by decide) h12
  have hp2 : Patrols ((S.sort2 1 2 h12).sort2 1 3 h13) := hp1.sort2 (by decide) h13
  refine lemmaA_of' three_agents_all ((S.sort2 1 2 h12).sort2 1 3 h13) hp2 hL (max N 0) (le_max_right _ _) 1 ?_
  intro j s hs hj
  have hNs : N ≤ s := le_trans (le_max_left _ _) hs
  have h1 := (S.inside 1 s).1
  have h2 := (S.inside 2 s).1
  have h3 := (S.inside 3 s).1
  have e1 : ((S.sort2 1 2 h12).sort2 1 3 h13).pos 1 s = min (min (S.pos 1 s) (S.pos 2 s)) (S.pos 3 s) := by
    simp [Schedule.sort2]
  rw [e1]
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · have e0 : ((S.sort2 1 2 h12).sort2 1 3 h13).pos 0 s = S.pos 0 s := by simp [Schedule.sort2]
    rw [e0] at hj
    exact absurd hj (hN s hNs)
  · rw [e1] at hj
    exact hj
  · have e2 : ((S.sort2 1 2 h12).sort2 1 3 h13).pos 2 s = max (S.pos 1 s) (S.pos 2 s) := by simp [Schedule.sort2]
    rw [e2] at hj
    have ha : S.pos 1 s ≤ 0 := by rw [← hj]; exact le_max_left _ _
    apply le_antisymm
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ha
    · exact le_min (le_min h1 h2) h3
  · have e3 : ((S.sort2 1 2 h12).sort2 1 3 h13).pos 3 s
        = max (min (S.pos 1 s) (S.pos 2 s)) (S.pos 3 s) := by simp [Schedule.sort2]
    rw [e3] at hj
    have ha : min (S.pos 1 s) (S.pos 2 s) ≤ 0 := by rw [← hj]; exact le_max_left _ _
    apply le_antisymm
    · exact le_trans (min_le_left _ _) ha
    · exact le_min (le_min h1 h2) h3

theorem odd_of_roots (S : Schedule 4) (h : Patrols S) (h12 : S.v 1 = S.v 2) (h13 : S.v 1 = S.v 3) (U : ℝ)
    (hU : (∑ i, S.v i) / 2 < U)
    (hno : ∀ T : Schedule 4, Patrols T → T.v = S.v → (∑ i, S.v i) / 2 < T.L → T.L ≤ U →
      ∀ j : Fin 4, j ≠ 0 → NoRoot T 0 j) : S.L ≤ (∑ i, S.v i) / 2 := by
  by_contra hcon
  push Not at hcon
  have hsum0 : 0 ≤ ∑ i, S.v i := Finset.sum_nonneg (fun i _ => S.v_nonneg i)
  have hL'1 : (∑ i, S.v i) / 2 < min S.L U := lt_min hcon hU
  have hL'2 : min S.L U ≤ U := min_le_right _ _
  have hL'0 : 0 ≤ min S.L U := by linarith
  have h' : Patrols (S.shorten (min S.L U) hL'0) := h.shorten hL'0 (min_le_left _ _)
  have hLS : (∑ i, (S.shorten (min S.L U) hL'0).v i) / 2 < (S.shorten (min S.L U) hL'0).L := hL'1
  have hA := twoAtEnd0_four _ h' hLS
  have hoff : OffEnd0 (S.shorten (min S.L U) hL'0) 0 :=
    off_end0_of_out _ h' hA 0 (fun _ => False) (fun _ hF => hF.elim)
      (fun b hb _ => hno _ h' rfl hL'1 hL'2 b hb)
  exact odd_at_end0 _ h' hLS h12 h13 hoff

theorem odd_of_roots_in (S : Schedule 4) (h : Patrols S) (h12 : S.v 1 = S.v 2) (h13 : S.v 1 = S.v 3) (U : ℝ)
    (hU : (∑ i, S.v i) / 2 < U)
    (hno : ∀ T : Schedule 4, Patrols T → T.v = S.v → (∑ i, S.v i) / 2 < T.L → T.L ≤ U →
      ∀ j : Fin 4, j ≠ 0 → NoRoot T j 0) : S.L ≤ (∑ i, S.v i) / 2 := by
  by_contra hcon
  push Not at hcon
  have hsum0 : 0 ≤ ∑ i, S.v i := Finset.sum_nonneg (fun i _ => S.v_nonneg i)
  have hL'1 : (∑ i, S.v i) / 2 < min S.L U := lt_min hcon hU
  have hL'2 : min S.L U ≤ U := min_le_right _ _
  have hL'0 : 0 ≤ min S.L U := by linarith
  have h' : Patrols (S.shorten (min S.L U) hL'0) := h.shorten hL'0 (min_le_left _ _)
  have hLS : (∑ i, (S.shorten (min S.L U) hL'0).v i) / 2 < (S.shorten (min S.L U) hL'0).L := hL'1
  have hA := twoAtEnd0_four _ h' hLS
  have hoff : OffEnd0 (S.shorten (min S.L U) hL'0) 0 :=
    off_end0_of_in _ h' hA 0 (fun _ => False) (fun _ hF => hF.elim)
      (fun b hb _ => hno _ h' rfl hL'1 hL'2 b hb)
  exact odd_at_end0 _ h' hLS h12 h13 hoff

end Patrolling
