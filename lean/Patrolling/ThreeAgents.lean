import Patrolling.Tools

namespace Patrolling

theorem pair_between_through {k : ℕ} (S : Schedule k) {H : ℝ} (h : PatrolsThrough S H) (x : ℝ) (hx : x ∈ Set.Icc 0 S.L) (A B : Fin k)
    (t s : ℝ) (ht : 1 ≤ t) (hts : t ≤ s) (hA : S.pos A t = x) (hB : S.pos B s = x)
    (hthird : ∀ c u, c ≠ A → c ≠ B → t < u → u < s → S.pos c u ≠ x)
    (hend : s ≤ H) :
    ∃ g f : ℝ, t ≤ g ∧ g ≤ f ∧ f ≤ s ∧ f ≤ g + 1 ∧ S.pos A g = x ∧ S.pos B f = x := by
  obtain ⟨f, hf, hBf, hf_min⟩ := S.first_visit B x t s ⟨s, ⟨hts, le_refl _⟩, hB⟩
  obtain ⟨g, hg, hAg, hg_max⟩ := S.last_visit A x t f ⟨t, ⟨le_refl _, hf.1⟩, hA⟩
  refine ⟨g, f, hg.1, hg.2, hf.2, ?_, hAg, hBf⟩
  by_contra hgap
  push Not at hgap
  obtain ⟨c, u, hu, hcu⟩ := h x hx f ⟨by linarith [hf.1], hf.2.trans hend⟩
  have hgu : g < u := by linarith [hu.1]
  have huf : u < f := hu.2
  by_cases hcA : c = A
  · subst hcA
    have := hg_max u ⟨by linarith [hg.1], huf.le⟩ hcu
    linarith
  · by_cases hcB : c = B
    · subst hcB
      have := hf_min u ⟨by linarith [hg.1], by linarith [hf.2]⟩ hcu
      linarith
    · exact hthird c u hcA hcB (by linarith [hg.1]) (by linarith [hf.2]) hcu

theorem lemma7_through (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (t s : ℝ) (ht : 2 ≤ t) (hs : 2 ≤ s)
    (hQt : S.pos Q t = 0) (hRs : S.pos R s = 0)
    (hend : max t s + 3*(S.L/(S.v P + S.v Q + S.v R)) ≤ H) :
    ∃ u, min t s < u ∧ u < max t s ∧ S.pos P u = 0 := by
  have hr : 0 ≤ S.L/(S.v P + S.v Q + S.v R) := div_nonneg (S.L_nonneg P) (by linarith [hv P,hv Q,hv R])
  have capT := le_max_left t s
  have capS := le_max_right t s
  have hx : (0 : ℝ) ∈ Set.Icc 0 S.L := ⟨le_refl _, S.L_nonneg P⟩
  by_contra hno
  push Not at hno
  rcases le_total t s with hts | hst
  · have hthird : ∀ c u, c ≠ Q → c ≠ R → t < u → u < s → S.pos c u ≠ 0 := by
      intro c u hcQ hcR htu hus hcu
      have hcP : c = P := fin3_third Q R P hQR hPQ hPR c hcQ hcR
      subst hcP
      exact hno u (by rw [min_eq_left hts]; exact htu) (by rw [max_eq_right hts]; exact hus) hcu
    obtain ⟨g, f, htg, hgf, hfs, hfg, hQg, hRf⟩ := pair_between_through S h 0 hx Q R t s (by linarith) hts hQt hRs hthird (by linarith)
    exact lemma7_core_through S h hv P Q R hPQ hPR hQR hRQ hQP hL g f (by linarith) hgf hfg hQg hRf (by linarith)
  · have hthird : ∀ c u, c ≠ R → c ≠ Q → s < u → u < t → S.pos c u ≠ 0 := by
      intro c u hcR hcQ hsu hut hcu
      have hcP : c = P := fin3_third Q R P hQR hPQ hPR c hcQ hcR
      subst hcP
      exact hno u (by rw [min_eq_right hst]; exact hsu) (by rw [max_eq_left hst]; exact hut) hcu
    obtain ⟨g, f, hsg, hgf, hft, hfg, hRg, hQf⟩ := pair_between_through S h 0 hx R Q s t (by linarith) hst hRs hQt hthird (by linarith)
    exact lemma7_core_rev_through S h hv P Q R hPQ hPR hQR hRQ hQP hL f g (by linarith) hgf hfg hQf hRg (by linarith)

theorem lemma7_end_L_through (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (t s : ℝ) (ht : 2 ≤ t) (hs : 2 ≤ s)
    (hQt : S.pos Q t = S.L) (hRs : S.pos R s = S.L)
    (hend : max t s + 3*(S.L/(S.v P + S.v Q + S.v R)) ≤ H) :
    ∃ u, min t s < u ∧ u < max t s ∧ S.pos P u = S.L := by
  obtain ⟨u, h1, h2, hu⟩ := lemma7_through S.reflect h.reflect hv P Q R hPQ hPR hQR hRQ hQP hL t s ht hs
    (by show S.L - S.pos Q t = 0; rw [hQt, sub_self])
    (by show S.L - S.pos R s = 0; rw [hRs, sub_self]) hend
  exact ⟨u, h1, h2, by simp only [Schedule.reflect] at hu; linarith⟩

theorem config_end0 (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (hsum : ∑ i, S.v i = S.v P + S.v Q + S.v R) (T₀ : ℝ) (hT₀ : 0 ≤ T₀)
    (hQ0 : ∀ t, ∃ s, t ≤ s ∧ S.pos Q s = 0) :
    ∃ t₁ t₂, T₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₁ + 1 ∧ S.pos P t₁ = 0 ∧ S.pos Q t₂ = 0 := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 S.L := ⟨le_refl _, S.L_nonneg P⟩
  have hL' : (∑ i, S.v i) / 2 < S.L := by rw [hsum]; exact hL
  obtain ⟨j, s, hs, hjs, hjQ⟩ : ∃ j s, T₀ + 2 ≤ s ∧ S.pos j s = 0 ∧ j ≠ Q := by
    by_contra hno
    push Not at hno
    exact lemmaA_three S h hL' (T₀ + 2) (by linarith) Q (fun j s hs hjs => hno j s hs hjs)
  obtain ⟨t, ht, hQt⟩ := hQ0 s
  obtain ⟨g, f, b, hbQ, hsg, hgf, hft, hfg, hbg, hQf, -⟩ :=
    arrival S h 0 hx Q s t (by linarith) ht hQt ⟨j, hjQ, hjs⟩
  rcases eq_or_ne b R with rfl | hbR
  · exact absurd (lemma7_core_rev S h hv P Q b hPQ hPR hQR hRQ hQP hL f g (by linarith) hgf hfg hQf hbg) id
  · have hbP : b = P := fin3_third Q R P hQR hPQ hPR b hbQ hbR
    subst hbP
    exact ⟨g, f, by linarith, hgf, hfg, hbg, hQf⟩

theorem config (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (hsum : ∑ i, S.v i = S.v P + S.v Q + S.v R) (T₀ : ℝ) (hT₀ : 0 ≤ T₀) :
    (∃ t₁ t₂, T₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₁ + 1 ∧ S.pos P t₁ = 0 ∧ S.pos Q t₂ = 0) ∨
    (∃ t₁ t₂, T₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₁ + 1 ∧ S.reflect.pos P t₁ = 0 ∧ S.reflect.pos Q t₂ = 0) := by
  have hL' : (∑ i, S.v i) / 2 < S.L := by rw [hsum]; exact hL
  by_cases hQ0 : ∀ t, ∃ s, t ≤ s ∧ S.pos Q s = 0
  · exact Or.inl (config_end0 S h hv P Q R hPQ hPR hQR hRQ hQP hL hsum T₀ hT₀ hQ0)
  · push Not at hQ0
    obtain ⟨t', ht'⟩ := hQ0
    right
    refine config_end0 S.reflect h.reflect hv P Q R hPQ hPR hQR hRQ hQP hL hsum T₀ hT₀ ?_
    intro t
    obtain ⟨s, hs, hsL⟩ := lemma6_end0 S h hv hL' (max (max t t') 0) (le_max_right _ _) Q
      (fun s hs => ht' s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs))
    refine ⟨s, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs, ?_⟩
    show S.L - S.pos Q s = 0
    rw [hsL, sub_self]

set_option maxHeartbeats 1000000 in
theorem caseI_through (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (hI : 2 * S.v Q + S.v R ≤ S.v P) (t₁ t₂ : ℝ) (ht₁ : 2 ≤ t₁)
    (h12 : t₁ ≤ t₂) (h21 : t₂ ≤ t₁ + 1) (hP : S.pos P t₁ = 0) (hQ : S.pos Q t₂ = 0)
    (hend : t₁ + S.L / S.v P ≤ H) : False := by
  have hvP := hv P
  have hvQ := hv Q
  have hvR := hv R
  set sv := S.v P + S.v Q + S.v R with hsv
  have hsv0 : 0 < sv := by positivity
  set ρ := S.L / sv with hρ
  have hρs : sv * ρ = S.L := by rw [hρ]; field_simp
  have hρ2 : 1 / 2 < ρ := by
    rw [hρ, lt_div_iff₀ hsv0]; linarith
  have hL0 : 0 ≤ S.L := S.L_nonneg P
  set D := (S.v P + S.v Q - S.v R) * ρ with hD
  have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
  have hLD : S.L - D = 2 * (S.v R * ρ) := by rw [hD, ← hρs, hsv]; ring
  have hDL : D ≤ S.L := by nlinarith
  set a := D / S.v P with ha
  have haP : S.v P * a = D := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := div_nonneg hD0 hvP.le
  set q := S.L / S.v P with hq
  have hqP : S.v P * q = S.L := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := div_nonneg hL0 hvP.le
  have hDP : S.v P / 2 < D := by
    have := mul_lt_mul_of_pos_left hρ2 (show (0 : ℝ) < S.v P + S.v Q - S.v R by linarith)
    rw [hD]; nlinarith
  have haq : a ≤ q := by
    apply le_of_mul_le_mul_left (a := S.v P) _ hvP
    rw [haP,hqP]; exact hDL
  change t₁+q ≤ H at hend
  obtain ⟨c, t₃, ht₃, hct₃⟩ := h D ⟨hD0, hDL⟩ (t₁ + a) ⟨by linarith, by linarith⟩
  have hcP : c ≠ P := by
    rintro rfl
    refine S.not_in_window c hvP (t₀ := t₁) (T := t₁ + a) (x := D) ?_ ?_ t₃ ht₃ hct₃
    · rw [hP, sub_zero, abs_of_nonneg hD0]; linarith
    · rw [hP, sub_zero, abs_of_nonneg hD0]; linarith
  have hcQ : c ≠ Q := by
    rintro rfl
    refine S.not_in_window c hvQ (t₀ := t₂) (T := t₁ + a) (x := D) ?_ ?_ t₃ ht₃ hct₃
    · rw [hQ, sub_zero, abs_of_nonneg hD0]
      have : S.v c * (t₁ + a - t₂) ≤ S.v c * a := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
      have : S.v c * a ≤ S.v P * a := mul_le_mul_of_nonneg_right hQP ha0
      linarith
    · rw [hQ, sub_zero, abs_of_nonneg hD0]
      have h1 : S.v c * (t₂ - (t₁ + a - 1)) ≤ S.v c * (2 - a) := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
      have hkey : 4 * S.v P * S.v c ≤ (S.v P + S.v c - S.v R) * (S.v P + S.v c) := by nlinarith
      have hρk := mul_lt_mul_of_pos_left hρ2
        (show (0 : ℝ) < (S.v P + S.v c - S.v R) * (S.v P + S.v c) from
          mul_pos (by linarith) (by linarith))
      have h2 : S.v P * (S.v c * (2 - a)) < S.v P * D := by
        have : S.v P * (S.v c * (2 - a)) = 2 * S.v P * S.v c - S.v c * (S.v P * a) := by ring
        rw [this, haP]
        have e : D * (S.v P + S.v c) = (S.v P + S.v c - S.v R) * (S.v P + S.v c) * ρ := by rw [hD]; ring
        nlinarith
      have h3 : S.v c * (2 - a) < D := lt_of_mul_lt_mul_left h2 hvP.le
      linarith
  have hcR : c = R := fin3_third P Q R hPQ (Ne.symm hPR) (Ne.symm hQR) c hcP hcQ
  subst hcR
  rcases le_total (t₃ + 2 * ρ) (t₁ + q) with hsub | hsub
  · obtain ⟨e, s, hs, hes⟩ := h S.L ⟨hL0, le_refl _⟩ (t₃ + 2 * ρ) ⟨by linarith [ht₃.1], by linarith⟩
    have heR : e ≠ c := by
      rintro rfl
      refine S.not_in_window e hvR (t₀ := t₃) (T := t₃ + 2 * ρ) (x := S.L) ?_ ?_ s hs hes
      · rw [hct₃, abs_of_nonneg (by linarith), hLD]; nlinarith
      · rw [hct₃, abs_of_nonneg (by linarith), hLD]; nlinarith
    have heP : e ≠ P := by
      rintro rfl
      refine S.not_in_window e hvP (t₀ := t₁) (T := t₃ + 2 * ρ) (x := S.L) ?_ ?_ s hs hes
      · rw [hP, sub_zero, abs_of_nonneg hL0]
        have : S.v e * (t₃ + 2 * ρ - t₁) ≤ S.v e * q := mul_le_mul_of_nonneg_left (by linarith) hvP.le
        linarith
      · rw [hP, sub_zero, abs_of_nonneg hL0]
        have : S.v e * (t₁ - (t₃ + 2 * ρ - 1)) ≤ S.v e * (2 - a - 2 * ρ) :=
          mul_le_mul_of_nonneg_left (by linarith [ht₃.1]) hvP.le
        have e1 : S.v e * (2 - a - 2 * ρ) = 2 * S.v e - D - 2 * S.v e * ρ := by
          rw [← haP]; ring
        have e2 : D + 2 * S.v e * ρ + S.L = (4 * S.v e + 2 * S.v Q) * ρ := by rw [hD, ← hρs, hsv]; ring
        have e3 := mul_lt_mul_of_pos_left hρ2 (show (0 : ℝ) < 4 * S.v e + 2 * S.v Q by positivity)
        linarith
    have heQ : e ≠ Q := by
      rintro rfl
      refine S.not_in_window e hvQ (t₀ := t₂) (T := t₃ + 2 * ρ) (x := S.L) ?_ ?_ s hs hes
      · rw [hQ, sub_zero, abs_of_nonneg hL0]
        have : S.v e * (t₃ + 2 * ρ - t₂) ≤ S.v e * q := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have : S.v e * q ≤ S.v P * q := mul_le_mul_of_nonneg_right hQP hq0
        linarith
      · rw [hQ, sub_zero, abs_of_nonneg hL0]
        have h1 : S.v e * (t₂ - (t₃ + 2 * ρ - 1)) ≤ S.v e * (3 - a - 2 * ρ) :=
          mul_le_mul_of_nonneg_left (by linarith [ht₃.1]) hvQ.le
        have h2 : S.v P * (S.v e * (3 - a - 2 * ρ)) < S.v P * S.L := by
          have : S.v P * (S.v e * (3 - a - 2 * ρ)) = 3 * S.v P * S.v e - S.v e * (S.v P * a) - 2 * S.v P * S.v e * ρ := by
            ring
          rw [this, haP, hD, ← hρs, hsv]
          nlinarith [mul_pos hvP hvQ, mul_pos hvQ hvR, mul_pos hvP hvR]
        have h3 : S.v e * (3 - a - 2 * ρ) < S.L := lt_of_mul_lt_mul_left h2 hvP.le
        linarith
    exact heQ (fin3_third c P Q (Ne.symm hPR) hQR (Ne.symm hPQ) e heR heP)
  · obtain ⟨e, s, hs, hes⟩ := h S.L ⟨hL0, le_refl _⟩ (t₁ + q) ⟨by linarith, hend⟩
    have heP : e ≠ P := by
      rintro rfl
      refine S.not_in_window e hvP (t₀ := t₁) (T := t₁ + q) (x := S.L) ?_ ?_ s hs hes
      · rw [hP, sub_zero, abs_of_nonneg hL0]; nlinarith
      · rw [hP, sub_zero, abs_of_nonneg hL0]; nlinarith
    have heQ : e ≠ Q := by
      rintro rfl
      refine S.not_in_window e hvQ (t₀ := t₂) (T := t₁ + q) (x := S.L) ?_ ?_ s hs hes
      · rw [hQ, sub_zero, abs_of_nonneg hL0]
        have : S.v e * (t₁ + q - t₂) ≤ S.v e * q := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have : S.v e * q ≤ S.v P * q := mul_le_mul_of_nonneg_right hQP hq0
        linarith
      · rw [hQ, sub_zero, abs_of_nonneg hL0]
        have h1 : S.v e * (t₂ - (t₁ + q - 1)) ≤ S.v e * (2 - q) := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have h2 : S.v P * (S.v e * (2 - q)) < S.v P * S.L := by
          have : S.v P * (S.v e * (2 - q)) = 2 * S.v P * S.v e - S.v e * (S.v P * q) := by ring
          rw [this, hqP]
          nlinarith [sq_nonneg (S.v P - S.v e)]
        have h3 : S.v e * (2 - q) < S.L := lt_of_mul_lt_mul_left h2 hvP.le
        linarith
    have heR : e ≠ c := by
      rintro rfl
      refine S.not_in_window e hvR (t₀ := t₃) (T := t₁ + q) (x := S.L) ?_ ?_ s hs hes
      · rw [hct₃, abs_of_nonneg (by linarith), hLD]
        have : S.v e * (t₁ + q - t₃) ≤ S.v e * (2 * ρ) := mul_le_mul_of_nonneg_left (by linarith) hvR.le
        linarith
      · rw [hct₃, abs_of_nonneg (by linarith), hLD]
        have : S.v e * (t₃ - (t₁ + q - 1)) ≤ S.v e * 1 := by
          apply mul_le_mul_of_nonneg_left _ hvR.le
          have : a ≤ q := by
            have : S.v P * a ≤ S.v P * q := by rw [haP, hqP]; exact hDL
            exact le_of_mul_le_mul_left this hvP
          linarith [ht₃.2]
        nlinarith
    exact heR (fin3_third P Q c hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ)

theorem caseI (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (hI : 2 * S.v Q + S.v R ≤ S.v P) (t₁ t₂ : ℝ) (ht₁ : 2 ≤ t₁)
    (h12 : t₁ ≤ t₂) (h21 : t₂ ≤ t₁ + 1) (hP : S.pos P t₁ = 0) (hQ : S.pos Q t₂ = 0) : False :=
  caseI_through S (h.through _) hv P Q R hPQ hPR hQR hRQ hQP hL hI t₁ t₂ ht₁ h12 h21 hP hQ le_rfl

theorem Schedule.not_at {k : ℕ} (S : Schedule k) (i : Fin k) {t₀ u x : ℝ}
    (hfar : S.v i * |u - t₀| < |x - S.pos i t₀|) : S.pos i u ≠ x := by
  intro hx
  have := S.speed i u t₀
  rw [hx] at this
  linarith

theorem Schedule.stays_above {k : ℕ} (S : Schedule k) (i : Fin k) {t₀ t₁ x : ℝ} (hy : x < S.pos i t₀)
    (hnot : ∀ u, t₀ ≤ u → u < t₁ → S.pos i u ≠ x) : ∀ u, t₀ ≤ u → u < t₁ → x < S.pos i u := by
  intro u hu0 hu1
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (S.pos i) (Set.Icc t₀ u) := (S.continuous_pos i).continuousOn
  have hmem : x ∈ Set.Icc (S.pos i u) (S.pos i t₀) := ⟨hle, hy.le⟩
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc' hu0 hcont hmem
  exact hnot w hw.1 (lt_of_le_of_lt hw.2 hu1) hwx

set_option maxHeartbeats 4000000 in
theorem caseII_through (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (hII : S.v P ≤ 2 * S.v Q + S.v R) (t₁ t₂ : ℝ)
    (ht₁ : 3 + S.L / S.v P ≤ t₁) (h12 : t₁ ≤ t₂) (h21 : t₂ ≤ t₁ + 1) (hP : S.pos P t₁ = 0)
    (hQ : S.pos Q t₂ = 0)
    (hend : t₁ + S.L / S.v P + 3*(S.L/(S.v P + S.v Q + S.v R)) ≤ H) : False := by
  have hvP := hv P
  have hvQ := hv Q
  have hvR := hv R
  set sv := S.v P + S.v Q + S.v R with hsv
  have hsv0 : 0 < sv := by positivity
  set ρ := S.L / sv with hρ
  have hρs : sv * ρ = S.L := by rw [hρ]; field_simp
  have hρ2 : 1 / 2 < ρ := by
    rw [hρ, lt_div_iff₀ hsv0]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hL0 : 0 ≤ S.L := S.L_nonneg P
  set A := S.L / S.v P with hA
  have hAP : S.v P * A = S.L := by rw [hA]; field_simp
  set B := (S.v Q + S.v R) * ρ / S.v P with hB
  have hBP : S.v P * B = (S.v Q + S.v R) * ρ := by rw [hB]; field_simp
  set C := (S.v P + S.v Q) * ρ / S.v P with hC
  have hCP : S.v P * C = (S.v P + S.v Q) * ρ := by rw [hC]; field_simp
  have hB0 : 0 ≤ B := div_nonneg (by positivity) hvP.le
  have hAB : A = ρ + B := by
    have : S.v P * A = S.v P * (ρ + B) := by rw [hAP, mul_add, hBP, ← hρs, hsv]; ring
    exact mul_left_cancel₀ hvP.ne' this
  have hC2 : 1 / 2 < C := by
    have : S.v P * (1 / 2) < S.v P * C := by
      rw [hCP]; nlinarith [mul_pos hvQ hρ0]
    exact lt_of_mul_lt_mul_left this hvP.le
  have hBC : 1 < B + C := by
    have : S.v P * (B + C) = (S.v P + 2 * S.v Q + S.v R) * ρ := by rw [mul_add, hBP, hCP]; ring
    have hk := mul_lt_mul_of_pos_left hρ2 (show (0 : ℝ) < S.v P + 2 * S.v Q + S.v R by positivity)
    have : S.v P * 1 < S.v P * (B + C) := by nlinarith
    exact lt_of_mul_lt_mul_left this hvP.le
  set x12 := (S.v P + S.v Q) * ρ with hx12
  set x1 := S.v P * ρ with hx1
  have hx12L : S.L - x12 = S.v R * ρ := by rw [hx12, ← hρs, hsv]; ring
  have hx12x1 : x12 - x1 = S.v Q * ρ := by rw [hx12, hx1]; ring
  have hx10 : 0 ≤ x1 := by positivity
  have hx12mem : x12 ∈ Set.Icc 0 S.L := ⟨by positivity, by nlinarith⟩
  have hx1mem : x1 ∈ Set.Icc 0 S.L := ⟨hx10, by nlinarith⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 S.L := ⟨le_refl _, hL0⟩
  have hLmem : S.L ∈ Set.Icc 0 S.L := ⟨hL0, le_refl _⟩
  change t₁ + A + 3*ρ ≤ H at hend
  have hCA : C ≤ A := by
    apply le_of_mul_le_mul_left (a := S.v P) _ hvP
    rw [hCP,hAP,← hρs,hsv]; nlinarith [mul_nonneg hvR.le hρ0.le]
  have hPnotL : ∀ u, |u - t₁| < A → S.pos P u ≠ S.L := by
    intro u hu
    refine S.not_at P (t₀ := t₁) ?_
    rw [hP, sub_zero, abs_of_nonneg hL0, ← hAP]
    exact mul_lt_mul_of_pos_left hu hvP
  have hL8 : ∀ t, t₁ - A ≤ t → t ≤ t₁ + A → S.pos Q t ≠ S.L := by
    intro t ht ht' hQtL
    obtain ⟨e, t₀, ht₀, het₀⟩ := h S.L hLmem (t₁ + A) ⟨by linarith, by linarith⟩
    have heP : e ≠ P := by
      rintro rfl
      exact hPnotL t₀ (by rw [abs_lt]; constructor <;> linarith [ht₀.1, ht₀.2]) het₀
    have heQ : e ≠ Q := by
      rintro rfl
      refine S.not_in_window e hvQ (t₀ := t₂) (T := t₁ + A) (x := S.L) ?_ ?_ t₀ ht₀ het₀
      · rw [hQ, sub_zero, abs_of_nonneg hL0]
        have : S.v e * (t₁ + A - t₂) ≤ S.v e * A := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have : S.v e * A ≤ S.v P * A := mul_le_mul_of_nonneg_right hQP (by linarith)
        linarith
      · rw [hQ, sub_zero, abs_of_nonneg hL0]
        have h1 : S.v e * (t₂ - (t₁ + A - 1)) ≤ S.v e * (2 - A) := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have h2 : S.v P * (S.v e * (2 - A)) < S.v P * S.L := by
          have : S.v P * (S.v e * (2 - A)) = 2 * S.v P * S.v e - S.v e * (S.v P * A) := by ring
          rw [this, hAP]; nlinarith [sq_nonneg (S.v P - S.v e)]
        have h3 : S.v e * (2 - A) < S.L := lt_of_mul_lt_mul_left h2 hvP.le
        linarith
    have heR : e = R := fin3_third P Q R hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ
    subst heR
    obtain ⟨u, hu1, hu2, hPu⟩ := lemma7_end_L_through S h hv P Q e hPQ hPR hQR hRQ hQP hL t t₀ (by linarith)
      (by linarith [ht₀.1]) hQtL het₀ (by change max t t₀ + 3*ρ ≤ H; rw [max_def]; split_ifs <;> linarith [ht₀.2])
    refine hPnotL u ?_ hPu
    rw [abs_lt]; constructor
    · have : t₁ - A ≤ min t t₀ := le_min ht (by linarith [ht₀.1])
      linarith
    · have : max t t₀ ≤ t₁ + A := max_le ht' (by linarith [ht₀.2])
      linarith
  have hL9 : ∀ t, t₁ - B ≤ t → t ≤ t₁ + B → S.pos R t ≠ x12 := by
    intro t ht ht' hR12
    obtain ⟨e, u, hu, heu⟩ := h S.L hLmem (t + 1 / 2) ⟨by linarith, by linarith⟩
    have heP : e ≠ P := by
      rintro rfl
      exact hPnotL u (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]) heu
    have heR : e ≠ R := by
      rintro rfl
      refine S.not_in_window e hvR (t₀ := t) (T := t + 1 / 2) (x := S.L) ?_ ?_ u hu heu
      · rw [hR12, abs_of_nonneg (by rw [hx12L]; positivity), hx12L, show t + 1 / 2 - t = (1 : ℝ) / 2 by ring]
        exact mul_le_mul_of_nonneg_left hρ2.le hvR.le
      · rw [hR12, abs_of_nonneg (by rw [hx12L]; positivity), hx12L,
          show t - (t + 1 / 2 - 1) = (1 : ℝ) / 2 by ring]
        exact mul_lt_mul_of_pos_left hρ2 hvR
    have heQ : e = Q := fin3_third P R Q hPR (Ne.symm hPQ) hQR e heP heR
    subst heQ
    exact hL8 u (by linarith [hu.1]) (by linarith [hu.2]) heu
  obtain ⟨t₀, ht₀B, ht₀C, hRt₀⟩ : ∃ t, t₁ + B < t ∧ t < t₁ + C ∧ S.pos R t = x12 := by
    obtain ⟨e, t, ht, het⟩ := h x12 hx12mem (t₁ + C) ⟨by nlinarith, by linarith⟩
    have heP : e ≠ P := by
      rintro rfl
      refine S.not_in_window e hvP (t₀ := t₁) (T := t₁ + C) (x := x12) ?_ ?_ t ht het
      · rw [hP, sub_zero, abs_of_nonneg hx12mem.1, ← hCP]; linarith
      · rw [hP, sub_zero, abs_of_nonneg hx12mem.1, ← hCP, show t₁ - (t₁ + C - 1) = 1 - C by ring]
        exact mul_lt_mul_of_pos_left (by linarith) hvP
    have heQ : e ≠ Q := by
      rintro rfl
      refine S.not_in_window e hvQ (t₀ := t₂) (T := t₁ + C) (x := x12) ?_ ?_ t ht het
      · rw [hQ, sub_zero, abs_of_nonneg hx12mem.1, ← hCP]
        have : S.v e * (t₁ + C - t₂) ≤ S.v e * C := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have : S.v e * C ≤ S.v P * C := mul_le_mul_of_nonneg_right hQP (by nlinarith)
        linarith
      · rw [hQ, sub_zero, abs_of_nonneg hx12mem.1]
        have h1 : S.v e * (t₂ - (t₁ + C - 1)) ≤ S.v e * (2 - C) := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have h2 : S.v P * (S.v e * (2 - C)) < S.v P * x12 := by
          have : S.v P * (S.v e * (2 - C)) = 2 * S.v P * S.v e - S.v e * (S.v P * C) := by ring
          rw [this, hCP, hx12]
          have hk := mul_lt_mul_of_pos_left hρ2 (show (0 : ℝ) < (S.v P + S.v e) ^ 2 by positivity)
          nlinarith [sq_nonneg (S.v P - S.v e)]
        have h3 : S.v e * (2 - C) < x12 := lt_of_mul_lt_mul_left h2 hvP.le
        linarith
    have heR : e = R := fin3_third P Q R hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ
    subst heR
    have htB : t₁ - B < t := by linarith [ht.1]
    have htB' : t₁ + B < t := by
      by_contra hle
      push Not at hle
      exact hL9 t htB.le hle het
    exact ⟨t, htB', ht.2, het⟩
  obtain ⟨t₃, ht₃, hRt₃, ht₃min⟩ := S.first_visit R x12 (t₁ + B) (t₁ + C)
    ⟨t₀, ⟨ht₀B.le, ht₀C.le⟩, hRt₀⟩
  have ht₃B : t₁ + B < t₃ := by
    rcases ht₃.1.lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd hRt₃ (hL9 t₃ (by linarith) (by linarith))
  have ht₃C : t₃ < t₁ + C := lt_of_le_of_lt (ht₃min t₀ ⟨ht₀B.le, ht₀C.le⟩ hRt₀) ht₀C
  have hnot12 : ∀ u, t₁ - B ≤ u → u < t₃ → S.pos R u ≠ x12 := by
    intro u hu hu3 hRu
    by_cases huB : u ≤ t₁ + B
    · exact hL9 u hu huB hRu
    · push Not at huB
      have := ht₃min u ⟨huB.le, by linarith⟩ hRu
      linarith
  have hx12lt : x12 < S.L := by have := mul_pos hvR hρ0; linarith
  have hx1lt : x1 < x12 := by have := mul_pos hvQ hρ0; linarith
  have hLx1 : S.L - x1 = (S.v Q + S.v R) * ρ := by rw [hx1, ← hρs, hsv]; ring
  have h2B : ρ ≤ 2 * B := by
    have : S.v P * ρ ≤ S.v P * (2 * B) := by
      rw [show S.v P * (2 * B) = 2 * (S.v P * B) by ring, hBP]
      nlinarith [mul_nonneg (sub_nonneg.2 hII) hρ0.le, mul_pos hvR hρ0]
    exact le_of_mul_le_mul_left this hvP
  obtain ⟨w, hw, hRw⟩ : ∃ w ∈ Set.Icc (t₁ + A - 1) (t₃ - ρ), S.pos R w = S.L := by
    obtain ⟨e, u, hu, heu⟩ := h S.L hLmem (t₁ + A) ⟨by linarith, by linarith⟩
    have heP : e ≠ P := by
      rintro rfl
      exact hPnotL u (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]) heu
    have heQ : e ≠ Q := by
      rintro rfl
      exact hL8 u (by linarith [hu.1]) (by linarith [hu.2]) heu
    have heR : e = R := fin3_third P Q R hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ
    rw [heR] at heu
    refine ⟨u, ⟨hu.1, ?_⟩, heu⟩
    by_contra hgt
    push Not at hgt
    refine S.not_at R (t₀ := t₃) (u := u) ?_ heu
    rw [hRt₃, abs_of_nonneg (show (0 : ℝ) ≤ S.L - x12 by rw [hx12L]; positivity), hx12L]
    refine mul_lt_mul_of_pos_left ?_ hvR
    rw [abs_lt]; constructor <;> linarith [hu.2]
  have hab : ∀ u, w ≤ u → u < t₃ → x12 < S.pos R u :=
    S.stays_above R (by rw [hRw]; exact hx12lt) (fun u hu hu3 => hnot12 u (by linarith [hw.1]) hu3)
  obtain ⟨t₂', ht₂', hQt₂'⟩ : ∃ t ∈ Set.Ico (t₃ - 1) t₃, S.pos Q t = x12 := by
    obtain ⟨e, u, hu, heu⟩ := h x12 hx12mem t₃ ⟨by linarith, by linarith⟩
    have heR : e ≠ R := by
      rintro rfl
      by_cases huw : w ≤ u
      · exact (hab u huw hu.2).ne' heu
      · push Not at huw
        refine S.not_at e (t₀ := w) (u := u) ?_ heu
        rw [hRw, abs_sub_comm x12 S.L, abs_of_nonneg (show (0 : ℝ) ≤ S.L - x12 by rw [hx12L]; positivity), hx12L]
        refine mul_lt_mul_of_pos_left ?_ hvR
        rw [abs_lt]; constructor <;> linarith [hu.1, hw.2]
    have heP : e ≠ P := by
      rintro rfl
      refine S.not_at e (t₀ := t₁) (u := u) ?_ heu
      rw [hP, sub_zero, abs_of_nonneg hx12mem.1, ← hCP]
      refine mul_lt_mul_of_pos_left ?_ hvP
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have heQ : e = Q := fin3_third P R Q hPR (Ne.symm hPQ) hQR e heP heR
    rw [heQ] at heu
    exact ⟨u, hu, heu⟩
  obtain ⟨t₁', ht₁', hPt₁'⟩ : ∃ t ∈ Set.Ico (t₂' + ρ - 1) (t₂' + ρ), S.pos P t = x1 := by
    obtain ⟨e, u, hu, heu⟩ := h x1 hx1mem (t₂' + ρ) ⟨by linarith [ht₂'.1], by linarith [ht₂'.2]⟩
    have heQ : e ≠ Q := by
      rintro rfl
      refine S.not_at e (t₀ := t₂') (u := u) ?_ heu
      rw [hQt₂', abs_sub_comm x1 x12, abs_of_nonneg (show (0 : ℝ) ≤ x12 - x1 by rw [hx12x1]; positivity), hx12x1]
      refine mul_lt_mul_of_pos_left ?_ hvQ
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have heR : e ≠ R := by
      rintro rfl
      rcases le_or_gt t₃ u with hu3 | hu3
      · refine S.not_at e (t₀ := t₃) (u := u) ?_ heu
        rw [hRt₃, abs_sub_comm x1 x12, abs_of_nonneg (show (0 : ℝ) ≤ x12 - x1 by rw [hx12x1]; positivity), hx12x1]
        calc S.v e * |u - t₃| < S.v e * ρ :=
              mul_lt_mul_of_pos_left (by rw [abs_lt]; constructor <;> linarith [hu.2, ht₂'.2]) hvR
          _ ≤ S.v Q * ρ := mul_le_mul_of_nonneg_right hRQ hρ0.le
      · by_cases huw : w ≤ u
        · exact (lt_trans hx1lt (hab u huw hu3)).ne' heu
        · push Not at huw
          refine S.not_at e (t₀ := w) (u := u) ?_ heu
          rw [hRw, abs_sub_comm x1 S.L, abs_of_nonneg (show (0 : ℝ) ≤ S.L - x1 by rw [hLx1]; positivity), hLx1]
          calc S.v e * |u - w| < S.v e * (2 * ρ) :=
                mul_lt_mul_of_pos_left
                  (by rw [abs_lt]; constructor <;> linarith [hu.1, ht₂'.1, hw.2]) hvR
            _ ≤ (S.v Q + S.v e) * ρ := by nlinarith [mul_nonneg (sub_nonneg.2 hRQ) hρ0.le]
    have heP : e = P := fin3_third Q R P hQR hPQ hPR e heQ heR
    rw [heP] at heu
    exact ⟨u, hu, heu⟩
  obtain ⟨e, u, hu, heu⟩ := h 0 h0mem (t₁' + ρ) ⟨by linarith [ht₁'.1, ht₂'.1], by linarith [ht₁'.2,ht₂'.2]⟩
  have heP : e ≠ P := by
    rintro rfl
    refine S.not_at e (t₀ := t₁') (u := u) ?_ heu
    rw [hPt₁', zero_sub, abs_neg, abs_of_nonneg hx10, hx1]
    refine mul_lt_mul_of_pos_left ?_ hvP
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have heQ : e ≠ Q := by
    rintro rfl
    refine S.not_at e (t₀ := t₂') (u := u) ?_ heu
    rw [hQt₂', zero_sub, abs_neg, abs_of_nonneg hx12mem.1]
    calc S.v e * |u - t₂'| < S.v e * (2 * ρ) :=
          mul_lt_mul_of_pos_left
            (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, ht₁'.1, ht₁'.2]) hvQ
      _ ≤ x12 := by rw [hx12]; nlinarith [mul_nonneg (sub_nonneg.2 hQP) hρ0.le]
  have heR : e ≠ R := by
    rintro rfl
    rcases le_or_gt t₃ u with hu3 | hu3
    · refine S.not_at e (t₀ := t₃) (u := u) ?_ heu
      rw [hRt₃, zero_sub, abs_neg, abs_of_nonneg hx12mem.1]
      calc S.v e * |u - t₃| < S.v e * (2 * ρ) :=
            mul_lt_mul_of_pos_left
              (by rw [abs_lt]; constructor <;> linarith [hu.2, ht₁'.2, ht₂'.2]) hvR
        _ ≤ x12 := by
          rw [hx12]
          nlinarith [mul_nonneg (sub_nonneg.2 hRQ) hρ0.le, mul_nonneg (sub_nonneg.2 hQP) hρ0.le]
    · by_cases huw : w ≤ u
      · exact (lt_of_le_of_lt hx12mem.1 (hab u huw hu3)).ne' heu
      · push Not at huw
        refine S.not_at e (t₀ := w) (u := u) ?_ heu
        rw [hRw, zero_sub, abs_neg, abs_of_nonneg hL0]
        calc S.v e * |u - w| < S.v e * (3 * ρ) :=
              mul_lt_mul_of_pos_left
                (by rw [abs_lt]; constructor <;> linarith [hu.1, ht₁'.1, ht₂'.1, hw.2]) hvR
          _ ≤ S.L := by
            rw [← hρs, hsv]
            nlinarith [mul_nonneg (sub_nonneg.2 hRQ) hρ0.le, mul_nonneg (sub_nonneg.2 hQP) hρ0.le]
  exact heR (fin3_third P Q R hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ)

theorem caseII (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (hII : S.v P ≤ 2 * S.v Q + S.v R) (t₁ t₂ : ℝ)
    (ht₁ : 3 + S.L / S.v P ≤ t₁) (h12 : t₁ ≤ t₂) (h21 : t₂ ≤ t₁ + 1) (hP : S.pos P t₁ = 0)
    (hQ : S.pos Q t₂ = 0) : False :=
  caseII_through S (h.through _) hv P Q R hPQ hPR hQR hRQ hQP hL hII t₁ t₂ ht₁ h12 h21 hP hQ le_rfl

theorem sort3 (f : Fin 3 → ℝ) :
    ∃ P Q R : Fin 3, P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ f R ≤ f Q ∧ f Q ≤ f P := by
  rcases le_total (f 0) (f 1) with h01 | h01 <;> rcases le_total (f 1) (f 2) with h12 | h12 <;>
    rcases le_total (f 0) (f 2) with h02 | h02 <;>
    first
    | exact ⟨0, 1, 2, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨0, 2, 1, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 0, 2, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨1, 2, 0, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨2, 0, 1, by decide, by decide, by decide, by linarith, by linarith⟩
    | exact ⟨2, 1, 0, by decide, by decide, by decide, by linarith, by linarith⟩

theorem sum3 (f : Fin 3 → ℝ) (P Q R : Fin 3) (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    ∑ i, f i = f P + f Q + f R := by
  rw [Fin.sum_univ_three]
  fin_cases P <;> fin_cases Q <;> fin_cases R <;> simp_all <;> ring

theorem three_agents (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) : S.L ≤ (∑ i, S.v i) / 2 := by
  by_contra hL
  push Not at hL
  obtain ⟨P, Q, R, hPQ, hPR, hQR, hRQ, hQP⟩ := sort3 S.v
  have hsum := sum3 S.v P Q R hPQ hPR hQR
  have hL3 : (S.v P + S.v Q + S.v R) / 2 < S.L := by rw [← hsum]; exact hL
  have hA0 : 0 ≤ S.L / S.v P := div_nonneg (S.L_nonneg P) (hv P).le
  rcases config S h hv P Q R hPQ hPR hQR hRQ hQP hL3 hsum (3 + S.L / S.v P) (by linarith) with
    ⟨t₁, t₂, ht₁, h12, h21, hP, hQ⟩ | ⟨t₁, t₂, ht₁, h12, h21, hP, hQ⟩
  · rcases le_or_gt (S.v P) (2 * S.v Q + S.v R) with hII | hI
    · exact caseII S h hv P Q R hPQ hPR hQR hRQ hQP hL3 hII t₁ t₂ ht₁ h12 h21 hP hQ
    · exact caseI S h hv P Q R hPQ hPR hQR hRQ hQP hL3 hI.le t₁ t₂ (by linarith) h12 h21 hP hQ
  · rcases le_or_gt (S.v P) (2 * S.v Q + S.v R) with hII | hI
    · exact caseII S.reflect h.reflect hv P Q R hPQ hPR hQR hRQ hQP hL3 hII t₁ t₂ ht₁ h12 h21 hP hQ
    · exact caseI S.reflect h.reflect hv P Q R hPQ hPR hQR hRQ hQP hL3 hI.le t₁ t₂ (by linarith) h12 h21 hP
        hQ

def Schedule.bump {k : ℕ} (S : Schedule k) (δ : ℝ) (hδ : 0 ≤ δ) : Schedule k where
  L := S.L
  v i := S.v i + δ
  pos := S.pos
  speed i s t := by
    have h1 := S.speed i s t
    have h2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ : S.v i ≤ S.v i + δ) (abs_nonneg (s - t))
    linarith
  inside := S.inside

theorem of_pos_speeds {k : ℕ}
    (hk : ∀ S : Schedule k, Patrols S → (∀ i, 0 < S.v i) → S.L ≤ (∑ i, S.v i) / 2)
    (S : Schedule k) (h : Patrols S) : S.L ≤ (∑ i, S.v i) / 2 := by
  by_contra hL
  push Not at hL
  set δ := (S.L - (∑ i, S.v i) / 2) / (k + 1) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have h' := hk (S.bump δ hδ0.le) h (fun i => by show 0 < S.v i + δ; linarith [S.v_nonneg i])
  have hsum : ∑ i, (S.bump δ hδ0.le).v i = ∑ i, S.v i + k * δ := by
    show ∑ i, (S.v i + δ) = _
    rw [Finset.sum_add_distrib]
    simp
  have hL' : (S.bump δ hδ0.le).L = S.L := rfl
  rw [hsum, hL'] at h'
  have hk1 : ((k : ℝ) + 1) * δ = S.L - (∑ i, S.v i) / 2 := by rw [hδ]; field_simp
  have hkδ : 0 ≤ (k : ℝ) * δ := by positivity
  linarith

theorem three_agents_all (S : Schedule 3) (h : Patrols S) : S.L ≤ (∑ i, S.v i) / 2 :=
  of_pos_speeds three_agents S h

end Patrolling
