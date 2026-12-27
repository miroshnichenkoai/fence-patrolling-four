import Bound.FourAgents
import Bound.FiniteClock

namespace Patrolling

noncomputable def Schedule.wmax {k : ℕ} (S : Schedule k) (i : Fin k) (t : ℝ) : ℝ :=
  sSup (S.pos i '' Set.Icc (t - 1) t)

theorem Schedule.wmax_spec {k : ℕ} (S : Schedule k) (i : Fin k) (t : ℝ) :
    (∃ s ∈ Set.Icc (t - 1) t, S.pos i s = S.wmax i t) ∧ ∀ s ∈ Set.Icc (t - 1) t, S.pos i s ≤ S.wmax i t := by
  have hne : (Set.Icc (t - 1) t).Nonempty := ⟨t, by constructor <;> linarith⟩
  have hc : IsCompact (S.pos i '' Set.Icc (t - 1) t) := isCompact_Icc.image (S.continuous_pos i)
  obtain ⟨s, hs, hsx⟩ := hc.sSup_mem (hne.image _)
  exact ⟨⟨s, hs, hsx⟩, fun u hu => le_csSup hc.bddAbove ⟨u, hu, rfl⟩⟩

theorem Schedule.wmax_le_of_visit {k : ℕ} (S : Schedule k) (i : Fin k) {s₀ x : ℝ} (hx : S.pos i s₀ = x) (t : ℝ) :
    S.wmax i t ≤ x + S.v i * (1 / 2 + |t - (s₀ + 1 / 2)|) := by
  obtain ⟨⟨s, hs, hsx⟩, -⟩ := S.wmax_spec i t
  rw [← hsx]
  have hsp := S.speed i s s₀
  rw [hx] at hsp
  have h1 : S.pos i s - x ≤ S.v i * |s - s₀| := le_trans (le_abs_self _) hsp
  have hv := S.v_nonneg i
  have h2 : |s - s₀| ≤ 1 / 2 + |t - (s₀ + 1 / 2)| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (t - (s₀ + 1 / 2))
      linarith [hs.1]
    · have := le_abs_self (t - (s₀ + 1 / 2))
      linarith [hs.2]
  have := mul_le_mul_of_nonneg_left h2 hv
  linarith

theorem Schedule.wmax_lipschitz {k : ℕ} (S : Schedule k) (i : Fin k) (t t' : ℝ) :
    S.wmax i t' ≤ S.wmax i t + S.v i * |t' - t| := by
  obtain ⟨⟨s, hs, hsx⟩, -⟩ := S.wmax_spec i t'
  obtain ⟨-, hle⟩ := S.wmax_spec i t
  have hmem : s - (t' - t) ∈ Set.Icc (t - 1) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 := hle _ hmem
  have hsp := S.speed i s (s - (t' - t))
  rw [show s - (s - (t' - t)) = t' - t by ring] at hsp
  have := le_trans (le_abs_self _) hsp
  linarith

theorem exists_time (W v t t' : ℝ) (hv : 0 ≤ v) (hvW : v ≤ W) (hd : |t' - t| ≤ 1 / 2) :
    ∃ u : ℝ, |u - t| ≤ 1 / 2 ∧ W * |u - t| ≤ v * W / (v + W) ∧ v * (1 / 2 + |u - t'|) ≤ v * W / (v + W) := by
  rcases hv.eq_or_lt with hv0 | hvpos
  · refine ⟨t, ?_, ?_, ?_⟩
    · rw [sub_self, abs_zero]; norm_num
    · rw [sub_self, abs_zero, ← hv0]; simp
    · rw [← hv0]; simp
  · have hWpos : 0 < W := lt_of_lt_of_le hvpos hvW
    have hsum : 0 < v + W := by linarith
    have hH : v / 2 ≤ v * W / (v + W) := by
      rw [le_div_iff₀ hsum]; nlinarith
    by_cases hcase : W * |t' - t| ≤ v / 2
    · refine ⟨t', hd, by linarith, ?_⟩
      rw [sub_self, abs_zero]; linarith
    · push Not at hcase
      set Δ := |t' - t| with hΔ
      set τ := v * (1 / 2 + Δ) / (v + W) with hτ
      have hτm : τ * (v + W) = v * (1 / 2 + Δ) := by rw [hτ]; field_simp
      have hΔ0 : 0 ≤ Δ := abs_nonneg _
      have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
      have hτΔ : τ ≤ Δ := by
        by_contra hgt
        push Not at hgt
        nlinarith
      have hτv : τ * (v + W) ≤ v := by
        rw [hτm]
        have : v * (1 / 2 + Δ) ≤ v * 1 := mul_le_mul_of_nonneg_left (by linarith) hv
        linarith
      have hWτ : W * τ ≤ v * W / (v + W) := by
        rw [le_div_iff₀ hsum]
        have := mul_le_mul_of_nonneg_left hτv hWpos.le
        nlinarith
      have hvτ : v * (1 / 2 + (Δ - τ)) = W * τ := by nlinarith
      rcases le_total t t' with htt | htt
      · have hΔe : Δ = t' - t := by rw [hΔ, abs_of_nonneg (by linarith)]
        refine ⟨t + τ, ?_, ?_, ?_⟩
        · rw [add_sub_cancel_left, abs_of_nonneg hτ0]; linarith
        · rw [add_sub_cancel_left, abs_of_nonneg hτ0]; exact hWτ
        · rw [abs_of_nonpos (by linarith), show -(t + τ - t') = Δ - τ by rw [hΔe]; ring, hvτ]; exact hWτ
      · have hΔe : Δ = t - t' := by rw [hΔ, abs_of_nonpos (by linarith)]; ring
        refine ⟨t - τ, ?_, ?_, ?_⟩
        · rw [show t - τ - t = -τ by ring, abs_neg, abs_of_nonneg hτ0]; linarith
        · rw [show t - τ - t = -τ by ring, abs_neg, abs_of_nonneg hτ0]; exact hWτ
        · rw [abs_of_nonneg (by linarith), show t - τ - t' = Δ - τ by rw [hΔe]; ring, hvτ]; exact hWτ

theorem border_chain {k : ℕ} (S : Schedule k) (h : Patrols S) (hL0 : 0 ≤ S.L) (W : ℝ) (hW : ∀ i, S.v i ≤ W)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ n : ℕ, ∀ (A : Finset (Fin k)) (t x : ℝ), Aᶜ.card = n → 0 ≤ x → (∀ i ∈ A, S.wmax i t ≤ x) →
      1 + (n : ℝ) / 2 ≤ t → S.L ≤ x + ∑ i ∈ Aᶜ, (S.v i * W / (S.v i + W) + ε) := by
  have hH0 : ∀ i, 0 ≤ S.v i * W / (S.v i + W) := by
    intro i
    have hv := S.v_nonneg i
    have hW0 : 0 ≤ W := le_trans hv (hW i)
    exact div_nonneg (mul_nonneg hv hW0) (by linarith)
  intro n
  induction n with
  | zero =>
    intro A t x hA hx0 hI ht
    have hAc : Aᶜ = ∅ := Finset.card_eq_zero.mp hA
    obtain ⟨i, s, hs, his⟩ := h S.L ⟨hL0, le_refl _⟩ t (by simpa using ht)
    have hiA : i ∈ A := by
      by_contra hni
      have hmem : i ∈ Aᶜ := Finset.mem_compl.mpr hni
      rw [hAc] at hmem
      exact absurd hmem (Finset.notMem_empty i)
    have h1 := (S.wmax_spec i t).2 s ⟨hs.1, hs.2.le⟩
    have h2 := hI i hiA
    rw [hAc, Finset.sum_empty]
    linarith
  | succ n ih =>
    intro A t x hA hx0 hI ht
    by_cases hxL : S.L ≤ x
    · have := Finset.sum_nonneg (fun i (_ : i ∈ Aᶜ) => add_nonneg (hH0 i) hε.le)
      linarith
    · push Not at hxL
      have ht' : 1 + (n : ℝ) / 2 + 1 / 2 ≤ t := by push_cast at ht; linarith
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
      set y := min (x + ε) S.L with hy
      have hxy : x < y := lt_min (by linarith) hxL
      have hyL : y ≤ S.L := min_le_right _ _
      have hyε : y ≤ x + ε := min_le_left _ _
      obtain ⟨i, s, hs, his⟩ := h y ⟨by linarith, hyL⟩ t (by linarith)
      have hiA : i ∉ A := by
        intro hi
        have h1 := (S.wmax_spec i t).2 s ⟨hs.1, hs.2.le⟩
        have h2 := hI i hi
        linarith
      have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
      have hd : |s + 1 / 2 - t| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      obtain ⟨u, hu, huW, hui⟩ := exists_time W (S.v i) t (s + 1 / 2) (S.v_nonneg i) (hW i) hd
      have hcard : (insert i A)ᶜ.card = n := by
        rw [Finset.compl_insert, Finset.card_erase_of_mem hic, hA]; rfl
      have hI' : ∀ j ∈ insert i A, S.wmax j u ≤ y + S.v i * W / (S.v i + W) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjA
        · rw [hji]
          have := S.wmax_le_of_visit i his u
          linarith
        · have h1 := S.wmax_lipschitz j t u
          have h2 := hI j hjA
          have h3 : S.v j * |u - t| ≤ W * |u - t| := mul_le_mul_of_nonneg_right (hW j) (abs_nonneg _)
          linarith
      have hut : 1 + (n : ℝ) / 2 ≤ u := by
        have := (abs_le.mp hu).1
        linarith
      have key := ih (insert i A) u (y + S.v i * W / (S.v i + W)) hcard (by linarith [hH0 i]) hI' hut
      rw [Finset.compl_insert] at key
      have hsplit := Finset.add_sum_erase Aᶜ (fun j => S.v j * W / (S.v j + W) + ε) hic
      linarith

theorem border_bound {k : ℕ} (S : Schedule k) (h : Patrols S) (W : ℝ) (hW : ∀ i, S.v i ≤ W) (f : Fin k) (s : ℝ)
    (hs : (k : ℝ) / 2 ≤ s) (hf : S.pos f s = 0) :
    S.L ≤ S.v f / 2 + ∑ i ∈ Finset.univ.erase f, S.v i * W / (S.v i + W) := by
  have hL0 := S.L_nonneg f
  have hvf := S.v_nonneg f
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact f.elim0)
  refine le_of_forall_pos_le_add (fun δ hδ => ?_)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set ε := δ / k with hεdef
  have hε : 0 < ε := div_pos hδ hkpos
  have hcompl : ({f} : Finset (Fin k))ᶜ = Finset.univ.erase f := Finset.compl_singleton f
  have hcard : ({f} : Finset (Fin k))ᶜ.card = k - 1 := by
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin]
  have hI : ∀ i ∈ ({f} : Finset (Fin k)), S.wmax i (s + 1 / 2) ≤ S.v f / 2 := by
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    have := S.wmax_le_of_visit f hf (s + 1 / 2)
    rw [sub_self, abs_zero] at this
    linarith
  have ht : 1 + ((k - 1 : ℕ) : ℝ) / 2 ≤ s + 1 / 2 := by
    rw [Nat.cast_sub hk]; push_cast; linarith
  have key := border_chain S h hL0 W hW ε hε (k - 1) {f} (s + 1 / 2) (S.v f / 2) hcard (by linarith) hI ht
  rw [hcompl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ f),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  have hle : ((k - 1 : ℕ) : ℝ) * ε ≤ δ := by
    rw [Nat.cast_sub hk, hεdef]; push_cast
    have hmul : (k : ℝ) * (δ / k) = δ := by field_simp
    nlinarith [hε]
  linarith

theorem border_bound_ends {k : ℕ} (S : Schedule k) (h : Patrols S) (W : ℝ) (hW : ∀ i, S.v i ≤ W) (f : Fin k)
    (s : ℝ) (hs : (k : ℝ) / 2 ≤ s) (hf : S.pos f s = 0 ∨ S.pos f s = S.L) :
    S.L ≤ S.v f / 2 + ∑ i ∈ Finset.univ.erase f, S.v i * W / (S.v i + W) := by
  rcases hf with h0 | hL
  · exact border_bound S h W hW f s hs h0
  · exact border_bound S.reflect h.reflect W hW f s hs (by show S.L - S.pos f s = 0; rw [hL, sub_self])

theorem ratio_le_tangent (u W p : ℝ) (hu : 0 ≤ u) (hW : 0 ≤ W) :
    u * W / (u + W) ≤ p ^ 2 * u + (1 - p) ^ 2 * W := by
  rcases (add_nonneg hu hW).eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hW0 : W = 0 := by linarith
    simp [hu0, hW0]
  · rw [div_le_iff₀ hpos]
    nlinarith only [sq_nonneg (p * u - (1 - p) * W)]

theorem ratio_self (W : ℝ) (hW : 0 ≤ W) : W * W / (W + W) ≤ W / 2 := by
  rcases hW.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · rw [div_le_iff₀ (by linarith)]; nlinarith

theorem fin4_three (F : Fin 4) : ∃ a b c : Fin 4, F ≠ a ∧ F ≠ b ∧ F ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ j : Fin 4, j = F ∨ j = a ∨ j = b ∨ j = c := by
  revert F
  decide

theorem four_agents_bound_of_tangents (S : Schedule 4) (h : Patrols S) (p q r : ℝ)
    (hp : p ^ 2 ≤ r) (hq : q ^ 2 ≤ 2 * r - 1 / 2)
    (hcost : 1 / 2 + (1 - p) ^ 2 + (1 - q) ^ 2 ≤ r) : S.L ≤ r * ∑ i, S.v i := by
  by_contra hcon
  push Not at hcon
  have hv := fun i => S.v_nonneg i
  have hsum0 : 0 ≤ ∑ i, S.v i := Finset.sum_nonneg (fun i _ => hv i)
  have hr : 1 / 2 ≤ r := by linarith [sq_nonneg (1 - p), sq_nonneg (1 - q)]
  have hL : (∑ i, S.v i) / 2 < S.L := by linarith [mul_le_mul_of_nonneg_right hr hsum0]
  obtain ⟨F, -, hFmax⟩ := Finset.exists_max_image Finset.univ S.v ⟨0, Finset.mem_univ _⟩
  have hF : ∀ i, S.v i ≤ S.v F := fun i => hFmax i (Finset.mem_univ i)
  have hW0 : 0 ≤ S.v F := hv F
  obtain ⟨a, b, c, hFa, hFb, hFc, hab, hac, hbc, hall⟩ := fin4_three F
  have huniv : (Finset.univ : Finset (Fin 4)) = {F, a, b, c} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall j
  have hsum4 : ∀ g : Fin 4 → ℝ, ∑ i, g i = g F + g a + g b + g c := by
    intro g
    rw [huniv, Finset.sum_insert (by simp [hFa, hFb, hFc]), Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    ring
  have hS := hsum4 S.v
  have hH := hsum4 (fun i => S.v i * S.v F / (S.v i + S.v F))
  have key : ∀ f : Fin 4, (∃ s, 2 ≤ s ∧ (S.pos f s = 0 ∨ S.pos f s = S.L)) →
      S.L ≤ S.v f / 2 + (∑ i, S.v i * S.v F / (S.v i + S.v F) - S.v f * S.v F / (S.v f + S.v F)) := by
    rintro f ⟨s, hs, hfs⟩
    have hb := border_bound_ends S h (S.v F) hF f s (by push_cast; linarith) hfs
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => S.v i * S.v F / (S.v i + S.v F)) (Finset.mem_univ f)
    linarith
  have hvis : ∀ c d : Fin 4, c ≠ d → (∃ s, 2 ≤ s ∧ (S.pos c s = 0 ∨ S.pos c s = S.L)) ∨
      (∃ s, 2 ≤ s ∧ (S.pos d s = 0 ∨ S.pos d s = S.L)) := by
    intro c d hcd
    by_contra hno
    push Not at hno
    exact two_off_ends_all S h hL c d hcd 2 (by norm_num) hno.1 hno.2
  have hFF := ratio_self (S.v F) hW0
  have tangent (i : Fin 4) (t m : ℝ) (ht : t ^ 2 ≤ m) :
      S.v i * S.v F / (S.v i + S.v F) ≤ m * S.v i + (1 - t) ^ 2 * S.v F :=
    (ratio_le_tangent _ _ t (hv i) hW0).trans (add_le_add_left (mul_le_mul_of_nonneg_right ht (hv i)) _)
  have haA := tangent a p r hp
  have hbA := tangent b p r hp
  have hcA := tangent c p r hp
  have haB := tangent a q (2 * r - 1 / 2) hq
  have hbB := tangent b q (2 * r - 1 / 2) hq
  have hcB := tangent c q (2 * r - 1 / 2) hq
  have hW := mul_le_mul_of_nonneg_right hcost hW0
  rw [hS] at hcon
  have two : ∀ f₁ f₂ : Fin 4, (∃ s, 2 ≤ s ∧ (S.pos f₁ s = 0 ∨ S.pos f₁ s = S.L)) →
      (∃ s, 2 ≤ s ∧ (S.pos f₂ s = 0 ∨ S.pos f₂ s = S.L)) →
      2 * S.L ≤ S.v f₁ / 2 + S.v f₂ / 2 + 2 * (∑ i, S.v i * S.v F / (S.v i + S.v F))
        - S.v f₁ * S.v F / (S.v f₁ + S.v F) - S.v f₂ * S.v F / (S.v f₂ + S.v F) := by
    intro f₁ f₂ h1 h2
    have k1 := key f₁ h1
    have k2 := key f₂ h2
    linarith
  rcases hvis a b hab with ha | hb
  · rcases hvis b c hbc with hb | hc
    · have := two a b ha hb
      rw [hH] at this
      linarith
    · have := two a c ha hc
      rw [hH] at this
      linarith
  · rcases hvis a c hac with ha | hc
    · have := two a b ha hb
      rw [hH] at this
      linarith
    · have := two b c hb hc
      rw [hH] at this
      linarith

theorem four_agents_bound_27_46 (S : Schedule 4) (h : Patrols S) : S.L ≤ 27 / 46 * ∑ i, S.v i :=
  four_agents_bound_of_tangents S h (36 / 47) (55 / 67) (27 / 46) (by norm_num) (by norm_num) (by norm_num)

theorem four_agents_bound (S : Schedule 4) (h : Patrols S) : S.L ≤ 59 / 100 * ∑ i, S.v i :=
  (four_agents_bound_27_46 S h).trans (mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun i _ => S.v_nonneg i))

def PatrolsClosed {k : ℕ} (S : Schedule k) : Prop :=
  ∀ x ∈ Set.Icc 0 S.L, ∀ t : ℝ, 1 ≤ t → ∃ i, ∃ u ∈ Set.Icc (t - 1) t, S.pos i u = x

theorem patrols_shift_of_closed {k : ℕ} (S : Schedule k) (h : PatrolsClosed S) {δ : ℝ} (hδ : 0 < δ) :
    Patrols (S.shift δ) := by
  intro x hx T hT
  exact (PatrolsThroughClosed.shift_strict (H := T+δ) (S := S)
    (fun p hp u hu => h p hp u hu.1) hδ) x hx T ⟨hT,by linarith⟩

end Patrolling
