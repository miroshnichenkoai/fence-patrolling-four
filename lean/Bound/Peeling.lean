import Bound.ThreeAgents

namespace Patrolling

theorem pair_core {k : ℕ} (S : Schedule k) (h : Patrols S) (X Y : Fin k) (hvX : 0 < S.v X) (hvY : 0 < S.v Y)
    (hYX : S.v Y ≤ S.v X) (hL2 : (S.v X + S.v Y) / 2 < S.L) (ta tb : ℝ) (hta : 1 ≤ ta) (hab : ta ≤ tb)
    (hba : tb ≤ ta + 1) (hXa : S.pos X ta = 0) (hYb : S.pos Y tb = 0) :
    ∃ c u, c ≠ X ∧ c ≠ Y ∧ ta + S.L / S.v X - 1 ≤ u ∧ S.pos c u = S.L := by
  have hL0 : 0 ≤ S.L := S.L_nonneg X
  set q := S.L / S.v X with hq
  have hqX : S.v X * q = S.L := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := div_nonneg hL0 hvX.le
  obtain ⟨c, u, hu, hcu⟩ := h S.L ⟨hL0, le_refl _⟩ (ta + q) (by linarith)
  have hcX : c ≠ X := by
    rintro rfl
    refine S.not_in_window c hvX (t₀ := ta) (T := ta + q) (x := S.L) ?_ ?_ u hu hcu
    · rw [hXa, sub_zero, abs_of_nonneg hL0]; nlinarith
    · rw [hXa, sub_zero, abs_of_nonneg hL0]; nlinarith
  have hcY : c ≠ Y := by
    rintro rfl
    refine S.not_in_window c hvY (t₀ := tb) (T := ta + q) (x := S.L) ?_ ?_ u hu hcu
    · rw [hYb, sub_zero, abs_of_nonneg hL0]
      have h1 : S.v c * (ta + q - tb) ≤ S.v c * q := mul_le_mul_of_nonneg_left (by linarith) hvY.le
      have h2 : S.v c * q ≤ S.v X * q := mul_le_mul_of_nonneg_right hYX hq0
      linarith
    · rw [hYb, sub_zero, abs_of_nonneg hL0]
      have h1 : S.v c * (tb - (ta + q - 1)) ≤ S.v c * (2 - q) := mul_le_mul_of_nonneg_left (by linarith) hvY.le
      have h2 : 2 * S.v X * S.v c < S.L * (S.v X + S.v c) := by nlinarith [sq_nonneg (S.v X - S.v c)]
      have h3 : S.v X * (S.v c * (2 - q)) < S.v X * S.L := by
        have : S.v X * (S.v c * (2 - q)) = 2 * S.v X * S.v c - S.v c * (S.v X * q) := by ring
        rw [this, hqX]; nlinarith
      have h4 : S.v c * (2 - q) < S.L := lt_of_mul_lt_mul_left h3 hvX.le
      linarith
  exact ⟨c, u, hcX, hcY, by linarith [hu.1], hcu⟩

theorem pair_at_end0 {k : ℕ} (S : Schedule k) (h : Patrols S) (X Y : Fin k) (hXY : X ≠ Y)
    (hvX : 0 < S.v X) (hvY : 0 < S.v Y) (hYX : S.v Y ≤ S.v X) (hL2 : (S.v X + S.v Y) / 2 < S.L) (t₀ : ℝ)
    (ht₀ : 0 ≤ t₀) (honly : ∀ j s, t₀ ≤ s → S.pos j s = 0 → j = X ∨ j = Y)
    (hXl : ∀ t, ∃ s, t ≤ s ∧ S.pos X s = 0) (hYl : ∀ t, ∃ s, t ≤ s ∧ S.pos Y s = 0) :
    ∃ j s, j ≠ X ∧ j ≠ Y ∧ t₀ ≤ s ∧ S.pos j s = S.L := by
  have hL0 : 0 ≤ S.L := S.L_nonneg X
  obtain ⟨tX, htX, hXtX⟩ := hXl (t₀ + 1)
  obtain ⟨sY, hsY, hYsY⟩ := hYl tX
  obtain ⟨ta, tb, b, hbX, hta, hab, hba, hXa, hbb, -⟩ :=
    consecutive S h 0 ⟨le_refl _, hL0⟩ X tX (by linarith) hXtX ⟨Y, hXY.symm, sY, hsY, hYsY⟩
  have hbY : b = Y := by
    rcases honly b tb (by linarith) hbb with hb | hb
    · exact absurd hb hbX
    · exact hb
  rw [hbY] at hbb
  obtain ⟨c, u, hcX, hcY, hu, hcu⟩ := pair_core S h X Y hvX hvY hYX hL2 ta tb (by linarith) hab hba hXa hbb
  have hq0 : 0 ≤ S.L / S.v X := div_nonneg hL0 hvX.le
  exact ⟨c, u, hcX, hcY, by linarith, hcu⟩

def RootAt {k : ℕ} (S : Schedule k) (a b : Fin k) (N : ℝ) : Prop :=
  a ≠ b ∧ ∃ ta tb : ℝ, N ≤ ta ∧ ta ≤ tb ∧ tb ≤ ta + 1 ∧ S.pos a ta = 0 ∧ S.pos b tb = 0 ∧
    ∀ c u, ta < u → u < tb → S.pos c u ≠ 0

def NoRoot {k : ℕ} (S : Schedule k) (a b : Fin k) : Prop := ∃ N : ℝ, ¬ RootAt S a b N

def OffEnd0 {k : ℕ} (S : Schedule k) (a : Fin k) : Prop := ∃ N : ℝ, ∀ s, N ≤ s → S.pos a s ≠ 0

def TwoAtEnd0 {k : ℕ} (S : Schedule k) : Prop := ∀ t₀ : ℝ, ∀ i : Fin k, ∃ j s, t₀ ≤ s ∧ S.pos j s = 0 ∧ j ≠ i

theorem RootAt.mono {k : ℕ} {S : Schedule k} {a b : Fin k} {N N' : ℝ} (hN : N ≤ N') (h : RootAt S a b N') :
    RootAt S a b N := by
  obtain ⟨hne, ta, tb, h1, h2⟩ := h
  exact ⟨hne, ta, tb, le_trans hN h1, h2⟩

theorem uniform_threshold {k : ℕ} (P : Fin k → ℝ → Prop) (hex : ∀ j, ∃ N, P j N)
    (hmono : ∀ j N N', N ≤ N' → P j N → P j N') : ∃ M : ℝ, 1 ≤ M ∧ ∀ j, P j M := by
  choose N hN using hex
  refine ⟨1 + ∑ j, |N j|, ?_, fun j => hmono j (N j) _ ?_ (hN j)⟩
  · have : 0 ≤ ∑ j, |N j| := Finset.sum_nonneg (fun i _ => abs_nonneg (N i))
    linarith
  · have h1 : |N j| ≤ ∑ i, |N i| := Finset.single_le_sum (fun i _ => abs_nonneg (N i)) (Finset.mem_univ j)
    have h2 := le_abs_self (N j)
    linarith

theorem off_end0_of_out {k : ℕ} (S : Schedule k) (h : Patrols S) (hA : TwoAtEnd0 S) (a : Fin k)
    (E : Fin k → Prop) (hE : ∀ e, E e → OffEnd0 S e) (hno : ∀ b, b ≠ a → ¬ E b → NoRoot S a b) :
    OffEnd0 S a := by
  classical
  obtain ⟨M, hM1, hM⟩ := uniform_threshold
    (fun j N => (E j → ∀ s, N ≤ s → S.pos j s ≠ 0) ∧ (j ≠ a → ¬ E j → ¬ RootAt S a j N))
    (by
      intro j
      by_cases hj : E j
      · obtain ⟨N, hN⟩ := hE j hj
        exact ⟨N, fun _ => hN, fun _ hnj => absurd hj hnj⟩
      · by_cases hja : j = a
        · exact ⟨0, fun hj' => absurd hj' hj, fun hne _ => absurd hja hne⟩
        · obtain ⟨N, hN⟩ := hno j hja hj
          exact ⟨N, fun hj' => absurd hj' hj, fun _ _ => hN⟩)
    (by
      intro j N N' hNN' hP
      exact ⟨fun hj s hs => hP.1 hj s (le_trans hNN' hs), fun hja hj hr => hP.2 hja hj (hr.mono hNN')⟩)
  refine ⟨M, fun s hs has => ?_⟩
  obtain ⟨j, s', hs', hjs', hja⟩ := hA s a
  obtain ⟨ta, tb, b, hba, hta, hab, hba1, hata, hbtb, hnone⟩ :=
    consecutive S h 0 ⟨le_refl _, S.L_nonneg a⟩ a s (by linarith) has ⟨j, hja, s', hs', hjs'⟩
  have hbE : ¬ E b := fun hb => (hM b).1 hb tb (by linarith) hbtb
  exact (hM b).2 hba hbE ⟨hba.symm, ta, tb, by linarith, hab, hba1, hata, hbtb, hnone⟩

theorem off_end0_of_in {k : ℕ} (S : Schedule k) (h : Patrols S) (hA : TwoAtEnd0 S) (a : Fin k)
    (E : Fin k → Prop) (hE : ∀ e, E e → OffEnd0 S e) (hno : ∀ b, b ≠ a → ¬ E b → NoRoot S b a) :
    OffEnd0 S a := by
  classical
  obtain ⟨M, hM1, hM⟩ := uniform_threshold
    (fun j N => (E j → ∀ s, N ≤ s → S.pos j s ≠ 0) ∧ (j ≠ a → ¬ E j → ¬ RootAt S j a N))
    (by
      intro j
      by_cases hj : E j
      · obtain ⟨N, hN⟩ := hE j hj
        exact ⟨N, fun _ => hN, fun _ hnj => absurd hj hnj⟩
      · by_cases hja : j = a
        · exact ⟨0, fun hj' => absurd hj' hj, fun hne _ => absurd hja hne⟩
        · obtain ⟨N, hN⟩ := hno j hja hj
          exact ⟨N, fun hj' => absurd hj' hj, fun _ _ => hN⟩)
    (by
      intro j N N' hNN' hP
      exact ⟨fun hj s hs => hP.1 hj s (le_trans hNN' hs), fun hja hj hr => hP.2 hja hj (hr.mono hNN')⟩)

  obtain ⟨j, s₀, hs₀, hjs₀, hja⟩ := hA M a
  refine ⟨s₀, fun t ht hat => ?_⟩
  obtain ⟨g, f, b, hba, hg, hgf, hft, hfg, hbg, haf, hnone⟩ :=
    arrival S h 0 ⟨le_refl _, S.L_nonneg a⟩ a s₀ t (by linarith) ht hat ⟨j, hja, hjs₀⟩
  have hbE : ¬ E b := fun hb => (hM b).1 hb g (by linarith) hbg
  exact (hM b).2 hba hbE ⟨hba, g, f, by linarith, hgf, hfg, hbg, haf, hnone⟩

def OffEnds {k : ℕ} (S : Schedule k) (a : Fin k) : Prop := OffEnd0 S a ∧ OffEnd0 S.reflect a

end Patrolling
