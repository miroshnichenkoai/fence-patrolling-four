import Bound.FourAgents

namespace Patrolling

theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem Schedule.tr1 {k : ℕ} (S : Schedule k) {i : Fin k} {s t x y v : ℝ} (hv : S.v i = v) (hs : S.pos i s = x)
    (ht : S.pos i t = y) (hst : s ≤ t) : x - y ≤ v * (t - s) := by
  have h := S.speed i s t
  rw [hs, ht, hv, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  exact (abs_le.mp h).2

theorem Schedule.tr2 {k : ℕ} (S : Schedule k) {i : Fin k} {s t x y v : ℝ} (hv : S.v i = v) (hs : S.pos i s = x)
    (ht : S.pos i t = y) (hst : s ≤ t) : y - x ≤ v * (t - s) := by
  have h := S.speed i s t
  rw [hs, ht, hv, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  linarith [(abs_le.mp h).1]

theorem quiet_side {k : ℕ} (S : Schedule k) {a : Fin k} {t0 t1 t : ℝ}
    (hq : ∀ c u, t0 < u → u < t1 → S.pos c u ≠ 0) (hp : S.pos a t = 0) : t ≤ t0 ∨ t1 ≤ t := by
  by_contra hcon
  push Not at hcon
  exact hq a t hcon.1 hcon.2 hp

def Schedule.shorten {k : ℕ} (S : Schedule k) (L' : ℝ) (h0 : 0 ≤ L') : Schedule k where
  L := L'
  v := S.v
  pos i t := min (S.pos i t) L'
  speed i s t := by
    have h1 := S.speed i s t
    have h2 := abs_min_sub_min_le_max (S.pos i s) L' (S.pos i t) L'
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h2
    exact le_trans h2 h1
  inside i t := ⟨le_min (S.inside i t).1 h0, min_le_right _ _⟩

theorem Patrols.shorten {k : ℕ} {S : Schedule k} (h : Patrols S) {L' : ℝ} (h0 : 0 ≤ L') (hL : L' ≤ S.L) :
    Patrols (S.shorten L' h0) := by
  intro x hx T hT
  have hx2 : x ≤ L' := hx.2
  obtain ⟨i, t, ht, hp⟩ := h x ⟨hx.1, le_trans hx2 hL⟩ T hT
  refine ⟨i, t, ht, ?_⟩
  show min (S.pos i t) L' = x
  rw [hp]
  exact min_eq_left hx2

theorem OffEnds.reflect {k : ℕ} {S : Schedule k} {a : Fin k} (h : OffEnds S a) : OffEnds S.reflect a := by
  obtain ⟨⟨N1, h1⟩, ⟨N2, h2⟩⟩ := h
  refine ⟨⟨N2, h2⟩, ⟨N1, fun s hs heq => h1 s hs ?_⟩⟩
  have h3 : S.L - (S.L - S.pos a s) = 0 := heq
  linarith

theorem OffEnds.bounds {k : ℕ} {S : Schedule k} {a : Fin k} (h : OffEnds S a) :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ s, N ≤ s → S.pos a s ≠ 0) ∧ (∀ s, N ≤ s → S.pos a s ≠ S.L) := by
  obtain ⟨⟨N1, h1⟩, ⟨N2, h2⟩⟩ := h
  refine ⟨max (max N1 N2) 0, le_max_right _ _, fun s hs => h1 s ?_, fun s hs heq => h2 s ?_ ?_⟩
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  · show S.L - S.pos a s = 0
    rw [heq, sub_self]

def Schedule.scale {k : ℕ} (S : Schedule k) (c : ℝ) (hc : 0 ≤ c) : Schedule k where
  L := c * S.L
  v i := c * S.v i
  pos i t := c * S.pos i t
  speed i s t := by
    have h1 := S.speed i s t
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc
  inside i t := ⟨mul_nonneg hc (S.inside i t).1, mul_le_mul_of_nonneg_left (S.inside i t).2 hc⟩

theorem PatrolsThrough.scale {k : ℕ} {S : Schedule k} {H : ℝ} (h : PatrolsThrough S H) {c : ℝ} (hc : 0 < c) :
    PatrolsThrough (S.scale c hc.le) H := by
  intro x hx T hT
  have hx1 : 0 ≤ x := hx.1
  have hx2 : x ≤ c * S.L := hx.2
  have hmem : x / c ∈ Set.Icc 0 S.L := ⟨div_nonneg hx1 hc.le, by rw [div_le_iff₀ hc]; linarith⟩
  obtain ⟨i, t, ht, hp⟩ := h (x / c) hmem T hT
  refine ⟨i, t, ht, ?_⟩
  show c * S.pos i t = x
  rw [hp]
  field_simp

theorem Patrols.scale {k : ℕ} {S : Schedule k} (h : Patrols S) {c : ℝ} (hc : 0 < c) :
    Patrols (S.scale c hc.le) := by
  intro x hx T hT
  exact ((h.through T).scale hc) x hx T ⟨hT,le_rfl⟩

end Patrolling
