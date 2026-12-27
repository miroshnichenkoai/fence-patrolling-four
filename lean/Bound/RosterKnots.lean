import Bound.RosterGame
import Bound.CenteredKnapsack

namespace Patrolling

open Set

theorem exists_survives_within_of_knots_through {k N n : ℕ} (w : Fin k → ℕ) (g : ℕ → ℝ) (S : Schedule k)
    (h : PatrolsThrough S n) (hg : StrictMono g) (h0 : g 0=0) (hL : g N/2<S.L) (hN : 0<N) (hw : ∀ i, 0<w i)
    (hgap : ∀ i j, j+w i≤N → S.v i ≤ g (j+w i)-g j) (cap : CenteredBox k)
    (shape : ∀ i, (cap i).1 ≤ 1 ∧ 2*N-1 ≤ (cap i).2)
    (left : ∀ i t, t∈Icc 0 (n : ℝ) → S.pos i t=0 → (cap i).1=0)
    (right : ∀ i t, t∈Icc 0 (n : ℝ) → S.pos i t=S.L → 2*N≤(cap i).2) :
    ∃ s : CenteredState k N, cap.contains s ∧ CenteredSurvivesWithin N w cap n s := by
  obtain ⟨st,at0,atN,visit⟩ := centered_knot_trace_through w g S h hg h0 hL hN hw hgap
  have keep (z : ℝ) (hz : z∈Icc 0 (n : ℝ)) : cap.contains (st z) := by
    intro i
    obtain ⟨lo,hi⟩ := shape i
    have bound := (st z i).isLt
    constructor
    · by_cases eq : (st z i).val=0
      · rw [left i z hz (at0 i z eq)]; exact Nat.zero_le _
      · omega
    · by_cases eq : (st z i).val=2*N
      · rw [eq]; exact right i z hz (atN i z eq)
      · omega
  have every (m : ℕ) : ∀ z : ℝ, (m : ℝ)/2 ≤ z → z ≤ (n : ℝ)-(m : ℝ)/2 → CenteredSurvivesWithin N w cap m (st z) := by
    induction m with
    | zero => intro z hl hu; exact keep z ⟨by simpa using hl,by simpa using hu⟩
    | succ m ih =>
      intro z hl hu; push_cast at hl hu
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      refine ⟨keep z ⟨by linarith,by linarith⟩,?_⟩
      intro p
      obtain ⟨u,dt,step,hit⟩ := visit z ⟨by linarith,by linarith⟩ p
      exact ⟨st u,step,hit,ih u (by linarith [(abs_le.mp dt).2]) (by linarith [(abs_le.mp dt).1])⟩
  refine ⟨st ((n : ℝ)/2), keep _ ⟨by positivity,by linarith [Nat.cast_nonneg (α := ℝ) n]⟩,
    every n _ le_rfl (by linarith)⟩

theorem exists_survives_within_of_knots {k N : ℕ} (w : Fin k → ℕ) (g : ℕ → ℝ) (S : Schedule k)
    (h : Patrols S) (hg : StrictMono g) (h0 : g 0=0) (hL : g N/2<S.L) (hN : 0<N) (hw : ∀ i, 0<w i)
    (hgap : ∀ i j, j+w i≤N → S.v i ≤ g (j+w i)-g j) (cap : CenteredBox k)
    (shape : ∀ i, (cap i).1 ≤ 1 ∧ 2*N-1 ≤ (cap i).2) (T : ℝ) (hT : 0 ≤ T)
    (left : ∀ i t, T≤t → S.pos i t=0 → (cap i).1=0) (right : ∀ i t, T≤t → S.pos i t=S.L → 2*N≤(cap i).2)
    (n : ℕ) : ∃ s : CenteredState k N, cap.contains s ∧ CenteredSurvivesWithin N w cap n s := by
  apply exists_survives_within_of_knots_through w g (S.shift T) ((h.shift hT).through n) hg h0 hL hN hw hgap cap shape
  · intro i t ht; exact left i (t+T) (by linarith [ht.1])
  · intro i t ht; exact right i (t+T) (by linarith [ht.1])

theorem centered_bound_of_packings_within {k N d : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0<w i) (hN : 0<N)
    (cap : CenteredBox k) (shape : ∀ i, (cap i).1 ≤ 1 ∧ 2*N-1 ≤ (cap i).2)
    (dead : ∀ s : CenteredState k N, cap.contains s → ¬ CenteredSurvivesWithin N w cap d s)
    (S : Schedule k) (h : Patrols S) (T : ℝ) (hT : 0≤T)
    (left : ∀ i t, T≤t → S.pos i t=0 → (cap i).1=0) (right : ∀ i t, T≤t → S.pos i t=S.L → 2*N≤(cap i).2)
    (B : ℝ) (pack : ∀ c : Fin k → ℕ, (∑ i, c i*w i) ≤ N → (∑ i, (c i : ℝ)*S.v i) ≤ 2*B) : S.L ≤ B := by
  by_contra! hbad
  obtain ⟨g,hg,h0,hspan,hgap⟩ := exists_knots_of_packings w hw hN S.v S.v_nonneg S.L B hbad pack
  obtain ⟨s,hs,hwin⟩ := exists_survives_within_of_knots w g S h hg h0 hspan hN hw hgap cap shape T hT left right d
  exact dead s hs hwin

end Patrolling
