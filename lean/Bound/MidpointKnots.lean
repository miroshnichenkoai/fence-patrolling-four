import Bound.MidpointGame
import Bound.CenteredKnots

namespace Patrolling

open Set

theorem midpoint_survives_centered_block {k N n : ℕ} (st : ℝ → CenteredState k N)
    (w half : Fin k → ℕ) (cap : CenteredBox k) (keep : ∀ t, 0 ≤ t → cap.contains (st t))
    (visit : ∀ t ∈ Icc (1/2:ℝ) ((n:ℝ)-1/2), ∀ p : Fin (N+1),
      ∃ u : ℝ, |t-u| ≤ 1/2 ∧ ∃ i : Fin k, (st u i).val=2*p.val)
    (wf : ∀ s t : ℝ, |s-t| ≤ 1/2 → CenteredStep w (st s) (st t))
    (wh : ∀ s t : ℝ, |s-t| ≤ 1/4 → CenteredStep half (st s) (st t)) :
    MidSurvives N w half cap n (st ((n:ℝ)/2)) := by
  have every (r : ℕ) : ∀ z : ℝ, (r:ℝ)/2 ≤ z → z ≤ (n:ℝ)-(r:ℝ)/2 → MidSurvives N w half cap r (st z) := by
    induction r with
    | zero =>
      intro z lo _
      apply keep; simpa using lo
    | succ r ih =>
      intro z lo hi
      push_cast at lo hi
      have nr : (0:ℝ) ≤ r := Nat.cast_nonneg _
      refine ⟨keep z (by linarith),fun p => ?_⟩
      obtain ⟨u,near,i,hit⟩ := visit z ⟨by linarith,by linarith⟩ p
      let m := (z+u)/2
      obtain ⟨h1,h2⟩ := abs_le.mp near
      exact ⟨st u,st m,wf _ _ near,wh _ _ (abs_le.mpr ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩),
        wh _ _ (abs_le.mpr ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩),⟨i,hit⟩,
        ih u (by linarith) (by linarith),ih m (by dsimp [m]; linarith) (by dsimp [m]; linarith)⟩
  exact every n ((n:ℝ)/2) le_rfl (by linarith)

theorem midpoint_knot_bound {k N n : ℕ} (w v : Fin k → ℕ) (hw : ∀ i, 0<w i)
    (hv : ∀ i, 0<v i) (hN : 0<N) (g : ℕ → ℝ) (hg : StrictMono g) (zero : g 0=0)
    (cap : CenteredBox k) (shape : ∀ i, (cap i).1 ≤ 1 ∧ 2*N-1 ≤ (cap i).2)
    (dead : ∀ s : CenteredState k N, ¬ MidSurvives N w v cap n s)
    (S : Schedule k) (h : Patrols S) (T : ℝ) (hT : 0 ≤ T)
    (left : ∀ i t, T ≤ t → S.pos i t=0 → (cap i).1=0)
    (right : ∀ i t, T ≤ t → S.pos i t=S.L → 2*N≤(cap i).2)
    (full : ∀ i j, j+w i≤N → S.v i ≤ g (j+w i)-g j)
    (half : ∀ i j, j+v i≤N → S.v i/2 ≤ g (j+v i)-g j) : S.L ≤ g N/2 := by
  by_contra! beyond
  let A := S.shift T
  have ha := (h.shift hT).through (n:ℝ)
  obtain ⟨st,at0,atN,visit,move⟩ := centered_knot_motion g A ha hg zero beyond hN
  have keep (z : ℝ) (hz : 0 ≤ z) : cap.contains (st z) := by
    intro i
    obtain ⟨lo,hi⟩ := shape i
    have top := (st z i).isLt
    constructor
    · by_cases eq : (st z i).val=0
      · rw [left i (z+T) (by linarith) (at0 i z eq)]; omega
      · omega
    · by_cases eq : (st z i).val=2*N
      · rw [eq]; exact right i (z+T) (by linarith) (atN i z eq)
      · omega
  have wf := move w hw (1/2) (fun i j hj => by change 2*(1/2)*S.v i ≤ _; simpa using full i j hj)
  have wh := move v hv (1/4) (fun i j hj => by change 2*(1/4)*S.v i ≤ _; linarith only [half i j hj])
  exact dead _ (midpoint_survives_centered_block st w v cap keep visit wf wh)

end Patrolling
