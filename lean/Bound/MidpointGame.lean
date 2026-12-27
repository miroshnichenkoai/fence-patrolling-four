import Bound.RosterGame

namespace Patrolling

def MidSurvives {k : ℕ} (N : ℕ) (w half : Fin k → ℕ) (cap : CenteredBox k) :
    ℕ → CenteredState k N → Prop
  | 0, s => cap.contains s
  | n+1, s => cap.contains s ∧ ∀ x : Fin (N+1), ∃ t m : CenteredState k N,
      CenteredStep w s t ∧ CenteredStep half s m ∧ CenteredStep half t m ∧
      (∃ i : Fin k, (t i).val = 2*x.val) ∧ MidSurvives N w half cap n t ∧ MidSurvives N w half cap n m

def equalGuardCells (N : ℕ) : CenteredBox 4 :=
  ![(0,2*N-1),(1,2*N-1),(1,2*N),(0,2*N)]

theorem MidSurvives.within {k N : ℕ} {w half : Fin k → ℕ} {cap : CenteredBox k} {n : ℕ}
    {s : CenteredState k N} (h : MidSurvives N w half cap n s) : CenteredSurvivesWithin N w cap n s := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    refine ⟨h.1,fun p => ?_⟩
    obtain ⟨t,m,step,_,_,hit,ht,_⟩ := h.2 p
    exact ⟨t,step,hit,ih ht⟩

end Patrolling
