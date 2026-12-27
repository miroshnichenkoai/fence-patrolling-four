import Bound.Points

namespace Patrolling

abbrev CenteredState (k N : ℕ) := Fin k → Fin (2 * N + 1)

def centeredRadius (w c : ℕ) : ℕ := if c % 2 = 0 then 2 * w - 1 else 2 * w

def CenteredStep {k N : ℕ} (w : Fin k → ℕ) (s t : CenteredState k N) : Prop :=
  ∀ i, (s i).val ≤ (t i).val + centeredRadius (w i) (s i).val ∧
    (t i).val ≤ (s i).val + centeredRadius (w i) (s i).val

def CenteredSurvives {k : ℕ} (N : ℕ) (w : Fin k → ℕ) : ℕ → CenteredState k N → Prop
  | 0, _ => True
  | n + 1, s => ∀ p : Fin (N + 1), ∃ t, CenteredStep w s t ∧
      (∃ i : Fin k, (t i).val = 2 * p.val) ∧ CenteredSurvives N w n t

def Schedule.reindex {k : ℕ} (S : Schedule k) (σ : Equiv.Perm (Fin k)) : Schedule k where
  L := S.L
  v := S.v ∘ σ
  pos := S.pos ∘ σ
  speed i := S.speed (σ i)
  inside i := S.inside (σ i)

theorem Patrols.reindex {k : ℕ} {S : Schedule k} (h : Patrols S) (σ : Equiv.Perm (Fin k)) :
    Patrols (S.reindex σ) := by
  intro x hx T hT
  obtain ⟨i, u, hu, he⟩ := h x hx T hT
  exact ⟨σ.symm i, u, hu, by simpa [Schedule.reindex] using he⟩

end Patrolling
