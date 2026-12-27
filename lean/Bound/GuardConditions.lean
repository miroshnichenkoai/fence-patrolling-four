import Bound.GuardSeparation
import Bound.GuardExcursion

namespace Patrolling

def GuardConditions (U a b c d R η : ℝ) : Prop :=
  d/2 ≤ 2*R*a ∨ U < (1-η)*d ∨ U < (b+c+d)/2+R*a ∨
    U < (d+b+c)/2 ∨ U < (d+b)/2+(3+2*η-2*R)*c

theorem guard_conditions_of_rosters (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (all : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=f) (sum : ∑ i,S.v i = S.v a+S.v b+S.v c+S.v f)
    (N : ℝ) (hN : 0 ≤ N)
    (owners : ((∀ i t, N ≤ t → S.pos i t=0 → i=a ∨ i=f) ∧ (∀ i t, N ≤ t → S.pos i t=S.L → i=b ∨ i=f)) ∨
      ((∀ i t, N ≤ t → S.pos i t=0 → i=b ∨ i=f) ∧ (∀ i t, N ≤ t → S.pos i t=S.L → i=a ∨ i=f)))
    (U : ℝ) (gain : U < S.L) (R η : ℝ) (he : 0 ≤ η) (heh : η ≤ 1/2) (hr : 1+η ≤ R) :
    GuardConditions U (S.v a) (S.v b) (S.v c) (S.v f) R η := by
  by_cases wide : S.v f/2 ≤ 2*R*S.v a
  · exact Or.inl wide
  have narrow := lt_of_not_ge wide
  have cap : S.L ≤ max ((1-η)*S.v f) (max (((∑ i, S.v i)-S.v a)/2 + R*S.v a)
        ((S.v f+S.v b)/2 + max (S.v c/2) ((3+2*η-2*R)*S.v c))) := by
    rcases owners with ⟨hl,hh⟩ | ⟨hl,hh⟩
    · exact separated_guards_corridor_bound S h a b c f all N hN hl hh R η he heh hr narrow
    · apply separated_guards_corridor_bound S.reflect h.reflect a b c f all N hN _ _ R η he heh hr narrow
      · intro i t ht hit; exact hh i t ht (by change S.L-S.pos i t=0 at hit; linarith)
      · intro i t ht hit; exact hl i t ht (by change S.L-S.pos i t=S.L at hit; linarith)
  unfold GuardConditions
  by_contra! no
  rcases no with ⟨_,h1,h2,h3,h4⟩
  apply gain.not_ge
  refine cap.trans (max_le h1 (max_le ?_ ?_))
  · rw [sum]; linarith
  · rcases le_total (S.v c/2) ((3+2*η-2*R)*S.v c) with le | le
    · rwa [max_eq_right le]
    · rw [max_eq_left le]; linarith

end Patrolling
