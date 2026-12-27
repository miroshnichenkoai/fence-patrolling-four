import Bound.CenteredTree

namespace Patrolling

def CenteredBox.restrict {k : ℕ} (b cap : CenteredBox k) : CenteredBox k := fun i =>
  (max (b i).1 (cap i).1, min (b i).2 (cap i).2)

def CenteredSurvivesWithin {k : ℕ} (N : ℕ) (w : Fin k → ℕ) (cap : CenteredBox k) : ℕ → CenteredState k N → Prop
  | 0, s => cap.contains s
  | n+1, s => cap.contains s ∧ ∀ p : Fin (N+1), ∃ t, CenteredStep w s t ∧
      (∃ i : Fin k, (t i).val = 2*p.val) ∧ CenteredSurvivesWithin N w cap n t

private theorem within_mem {k N : ℕ} {w : Fin k → ℕ} {cap : CenteredBox k} {n : ℕ} {s : CenteredState k N}
    (h : CenteredSurvivesWithin N w cap n s) : cap.contains s := by cases n <;> first | exact h | exact h.1

def CenteredTree.checkWithin {k : ℕ} (N : ℕ) (w : Fin k → ℕ) : CenteredTree k → ℕ → CenteredBox k → CenteredBox k → Bool
  | .skip, _, _, _ => false
  | .ask _ _, 0, _, _ => false
  | .ask x next, n+1, cap, b =>
      let e := (b.expand N w).restrict cap
      decide (x ≤ N) && (List.finRange k).all (fun i =>
        if (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 then (next i).checkWithin N w n cap (e.pin i (2*x)) else true)
  | .cut i h l r, n, cap, b => l.checkWithin N w n cap (b.left i h) && r.checkWithin N w n cap (b.right i (h+1))

private theorem expand_within {k N : ℕ} {w : Fin k → ℕ} {b cap : CenteredBox k} {s t : CenteredState k N}
    (old : b.contains s) (step : CenteredStep w s t) (allowed : cap.contains t) :
    ((b.expand N w).restrict cap).contains t := by
  intro i
  obtain ⟨hl,hh⟩ := old i
  obtain ⟨hml,hmh⟩ := step i
  obtain ⟨ha,hb⟩ := allowed i
  refine ⟨max_le ?_ ha,le_min (le_min (Nat.le_of_lt_succ (t i).isLt) ?_) hb⟩
  · change (b i).1 - centeredRadius (w i) (b i).1 ≤ (t i).val
    unfold centeredRadius at *; split_ifs at * <;> omega
  · change (t i).val ≤ (b i).2 + centeredRadius (w i) (b i).2
    unfold centeredRadius at *; split_ifs at * <;> omega

theorem CenteredTree.soundWithin {k N : ℕ} (w : Fin k → ℕ) (c : CenteredTree k) {n : ℕ} {cap b : CenteredBox k}
    (hc : c.checkWithin N w n cap b = true) {s : CenteredState k N} (hs : b.contains s) :
    ¬ CenteredSurvivesWithin N w cap n s := by
  induction c generalizing n b s with
  | skip => simp [checkWithin] at hc
  | ask x next ih =>
    rcases n with _ | n
    · simp [checkWithin] at hc
    simp only [checkWithin,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    intro hsurv
    obtain ⟨t,hm,⟨i,hi⟩,hstill⟩ := hsurv.2 ⟨x,Nat.lt_succ_of_le hc.1⟩
    have he := expand_within hs hm (within_mem hstill)
    let e := (b.expand N w).restrict cap
    have hb : (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 := hi ▸ he i
    have child := hc.2 i (List.mem_finRange i)
    rw [ite_eq_left hb] at child
    apply ih i child _ hstill
    intro j
    by_cases hji : j=i
    · subst j; simp [CenteredBox.pin,hi]
    · simpa only [CenteredBox.pin,ite_eq_right hji] using he j
  | cut i v l r ihl ihr =>
    simp only [checkWithin,Bool.and_eq_true] at hc
    by_cases hv : (s i).val ≤ v
    · apply ihl hc.1
      intro j
      by_cases hji : j=i
      · subst j; simpa [CenteredBox.left] using And.intro (hs i).1 hv
      · simpa only [CenteredBox.left,ite_eq_right hji] using hs j
    · apply ihr hc.2
      intro j
      by_cases hji : j=i
      · subst j; simpa [CenteredBox.right] using And.intro (Nat.succ_le_of_lt (by omega : v < (s i).val)) (hs i).2
      · simpa only [CenteredBox.right,ite_eq_right hji] using hs j

end Patrolling
