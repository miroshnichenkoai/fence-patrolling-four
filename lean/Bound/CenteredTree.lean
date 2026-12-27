import Bound.CenteredGame

namespace Patrolling

abbrev CenteredBox (k : ℕ) := Fin k → ℕ × ℕ

def CenteredBox.contains {k N : ℕ} (b : CenteredBox k) (s : CenteredState k N) : Prop :=
  ∀ i, (b i).1 ≤ (s i).val ∧ (s i).val ≤ (b i).2

def CenteredBox.full {k : ℕ} (N : ℕ) : CenteredBox k := fun _ => (0, 2 * N)

def CenteredBox.expand {k : ℕ} (N : ℕ) (w : Fin k → ℕ) (b : CenteredBox k) : CenteredBox k := fun i =>
  let (l, h) := b i
  (l - centeredRadius (w i) l, min (2 * N) (h + centeredRadius (w i) h))

private theorem expanded_contains {k N : ℕ} (w : Fin k → ℕ) {b : CenteredBox k} {s t : CenteredState k N}
    (hs : b.contains s) (hm : CenteredStep w s t) : (b.expand N w).contains t := by
  intro i
  obtain ⟨hl, hh⟩ := hs i
  obtain ⟨hml, hmh⟩ := hm i
  have ht := (t i).isLt
  change (b i).1 - centeredRadius (w i) (b i).1 ≤ (t i).val ∧
    (t i).val ≤ min (2*N) ((b i).2 + centeredRadius (w i) (b i).2)
  unfold centeredRadius at *
  constructor
  · split_ifs at * <;> omega
  · apply le_min (by omega)
    split_ifs at * <;> omega

inductive CenteredTree (k : ℕ) where
  | skip
  | ask (target : ℕ) (next : Fin k → CenteredTree k)
  | cut (i : Fin k) (atCell : ℕ) (left right : CenteredTree k)

def CenteredBox.pin {k : ℕ} (b : CenteredBox k) (i : Fin k) (x : ℕ) : CenteredBox k := fun j =>
  if j = i then (x, x) else b j

def CenteredBox.left {k : ℕ} (b : CenteredBox k) (i : Fin k) (h : ℕ) : CenteredBox k := fun j =>
  if j = i then ((b j).1, h) else b j

def CenteredBox.right {k : ℕ} (b : CenteredBox k) (i : Fin k) (l : ℕ) : CenteredBox k := fun j =>
  if j = i then (l, (b j).2) else b j

def CenteredTree.checkMoves {k : ℕ} (N : ℕ) (expand : CenteredBox k → CenteredBox k) : CenteredTree k → ℕ → CenteredBox k → Bool
  | .skip, _, _ => false
  | .ask _ _, 0, _ => false
  | .ask x next, n+1, b =>
      let e := expand b
      decide (x ≤ N) && (List.finRange k).all (fun i =>
        if (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 then (next i).checkMoves N expand n (e.pin i (2*x)) else true)
  | .cut i h l r, n, b => l.checkMoves N expand n (b.left i h) && r.checkMoves N expand n (b.right i (h+1))

abbrev CenteredTree.check {k : ℕ} (N : ℕ) (w : Fin k → ℕ) (c : CenteredTree k) :=
  c.checkMoves N (CenteredBox.expand N w)

theorem CenteredTree.rejectTrace {k N : ℕ} {X : Type*} (expand : CenteredBox k → CenteredBox k)
    (cell : X → CenteredState k N) (live : ℕ → X → Prop)
    (reply : ∀ (n : ℕ) (x : X) (b : CenteredBox k), live (n+1) x → b.contains (cell x) →
      ∀ p : Fin (N+1), ∃ y : X, (expand b).contains (cell y) ∧ (∃ i : Fin k, ((cell y) i).val=2*p.val) ∧ live n y)
    (c : CenteredTree k) {n : ℕ} {b : CenteredBox k} (hc : c.checkMoves N expand n b=true)
    {x : X} (hs : b.contains (cell x)) : ¬ live n x := by
  induction c generalizing n b x with
  | skip => simp [checkMoves] at hc
  | ask p next ih =>
    rcases n with _ | n
    · simp [checkMoves] at hc
    simp only [checkMoves,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    intro keep
    obtain ⟨y,he,⟨i,hit⟩,rest⟩ := reply n x b keep hs ⟨p,Nat.lt_succ_of_le hc.1⟩
    have inBox : ((expand b) i).1 ≤ 2*p ∧ 2*p ≤ ((expand b) i).2 := hit ▸ he i
    have child := hc.2 i (List.mem_finRange i)
    rw [ite_eq_left inBox] at child
    apply ih i child _ rest
    intro j
    by_cases same : j=i
    · subst j; simp [CenteredBox.pin,hit]
    · simpa only [CenteredBox.pin,ite_eq_right same] using he j
  | cut i v l r ihl ihr =>
    simp only [checkMoves,Bool.and_eq_true] at hc
    by_cases small : ((cell x) i).val ≤ v
    · apply ihl hc.1
      intro j
      by_cases eq : j=i
      · subst j; simpa [CenteredBox.left] using And.intro (hs i).1 small
      · simpa only [CenteredBox.left,ite_eq_right eq] using hs j
    · apply ihr hc.2
      intro j
      by_cases eq : j=i
      · subst j; simpa [CenteredBox.right] using And.intro (Nat.succ_le_of_lt (lt_of_not_ge small)) (hs i).2
      · simpa only [CenteredBox.right,ite_eq_right eq] using hs j

theorem CenteredTree.sound {k N : ℕ} (w : Fin k → ℕ) (c : CenteredTree k) {n : ℕ} {b : CenteredBox k}
    (hc : c.check N w n b = true) {s : CenteredState k N} (hs : b.contains s) : ¬ CenteredSurvives N w n s := by
  apply c.rejectTrace _ id (CenteredSurvives N w) _ hc hs
  intro n x b keep here p
  obtain ⟨y,step,hit,rest⟩ := keep p
  exact ⟨y,expanded_contains w here step,hit,rest⟩

end Patrolling
