import Bound.MidpointGame

namespace Patrolling

inductive MidTree (k : ℕ) where
  | empty
  | askAt (angle knot : ℕ) (next : Fin k → MidTree k)
  | split (axis : Fin k) (pivot : ℕ) (lo hi : MidTree k)
  | endState (child : MidTree k)
  | midState (child : MidTree k)

abbrev MidTree.ask {k : ℕ} (knot : ℕ) (next : Fin k → MidTree k) := MidTree.askAt 0 knot next

def MidTree.checkMoves {k : ℕ} (N : ℕ) (full : CenteredBox k → CenteredBox k) (first last : ℕ → CenteredBox k → CenteredBox k) :
    MidTree k → ℕ → Option (ℕ × CenteredBox k) → CenteredBox k → Bool
  | .empty, _, _, b => (List.finRange k).any fun i => (b i).2 < (b i).1
  | .split i v l r, n, u, b =>
      l.checkMoves N full first last n u (b.left i v) && r.checkMoves N full first last n u (b.right i (v+1))
  | .endState c, n, some _, b => c.checkMoves N full first last n none b
  | .midState c, n, some (j,u), b => c.checkMoves N full first last n none ((last j b).restrict u)
  | .askAt j x ch, n+1, none, b =>
      let e := full b
      let u := first j b
      decide (x ≤ N) && (List.finRange k).all fun i =>
        if (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 then (ch i).checkMoves N full first last n (some (j,u)) (e.pin i (2*x)) else true
  | _, _, _, _ => false

abbrev MidTree.check {k : ℕ} (N : ℕ) (w half : Fin k → ℕ) (cap : CenteredBox k)
    (tree : MidTree k) (n : ℕ) (u : Option (CenteredBox k)) :=
  tree.checkMoves N (fun b => (b.expand N w).restrict cap) (fun _ b => (b.expand N half).restrict cap)
    (fun _ b => b.expand N half) n (u.map (fun a => (0,a)))

private theorem mid_expand {k N : ℕ} {w : Fin k → ℕ} {a b : CenteredBox k} {s t : CenteredState k N}
    (hs : a.contains s) (hm : CenteredStep w s t) (ht : b.contains t) :
    ((a.expand N w).restrict b).contains t := by
  intro i
  obtain ⟨hl,hh⟩ := hs i
  obtain ⟨hml,hmh⟩ := hm i
  obtain ⟨ha,hb⟩ := ht i
  refine ⟨max_le ?_ ha,le_min (le_min (Nat.le_of_lt_succ (t i).isLt) ?_) hb⟩
  · change (a i).1 - centeredRadius (w i) (a i).1 ≤ (t i).val
    unfold centeredRadius at *; split_ifs at * <;> omega
  · change (t i).val ≤ (a i).2 + centeredRadius (w i) (a i).2
    unfold centeredRadius at *; split_ifs at * <;> omega

private theorem mid_allowed {k N n : ℕ} {w half : Fin k → ℕ} {b : CenteredBox k} {s : CenteredState k N} :
    MidSurvives N w half b n s → b.contains s := by cases n <;> first | exact id | exact And.left

private def MidRejected {k N : ℕ} {X : Type*} (cell : X → CenteredState k N)
    (live : ℕ → X → Prop) (link : ℕ → X → X → Prop) (n : ℕ)
    (u : Option (ℕ × CenteredBox k)) (b : CenteredBox k) : Prop :=
  match u with
  | none => ∀ s, b.contains (cell s) → live n s → False
  | some (j,a) => ∀ t m, b.contains (cell t) → a.contains (cell m) → link j t m → live n t → live n m → False

theorem MidTree.rejectMoves {k N : ℕ} {X : Type*} (cell : X → CenteredState k N)
    (live : ℕ → X → Prop) (link : ℕ → X → X → Prop) (full : CenteredBox k → CenteredBox k) (first last : ℕ → CenteredBox k → CenteredBox k)
    (linked : ∀ j t m b, b.contains (cell t) → link j t m → (last j b).contains (cell m))
    (reply : ∀ (j : ℕ) n s b, b.contains (cell s) → live (n+1) s → ∀ p : Fin (N+1),
      ∃ t m, (full b).contains (cell t) ∧ (first j b).contains (cell m) ∧ link j t m ∧
        (∃ i, ((cell t) i).val = 2*p.val) ∧ live n t ∧ live n m)
    (c : MidTree k) (n : ℕ) (u : Option (ℕ × CenteredBox k)) (b : CenteredBox k)
    (hc : c.checkMoves N full first last n u b = true) : MidRejected cell live link n u b := by
  induction c generalizing n u b with
  | empty =>
    obtain ⟨i,_,bad⟩ := List.any_eq_true.mp hc
    have ne (s : CenteredState k N) (hs : b.contains s) : False := by
      have lo := (hs i).1
      have hi := (hs i).2
      have no := of_decide_eq_true bad
      omega
    rcases u with _ | a
    · exact fun s hs _ => ne (cell s) hs
    · exact fun t _ ht _ _ _ _ => ne (cell t) ht
  | endState c ih =>
    cases u with
    | none => simp [MidTree.checkMoves] at hc
    | some a => exact fun t _ ht _ _ h _ => ih n none b hc t ht h
  | midState c ih =>
    cases u with
    | none => simp [MidTree.checkMoves] at hc
    | some a =>
      intro t m ht hm step _ h
      have reach := linked a.1 t m b ht step
      exact ih n none _ hc m (fun i => ⟨max_le (reach i).1 (hm i).1, le_min (reach i).2 (hm i).2⟩) h
  | split i v left right il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    have divide (s : CenteredState k N) (hs : b.contains s) :
        (b.left i v).contains s ∨ (b.right i (v+1)).contains s := by
      by_cases less : (s i).val ≤ v
      · left; intro j; by_cases eq : j=i
        · subst j; simpa [CenteredBox.left] using And.intro (hs i).1 less
        · simpa [CenteredBox.left,eq] using hs j
      · right; intro j; by_cases eq : j=i
        · subst j; simpa [CenteredBox.right] using And.intro (show v+1 ≤ (s i).val by omega) (hs i).2
        · simpa [CenteredBox.right,eq] using hs j
    rcases u with _ | a
    · intro s hs h; rcases divide (cell s) hs with hleft | hright
      · exact il n none _ hl s hleft h
      · exact ir n none _ hr s hright h
    · intro t m ht hm step wt wm; rcases divide (cell t) ht with hleft | hright
      · exact il n (some a) _ hl t m hleft hm step wt wm
      · exact ir n (some a) _ hr t m hright hm step wt wm
  | askAt phase x ch ih =>
    rcases n with _ | n
    · cases u <;> simp [MidTree.checkMoves] at hc
    rcases u with _ | a
    · simp only [MidTree.checkMoves,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
      intro s hs h
      obtain ⟨t,m,hs',hm',tm,⟨i,hi⟩,ht,hm⟩ := reply phase n s b hs h ⟨x,Nat.lt_succ_of_le hc.1⟩
      let e := full b
      have good : (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 := hi ▸ hs' i
      have branch := hc.2 i (List.mem_finRange i)
      rw [ite_eq_left good] at branch
      apply ih i n _ _ branch t m _ hm' tm ht hm
      intro j
      by_cases eq : j=i
      · subst j; simp [CenteredBox.pin,hi]
      · simpa [CenteredBox.pin,eq] using hs' j
    · simp [MidTree.checkMoves] at hc

theorem MidTree.sound {k N : ℕ} (c : MidTree k) (w half : Fin k → ℕ) (cap b : CenteredBox k) (n : ℕ)
    (hc : c.check N w half cap n none b = true) {s : CenteredState k N} (hs : b.contains s) :
    ¬ MidSurvives N w half cap n s := by
  apply c.rejectMoves (X := CenteredState k N) id (MidSurvives N w half cap)
    (fun _ => CenteredStep half) _ _ _ _ _ n none b hc s hs
  · intro _ t m box ht step i
    have h := mid_expand ht step (b := CenteredBox.full N)
      (fun j => ⟨Nat.zero_le _,Nat.le_of_lt_succ (m j).isLt⟩)
    exact ⟨(le_max_left ..).trans (h i).1, ((h i).2).trans (min_le_left ..)⟩
  · intro _ r t box ht h p
    obtain ⟨u,m,full,left,right,hit,hu,hm⟩ := h.2 p
    exact ⟨u,m,mid_expand ht full (mid_allowed hu),mid_expand ht left (mid_allowed hm),right,hit,hu,hm⟩

end Patrolling
