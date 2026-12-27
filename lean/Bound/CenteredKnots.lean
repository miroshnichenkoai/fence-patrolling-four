import Bound.CenteredGame

namespace Patrolling

private noncomputable def lowerKnot (N : ℕ) (g : ℕ → ℝ) (x : ℝ) : ℕ :=
  Nat.findGreatest (fun j => g j ≤ x) N

private theorem lowerKnot_spec {N : ℕ} {g : ℕ → ℝ} (hg : StrictMono g) {x : ℝ}
    (hx : x ∈ Set.Icc (g 0) (g N)) :
    lowerKnot N g x ≤ N ∧ g (lowerKnot N g x) ≤ x ∧ x < g (lowerKnot N g x + 1) := by
  let j := lowerKnot N g x
  have hj : j ≤ N := Nat.findGreatest_le _
  refine ⟨hj, Nat.findGreatest_spec (P := fun t => g t ≤ x) (Nat.zero_le N) hx.1, ?_⟩
  by_cases he : j = N
  · exact hx.2.trans_lt (by change g N < g (j+1); rw [he]; exact hg (Nat.lt_succ_self N))
  · apply lt_of_not_ge
    intro hn
    have := Nat.le_findGreatest (P := fun t => g t ≤ x) (show j+1 ≤ N by omega) hn
    change j+1 ≤ j at this
    omega

noncomputable def knotLabel (N : ℕ) (g : ℕ → ℝ) (x : ℝ) : ℕ :=
  let j := lowerKnot N g x
  if x = g j then 2*j else 2*j+1

theorem knotLabel_bounds {N : ℕ} {g : ℕ → ℝ} (hg : StrictMono g) {x : ℝ}
    (hx : x ∈ Set.Icc (g 0) (g N)) :
    let c := knotLabel N g x
    c ≤ 2*N ∧ g (c/2) ≤ x ∧ x ≤ g ((c+1)/2) := by
  obtain ⟨hj, hlo, hhi⟩ := lowerKnot_spec hg hx
  let j := lowerKnot N g x
  change j ≤ N at hj
  change g j ≤ x at hlo
  change x < g (j+1) at hhi
  change (let c := if x = g j then 2*j else 2*j+1; c ≤ 2*N ∧ g (c/2) ≤ x ∧ x ≤ g ((c+1)/2))
  split <;> rename_i he
  · dsimp only
    rw [show 2*j/2 = j by omega, show (2*j+1)/2 = j by omega]
    exact ⟨by omega, hlo, he.le⟩
  · have hjN : j < N := by
      by_contra! h
      have : j = N := by omega
      exact he (le_antisymm (this ▸ hx.2) hlo)
    dsimp only
    rw [show (2*j+1)/2 = j by omega, show (2*j+1+1)/2 = j+1 by omega]
    exact ⟨by omega, hlo, hhi.le⟩

theorem knotLabel_exact {N : ℕ} {g : ℕ → ℝ} (hg : StrictMono g) (p : Fin (N+1)) :
    knotLabel N g (g p.val) = 2*p.val := by
  have hj : lowerKnot N g (g p.val) = p.val := by
    apply le_antisymm
    · exact hg.le_iff_le.mp (Nat.findGreatest_spec (P := fun t => g t ≤ g p.val) (Nat.le_of_lt_succ p.isLt) (le_refl (g p.val)))
    · exact Nat.le_findGreatest (P := fun t => g t ≤ g p.val) (Nat.le_of_lt_succ p.isLt) (le_refl _)
  simp [knotLabel, hj]

private theorem knot_step {N w : ℕ} {g : ℕ → ℝ} (hg : StrictMono g) {x y : ℝ}
    (hx : x ∈ Set.Icc (g 0) (g N)) (hy : y ∈ Set.Icc (g 0) (g N))
    (hmove : ∀ j, j+w ≤ N → |x-y| < g (j+w) - g j) :
    let s := knotLabel N g x
    let t := knotLabel N g y
    s ≤ t + centeredRadius w s ∧ t ≤ s + centeredRadius w s := by
  set s := knotLabel N g x
  set t := knotLabel N g y
  obtain ⟨hs, hxs, hsx⟩ := knotLabel_bounds hg hx
  obtain ⟨ht, hyt, hty⟩ := knotLabel_bounds hg hy
  change s ≤ 2*N at hs
  change t ≤ 2*N at ht
  change g (s/2) ≤ x at hxs
  change x ≤ g ((s+1)/2) at hsx
  change g (t/2) ≤ y at hyt
  change y ≤ g ((t+1)/2) at hty
  have sep (a b : ℕ) (hab : b ≤ N) (hle : g b - g a ≤ |x-y|) : b < a+w := by
    by_contra! h
    have hgap := hmove a (h.trans hab)
    have hmono := hg.monotone h
    linarith
  have hst := sep ((s+1)/2) (t/2) (by omega)
    (show g (t/2) - g ((s+1)/2) ≤ |x-y| by linarith [neg_abs_le (x-y)])
  have hts := sep ((t+1)/2) (s/2) (by omega)
    (show g (s/2) - g ((t+1)/2) ≤ |x-y| by linarith [le_abs_self (x-y)])
  change s ≤ t + centeredRadius w s ∧ t ≤ s + centeredRadius w s
  unfold centeredRadius
  split <;> omega

theorem centered_knot_locations {k N : ℕ} (g : ℕ → ℝ) (S : Schedule k)
    (hg : StrictMono g) (h0 : g 0=0) (hL : g N/2<S.L) (hN : 0<N) :
    ∃ st : ℝ → CenteredState k N,
      (∀ i t, (st t i).val = 0 → S.pos i t=0) ∧ (∀ i t, (st t i).val = 2*N → S.pos i t=S.L) ∧
      (∀ p : Fin (N+1), ∃ x ∈ Set.Icc 0 S.L, (p.val=0 → x=0) ∧ (p.val=N → x=S.L) ∧
        ∀ i t, S.pos i t=x → (st t i).val=2*p.val) ∧
      ∀ (w : Fin k → ℕ), (∀ i, 0<w i) → ∀ q : ℝ,
        (∀ i j, j+w i≤N → 2*q*S.v i ≤ g (j+w i)-g j) →
        ∀ s t : ℝ, |s-t|≤q → CenteredStep w (st s) (st t) := by
  have hspan : 0 < g N := h0 ▸ hg hN
  have hlen : 0 < S.L := by linarith
  let r := g N / S.L
  have hr : 0 < r := div_pos hspan hlen
  have hr2 : r < 2 := (div_lt_iff₀ hlen).mpr (by linarith)
  let A := S.scale r hr.le
  have hAL : A.L = g N := div_mul_cancel₀ _ hlen.ne'
  have inside (i : Fin k) (t : ℝ) : A.pos i t ∈ Set.Icc (g 0) (g N) := by
    rw [h0, ← hAL]
    exact A.inside i t
  let st (z : ℝ) : CenteredState k N := fun i =>
    ⟨knotLabel N g (A.pos i z), Nat.lt_succ_of_le (knotLabel_bounds hg (inside i z)).1⟩
  have location (p : Fin (N+1)) : ∃ x ∈ Set.Icc 0 S.L, (p.val=0 → x=0) ∧ (p.val=N → x=S.L) ∧
      ∀ i t, S.pos i t=x → (st t i).val=2*p.val := by
    have low : 0 ≤ g p.val := h0 ▸ hg.monotone (Nat.zero_le _)
    have high := hg.monotone (Nat.le_of_lt_succ p.isLt)
    have span : r*S.L=g N := hAL
    refine ⟨g p.val/r,⟨div_nonneg low hr.le,(div_le_iff₀ hr).mpr (by linarith only [span,high])⟩,?_,?_,?_⟩
    · intro hz; rw [hz,h0,zero_div]
    · intro hz; apply (div_eq_iff hr.ne').mpr; rw [hz]; linarith only [span]
    · intro i t hit
      change knotLabel N g (r*S.pos i t)=_
      rw [hit,mul_div_cancel₀ _ hr.ne']; exact knotLabel_exact hg p
  have motion (w : Fin k → ℕ) (hw : ∀ i, 0<w i) (q : ℝ)
      (gaps : ∀ i j, j+w i≤N → 2*q*S.v i≤g (j+w i)-g j)
      (s t : ℝ) (near : |s-t|≤q) : CenteredStep w (st s) (st t) := by
    intro i
    apply knot_step hg (inside i s) (inside i t)
    intro j hj
    have pos : 0 < g (j+w i) - g j := sub_pos.mpr (hg (Nat.lt_add_of_pos_right (hw i)))
    have bound := (A.speed i s t).trans (mul_le_mul_of_nonneg_left near (A.v_nonneg i))
    change |A.pos i s-A.pos i t| ≤ (r*S.v i)*q at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_left (gaps i j hj) hr.le,mul_lt_mul_of_pos_right hr2 pos]
  refine ⟨st,?_,?_,location,motion⟩
  · intro i t he
    change knotLabel N g (A.pos i t) = 0 at he
    have bound := (knotLabel_bounds hg (inside i t)).2.2
    rw [he] at bound; simp only [Nat.zero_add, Nat.reduceDiv, h0] at bound
    have eq : r*S.pos i t = 0 := le_antisymm bound (A.inside i t).1
    exact (mul_eq_zero.mp eq).resolve_left hr.ne'
  · intro i t he
    change knotLabel N g (A.pos i t)=2*N at he
    have bound := (knotLabel_bounds hg (inside i t)).2.1
    rw [he,show 2*N/2=N by omega] at bound
    have eq : A.pos i t = A.L := le_antisymm (A.inside i t).2 (hAL ▸ bound)
    exact mul_left_cancel₀ hr.ne' eq

theorem centered_knot_motion {k N n : ℕ} (g : ℕ → ℝ) (S : Schedule k) (h : PatrolsThrough S n)
    (hg : StrictMono g) (h0 : g 0=0) (hL : g N/2<S.L) (hN : 0<N) :
    ∃ st : ℝ → CenteredState k N,
      (∀ i t, (st t i).val = 0 → S.pos i t=0) ∧ (∀ i t, (st t i).val = 2*N → S.pos i t=S.L) ∧
      (∀ z ∈ Set.Icc (1/2:ℝ) ((n:ℝ)-1/2), ∀ p : Fin (N+1),
        ∃ u : ℝ, |z-u| ≤ 1/2 ∧ ∃ i : Fin k, (st u i).val = 2*p.val) ∧
      ∀ (w : Fin k → ℕ), (∀ i, 0<w i) → ∀ q : ℝ,
        (∀ i j, j+w i≤N → 2*q*S.v i ≤ g (j+w i)-g j) →
        ∀ s t : ℝ, |s-t|≤q → CenteredStep w (st s) (st t) := by
  obtain ⟨st,at0,atN,knots,motion⟩ := centered_knot_locations g S hg h0 hL hN
  refine ⟨st,at0,atN,?_,motion⟩
  intro z hz p
  obtain ⟨x,hx,_,_,cell⟩ := knots p
  obtain ⟨i,u,win,hit⟩ := h x hx (z+1/2) ⟨by linarith [hz.1],by linarith [hz.2]⟩
  exact ⟨u,abs_le.mpr ⟨by linarith [win.2],by linarith [win.1]⟩,i,cell i u hit⟩

theorem centered_knot_trace_through {k N n : ℕ} (w : Fin k → ℕ) (g : ℕ → ℝ) (S : Schedule k) (h : PatrolsThrough S n)
    (hg : StrictMono g) (h0 : g 0 = 0) (hL : g N / 2 < S.L) (hN : 0 < N) (hw : ∀ i, 0 < w i)
    (hgap : ∀ i j, j + w i ≤ N → S.v i ≤ g (j+w i) - g j) :
    ∃ st : ℝ → CenteredState k N,
      (∀ i t, (st t i).val = 0 → S.pos i t=0) ∧ (∀ i t, (st t i).val = 2*N → S.pos i t=S.L) ∧
      ∀ z ∈ Set.Icc (1/2 : ℝ) ((n : ℝ)-1/2), ∀ p : Fin (N+1), ∃ u : ℝ, |z-u| ≤ 1/2 ∧
        CenteredStep w (st z) (st u) ∧ ∃ i : Fin k, (st u i).val = 2*p.val := by
  obtain ⟨st,hzero,hend,visit,move⟩ := centered_knot_motion g S h hg h0 hL hN
  refine ⟨st,hzero,hend,fun z hz p => ?_⟩
  obtain ⟨u,hd,i,hit⟩ := visit z hz p
  exact ⟨u,hd,move w hw (1/2) (fun i j hj => by simpa using hgap i j hj) z u hd,i,hit⟩

theorem exists_survives_of_knots_through {k N n : ℕ} (w : Fin k → ℕ) (g : ℕ → ℝ) (S : Schedule k) (h : PatrolsThrough S n)
    (hg : StrictMono g) (h0 : g 0 = 0) (hL : g N / 2 < S.L) (hN : 0 < N) (hw : ∀ i, 0 < w i)
    (hgap : ∀ i j, j + w i ≤ N → S.v i ≤ g (j+w i) - g j) :
    ∃ s : CenteredState k N, CenteredSurvives N w n s := by
  obtain ⟨st,-,-,visit⟩ := centered_knot_trace_through w g S h hg h0 hL hN hw hgap
  have survives (m : ℕ) : ∀ z : ℝ, (m : ℝ)/2 ≤ z → z ≤ (n : ℝ)-(m : ℝ)/2 → CenteredSurvives N w m (st z) := by
    induction m with
    | zero => intro z _ _; trivial
    | succ m ih =>
      intro z hl hu p
      push_cast at hl hu
      obtain ⟨t,dist,step,hit⟩ := visit z ⟨by linarith [Nat.cast_nonneg (α:=ℝ) m],
        by linarith [Nat.cast_nonneg (α:=ℝ) m]⟩ p
      exact ⟨st t,step,hit,ih t (by linarith [(abs_le.mp dist).2]) (by linarith [(abs_le.mp dist).1])⟩
  exact ⟨st ((n : ℝ)/2),survives n _ le_rfl (by linarith)⟩

end Patrolling
