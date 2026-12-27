import Bound.CenteredTree
import Bound.CenteredKnots

namespace Patrolling

abbrev MetricCell (N : ℕ) := Fin (2*N+1)

def MetricCell.lower {N : ℕ} (x : MetricCell N) : Fin (N+1) := ⟨x.val/2,by have := x.isLt; omega⟩

def MetricCell.upper {N : ℕ} (x : MetricCell N) : Fin (N+1) := ⟨(x.val+1)/2,by have := x.isLt; omega⟩

def MetricCell.clip (N j : ℕ) : MetricCell N := ⟨min j (2*N),by omega⟩

def metricExpand {k N : ℕ} (lo hi : Fin k → MetricCell N → ℕ) (b : CenteredBox k) : CenteredBox k :=
  fun i => (lo i (.clip N (b i).1),hi i (.clip N (b i).2))

theorem metric_trace_of_excess {k N m : ℕ} (hN : 0<N)
    (p : Fin m → Fin (N+1) → ℕ) (ordered : ∀ r i j, i ≤ j → p r i ≤ p r j)
    (zero : ∀ r, p r 0=0) (S : Schedule k) (h : Patrols S)
    (coef : Fin m → ℝ) (positive : ∀ r, 0 ≤ coef r) (hs : ∀ i, 0<S.v i)
    (better : (∑ r,coef r*(p r (Fin.last N):ℝ)) < 2*S.L) :
    ∃ (ε : ℝ) (state : ℝ → CenteredState k N), 0<ε ∧
      2*S.L=(∑ r,coef r*(p r (Fin.last N):ℝ))+ε*N ∧
      (∀ t (box : CenteredBox k), box.contains (state t) →
        (∀ i, (∑ r,coef r*(p r ((MetricCell.clip N (box i).1).lower):ℝ))+ε*((MetricCell.clip N (box i).1).lower.val:ℝ) ≤ 2*S.pos i t) ∧
        (∀ i, 2*S.pos i t ≤ (∑ r,coef r*(p r ((MetricCell.clip N (box i).2).upper):ℝ))+ε*((MetricCell.clip N (box i).2).upper.val:ℝ))) ∧
      (∀ i t (j : Fin (N+1)), 2*S.pos i t=(∑ r,coef r*(p r j:ℝ))+ε*j.val → (state t i).val=2*j.val) ∧
      (∀ i t, (state t i).val = 0 → S.pos i t=0) ∧
      (∀ i t, (state t i).val = 2*N → S.pos i t=S.L) ∧
      (∀ t : ℝ, 1 ≤ t+1/2 → ∀ j : Fin (N+1), ∃ u, |t-u| ≤ 1/2 ∧ ∃ i, ((state u) i).val=2*j.val) ∧
      (∀ (q : ℝ), 0<q → ∀ (v : Fin m → Fin k → ℕ), (∀ i, 2*q*S.v i ≤ ∑ r,coef r*(v r i:ℝ)) →
        ∀ lo hi : Fin k → MetricCell N → ℕ,
          (∀ i (c e : MetricCell N), e.val < lo i c → ∀ r, p r e.upper+v r i ≤ p r c.lower) →
          (∀ i (c e : MetricCell N), hi i c < e.val → ∀ r, p r c.upper+v r i ≤ p r e.lower) →
          ∀ b t u, b.contains (state t) → |t-u| ≤ q → (metricExpand lo hi b).contains (state u)) := by
  classical
  let F (i : Fin (N+1)) := ∑ r,coef r*(p r i : ℝ)
  let ε := (2*S.L-F (Fin.last N))/N
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have he : 0<ε := div_pos (sub_pos.mpr better) hn
  let ix (j : ℕ) : Fin (N+1) := ⟨min j N,by omega⟩
  let g (j : ℕ) := F (ix j)+ε*j
  have fixed (j : Fin (N+1)) : ix j.val=j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  have mono : Monotone F := fun _ _ le => Finset.sum_le_sum (fun r _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ordered r _ _ le)) (positive r))
  have inc : StrictMono g := by
    intro a b lt
    have step := mono (show ix a ≤ ix b from min_le_min_right _ lt.le)
    exact add_lt_add_of_le_of_lt step (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr lt) he)
  have g0 : g 0=0 := by simp [g,ix,F,zero]
  have endv : g N=2*S.L := by
    have last : ix N=Fin.last N := Fin.ext (min_self N)
    dsimp only [g]; rw [last,show ε*N=2*S.L-F (Fin.last N) from div_mul_cancel₀ _ hn.ne']; ring
  have inside (i t) : 2*S.pos i t ∈ Set.Icc (g 0) (g N) := by
    rw [g0,endv]; exact ⟨by linarith [(S.inside i t).1],by linarith [(S.inside i t).2]⟩
  let state (t : ℝ) : CenteredState k N := fun i =>
    ⟨knotLabel N g (2*S.pos i t),Nat.lt_succ_of_le (knotLabel_bounds inc (inside i t)).1⟩
  have coord (i t) : g ((MetricCell.lower (state t i)).val) ≤ 2*S.pos i t ∧ 2*S.pos i t ≤ g ((MetricCell.upper (state t i)).val) :=
    (knotLabel_bounds inc (inside i t)).2
  refine ⟨ε,state,he,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2*S.L=F (Fin.last N)+ε*N
    rw [show ε*N=2*S.L-F (Fin.last N) from div_mul_cancel₀ _ hn.ne']; ring
  · intro t b src
    constructor
    · intro i
      let m := (MetricCell.clip N (b i).1).lower
      have le : m.val≤(MetricCell.lower (state t i)).val := by
        have lo := (src i).1; dsimp [m,MetricCell.clip,MetricCell.lower]; omega
      have bound := (inc.monotone le).trans (coord i t).1
      simpa only [g,fixed,F] using bound
    · intro i
      let m := (MetricCell.clip N (b i).2).upper
      have le : (MetricCell.upper (state t i)).val ≤ m.val := by
        have hi := (src i).2; have inside := (state t i).isLt; dsimp [m,MetricCell.clip,MetricCell.upper]; omega
      have bound := (coord i t).2.trans (inc.monotone le)
      simpa only [g,fixed,F] using bound
  · intro i t j hit
    change knotLabel N g (2*S.pos i t)=2*j.val
    have eq : 2*S.pos i t=g j.val := by simpa only [g,fixed,F] using hit
    rw [eq,knotLabel_exact inc j]
  · intro i t at0
    have le := (coord i t).2
    have ix0 : (MetricCell.upper (state t i)).val=0 := by simp [MetricCell.upper,at0]
    rw [ix0,g0] at le; linarith only [le,(S.inside i t).1]
  · intro i t atN
    have le := (coord i t).1
    have ixN : (MetricCell.lower (state t i)).val=N := by simp [MetricCell.lower,atN]
    rw [ixN,endv] at le; linarith only [le,(S.inside i t).2]
  · intro t time j
    have loc : g j.val/2 ∈ Set.Icc 0 S.L := by
      have l := inc.monotone (Nat.zero_le j.val)
      have r := inc.monotone (Nat.le_of_lt_succ j.isLt)
      constructor <;> linarith only [l,r,g0,endv]
    obtain ⟨i,u,hu,hit⟩ := h (g j.val/2) loc (t+1/2) time
    have dt : |t-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
    refine ⟨u,dt,i,?_⟩
    change knotLabel N g (2*S.pos i u)=2*j.val
    rw [hit,show 2*(g j.val/2)=g j.val by ring,knotLabel_exact inc j]
  · intro q hq v speed lo hi low high b t u src dt
    have pay (i : Fin k) (a b : Fin (N+1)) (enough : ∀ r, p r a+v r i ≤ p r b) : 2*q*S.v i < g b.val-g a.val := by
      have total := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => mul_le_mul_of_nonneg_left
        (show (p r a:ℝ)+(v r i:ℝ) ≤ p r b by exact_mod_cast enough r) (positive r))
      simp only [mul_add,Finset.sum_add_distrib] at total
      change F a+(∑ r,coef r*(v r i:ℝ)) ≤ F b at total
      have lt : a<b := by
        by_contra! opp
        linarith only [mono opp,mul_pos (show 0<2*q by linarith) (hs i),speed i,total]
      dsimp only [g]; rw [fixed,fixed]
      linarith only [total,speed i,mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (show a.val<b.val from lt)) he]
    intro i
    have dist := (S.speed i t u).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg i))
    have stateLo : (MetricCell.clip N (b i).1).lower.val ≤ (MetricCell.lower (state t i)).val := by
      have here := (src i).1
      dsimp [MetricCell.clip,MetricCell.lower]; omega
    have stateHi : (MetricCell.upper (state t i)).val ≤ (MetricCell.clip N (b i).2).upper.val := by
      have here := (src i).2
      have bound := (state t i).isLt
      dsimp [MetricCell.clip,MetricCell.upper]; omega
    constructor
    · by_contra! bad
      have budget := pay i _ _ (low i (.clip N (b i).1) (state u i) bad)
      linarith only [budget,inc.monotone stateLo,(coord i t).1,(coord i u).2,dist,le_abs_self (S.pos i t-S.pos i u)]
    · by_contra! bad
      have budget := pay i _ _ (high i (.clip N (b i).2) (state u i) bad)
      linarith only [budget,inc.monotone stateHi,(coord i t).2,(coord i u).1,dist,neg_abs_le (S.pos i t-S.pos i u)]

end Patrolling
