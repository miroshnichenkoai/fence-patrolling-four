import Bound.AnchoredMetric
import Bound.MetricCutoffs

namespace Patrolling

def contactCells (N i j : ℕ) : CenteredBox 4 :=
  ![(0,2*i-1),(0,2*j-1),(0,2*N),(0,2*N)]

theorem contact_metric_bound {N a : ℕ} (hN : 0<N)
    (p : Fin 1 → Fin (N+1) → ℕ) (ordered : ∀ r, Monotone (p r)) (zero : ∀ r, p r 0=0)
    (angle : ℕ → Fin a) (θ : Fin a → ℝ) (hθ : ∀ g, 0<θ g) (h₁ : ∀ g, θ g<1)
    (cost : Fin a → Fin 3 → Fin 1 → Fin 4 → ℕ) (lo hi : Fin a → Fin 3 → Fin 4 → MetricCell N → ℕ)
    (low : ∀ g j i r (c : MetricCell N), 0 < lo g j i c →
      p r (MetricCell.clip N (lo g j i c-1)).upper+cost g j r i ≤ p r c.lower)
    (high : ∀ g j i r (c : MetricCell N), hi g j i c < 2*N →
      p r c.upper+cost g j r i ≤ p r (MetricCell.clip N (hi g j i c+1)).lower)
    (x y : Fin (N+1)) (xp : 0<x.val) (yp : 0<y.val)
    (tree : MidTree 4) (depth : ℕ)
    (dead : let expand := fun g j b =>
        (metricExpand (lo (angle g) j) (hi (angle g) j) b).restrict (.full N)
      tree.checkMoves N (expand 0 0) (fun g => expand g 1) (fun g => expand g 2)
        depth none (contactCells N x.val y.val) = true)
    (S : Schedule 4) (h : Patrols S) (u : ℝ) (nn : 0 ≤ u) (hs : ∀ i, 0<S.v i)
    (speed : ∀ g (j : Fin 3) i, ![1,θ g,1-θ g] j * S.v i ≤ u*(cost g j 0 i:ℝ))
    (s t : ℝ) (ls : (depth:ℝ)/2 ≤ s) (lt : (depth:ℝ)/2 ≤ t)
    (near : |s-t| ≤ 1) (zs : S.pos 0 s=0) (zt : S.pos 1 t=0)
    (f : ℝ) (fn : 0 ≤ f) (fh : f ≤ 1)
    (left : 2*S.v 0*f ≤ u*(p 0 x:ℝ)) (right : 2*S.v 1*(1-f) ≤ u*(p 0 y:ℝ)) :
    2*S.L ≤ u*(p 0 (Fin.last N):ℝ) := by
  by_contra! better
  obtain ⟨ε,state,ep,_,bounds,_,_,_,visit,move⟩ :=
    metric_trace_of_excess hN p (fun r _ _ le => ordered r le) zero S h
      (fun _ => u) (fun _ => nn) hs (by simpa only [Fin.sum_univ_one] using better)
  let expand (g : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
    (metricExpand (lo (angle g) j) (hi (angle g) j) b).restrict (.full N)
  have travel (g : ℕ) (j : Fin 3) (b : CenteredBox 4) (t w : ℝ) (src : b.contains (state t))
      (dt : |t-w| ≤ (![1,θ (angle g),1-θ (angle g)] : Fin 3 → ℝ) j/2) (_ : 0≤w) :
      (expand g j b).contains (state w) := by
    have hp : 0 < (![1,θ (angle g),1-θ (angle g)] : Fin 3 → ℝ) j/2 := by
      fin_cases j <;> simp <;> linarith [hθ (angle g),h₁ (angle g)]
    have mv := move _ hp (cost (angle g) j)
      (by intro i; rw [Fin.sum_univ_one]; convert speed (angle g) j i using 1 <;> ring)
      (lo (angle g) j) (hi (angle g) j)
      (fun i z e out r => metric_lower_cutoff _ (ordered r) _ _ (low (angle g) j i r) z e out)
      (fun i z e out r => metric_upper_cutoff _ (ordered r) _ _ (high (angle g) j i r) z e out)
      b t w src dt
    exact fun i => ⟨max_le (mv i).1 (Nat.zero_le _),le_min (mv i).2 (Nat.le_of_lt_succ (state w i).isLt)⟩
  let z := s+f*(t-s)
  have late : 0+(depth:ℝ)/2 ≤ z := by
    unfold z
    linarith [mul_le_mul_of_nonneg_left ls (sub_nonneg.mpr fh),mul_le_mul_of_nonneg_left lt fn]
  have first (i) (v r : ℝ) (k : Fin (N+1)) (pk : 0<k.val)
      (hit : S.pos i v=0) (dist : |z-v|≤r) (pay : 2*S.v i*r ≤ u*(p 0 k:ℝ)) :
      (state z i).val ≤ 2*k.val-1 := by
    let box : CenteredBox 4 := fun j => ((state z j).val,(state z j).val)
    have bound := (bounds z box (fun _ => ⟨le_rfl,le_rfl⟩)).1 i
    rw [Fin.sum_univ_one] at bound
    let m := (MetricCell.clip N (box i).1).lower
    by_contra! out
    have le : k ≤ m := by
      change k.val ≤ min (state z i).val (2*N)/2
      have := k.isLt
      omega
    have pos : 0 < (m.val:ℝ) := by exact_mod_cast pk.trans_le le
    have grow := mul_le_mul_of_nonneg_left (show (p 0 k:ℝ) ≤ p 0 m by exact_mod_cast ordered 0 le) nn
    have speed := (le_abs_self _).trans ((S.speed i z v).trans (mul_le_mul_of_nonneg_left dist (hs i).le))
    change u*(p 0 m:ℝ)+ε*m.val ≤ 2*S.pos i z at bound
    linarith only [mul_pos ep pos,bound,pay,speed,hit,grow]
  apply anchored_section_reject angle θ hθ h₁ expand _ tree depth dead 0 le_rfl state z late _ visit travel
  intro i
  have full : (state z i).val ≤ 2*N := Nat.le_of_lt_succ (state z i).isLt
  have lo : |z-s| ≤ f := by
    unfold z; rw [add_sub_cancel_left,abs_mul,abs_of_nonneg fn,abs_sub_comm]
    exact mul_le_of_le_one_right fn near
  have hi : |z-t| ≤ 1-f := by
    rw [show z-t=(1-f)*(s-t) by unfold z; ring, abs_mul,abs_of_nonneg (sub_nonneg.mpr fh)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr fh) near
  fin_cases i
  · exact ⟨Nat.zero_le _,first 0 s f x xp zs lo left⟩
  · exact ⟨Nat.zero_le _,first 1 t (1-f) y yp zt hi right⟩
  · exact ⟨Nat.zero_le _,full⟩
  · exact ⟨Nat.zero_le _,full⟩

end Patrolling
