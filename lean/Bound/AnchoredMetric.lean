import Bound.MidpointCertificate
import Bound.MetricBoard

namespace Patrolling

theorem anchored_section_reject {N a : ℕ} (angle : ℕ → Fin a) (θ : Fin a → ℝ)
    (hθ : ∀ g, 0<θ g) (h₁ : ∀ g, θ g<1)
    (expand : ℕ → Fin 3 → CenteredBox 4 → CenteredBox 4) (cap : CenteredBox 4)
    (tree : MidTree 4) (depth : ℕ)
    (dead : tree.checkMoves N (expand 0 0) (fun g => expand g 1) (fun g => expand g 2) depth none cap=true)
    (M : ℝ) (mn : 0 ≤ M) (state : ℝ → CenteredState 4 N)
    (z : ℝ) (late : M+(depth:ℝ)/2 ≤ z) (start : cap.contains (state z))
    (visit : ∀ t : ℝ, 1 ≤ t+1/2 → ∀ j : Fin (N+1), ∃ u, |t-u| ≤ 1/2 ∧ ∃ i, ((state u) i).val=2*j.val)
    (travel : ∀ g (j : Fin 3) b t u, b.contains (state t) →
      |t-u| ≤ (![1,θ (angle g),1-θ (angle g)] : Fin 3 → ℝ) j/2 → M ≤ u →
      (expand g j b).contains (state u)) : False := by
  let live (n : ℕ) (t : ℝ) := M+(n:ℝ)/2 ≤ t
  let link (g : ℕ) (u m : ℝ) := |u-m| ≤ (1-θ (angle g))/2 ∧ M ≤ m
  have reject := tree.rejectMoves state live link (expand 0 0) (fun g => expand g 1) (fun g => expand g 2)
    (fun g u m b src pair => travel g 2 b u m src pair.1 pair.2) ?_ depth none cap dead
  · exact reject z start late
  · intro g n t b src lt pnt
    change M+((n+1:ℕ):ℝ)/2 ≤ t at lt
    push_cast at lt
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    obtain ⟨u,dt,hit⟩ := visit t (by linarith) pnt
    let q := θ (angle g)
    have hq : 0<q := hθ _
    have hq₁ : q<1 := h₁ _
    let m := t+q*(u-t)
    have first : |t-m| ≤ q/2 := calc
      |t-m| = q*|t-u| := by rw [show t-m=q*(t-u) by dsimp [m]; ring,abs_mul,abs_of_pos hq]
      _ ≤ q/2 := by linarith only [mul_le_mul_of_nonneg_left dt hq.le]
    have last : |u-m| ≤ (1-q)/2 := calc
      |u-m| = (1-q)*|u-t| := by
        rw [show u-m=(1-q)*(u-t) by dsimp [m]; ring,abs_mul,abs_of_pos (by linarith : 0<1-q)]
      _ ≤ (1-q)/2 := by rw [abs_sub_comm]; linarith only [mul_le_mul_of_nonneg_left dt (by linarith : 0≤1-q)]
    have uLive : live n u := by dsimp [live]; linarith [(abs_le.mp dt).2]
    have mLive : live n m := by dsimp [live]; linarith [(abs_le.mp first).2]
    have uLate : M≤u := by dsimp [live] at uLive; linarith
    have mLate : M ≤ m := by dsimp [live] at mLive; linarith
    exact ⟨u,m,travel 0 0 b t u src dt uLate,travel g 1 b t m src first mLate,⟨last,mLate⟩,hit,uLive,mLive⟩

theorem anchored_tail_reject {N a : ℕ} (angle : ℕ → Fin a) (θ : Fin a → ℝ)
    (hθ : ∀ g, 0<θ g) (h₁ : ∀ g, θ g<1)
    (expand : ℕ → Fin 3 → CenteredBox 4 → CenteredBox 4) (cap : CenteredBox 4)
    (tree : MidTree 4) (depth : ℕ)
    (dead : tree.checkMoves N (expand 0 0) (fun g => expand g 1) (fun g => expand g 2) depth none cap=true)
    (M : ℝ) (mn : 0 ≤ M) (state : ℝ → CenteredState 4 N)
    (keep : ∀ t, M ≤ t → cap.contains (state t))
    (visit : ∀ t : ℝ, 1 ≤ t+1/2 → ∀ j : Fin (N+1), ∃ u, |t-u| ≤ 1/2 ∧ ∃ i, ((state u) i).val=2*j.val)
    (travel : ∀ g (j : Fin 3) b t u, b.contains (state t) →
      |t-u| ≤ (![1,θ (angle g),1-θ (angle g)] : Fin 3 → ℝ) j/2 → M ≤ u →
      (expand g j b).contains (state u)) : False := by
  exact anchored_section_reject angle θ hθ h₁ expand cap tree depth dead M mn state
    (M+(depth:ℝ)/2) le_rfl (keep _ (by linarith [Nat.cast_nonneg (α:=ℝ) depth])) visit travel

theorem anchored_metric_bound_within {N m a : ℕ} (hN : 0<N)
    (p : Fin m → Fin (N+1) → ℕ) (ordered : ∀ r i j, i ≤ j → p r i ≤ p r j)
    (zero : ∀ r, p r 0=0) (angle : ℕ → Fin a) (θ : Fin a → ℝ) (hθ : ∀ g, 0<θ g) (h₁ : ∀ g, θ g<1)
    (cost : Fin a → Fin 3 → Fin m → Fin 4 → ℕ) (lo hi : Fin a → Fin 3 → Fin 4 → MetricCell N → ℕ)
    (low : ∀ g j i (c e : MetricCell N), e.val < lo g j i c → ∀ r, p r e.upper+cost g j r i ≤ p r c.lower)
    (high : ∀ g j i (c e : MetricCell N), hi g j i c < e.val → ∀ r, p r c.upper+cost g j r i ≤ p r e.lower)
    (cap : CenteredBox 4) (shape : ∀ i, (cap i).1 ≤ 1 ∧ 2*N-1 ≤ (cap i).2)
    (tree : MidTree 4) (depth : ℕ)
    (dead : let expand := fun g j b => (metricExpand (lo (angle g) j) (hi (angle g) j) b).restrict cap
      tree.checkMoves N (expand 0 0) (fun g => expand g 1) (fun g => expand g 2) depth none cap = true)
    (S : Schedule 4) (h : Patrols S) (coef : Fin m → ℝ) (positive : ∀ r, 0≤coef r)
    (hs : ∀ i, 0<S.v i)
    (speed : ∀ g (j : Fin 3) i, ![1,θ g,1-θ g] j * S.v i ≤ ∑ r,coef r*(cost g j r i:ℝ))
    (left : ∀ i t, 6≤t → S.pos i t=0 → (cap i).1=0)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → 2*N≤(cap i).2) :
    2*S.L ≤ ∑ r,coef r*(p r (Fin.last N):ℝ) := by
  by_contra! better
  obtain ⟨_,state,_,_,_,_,at0,atN,visit,move⟩ :=
    metric_trace_of_excess hN p ordered zero S h coef positive hs better
  let expand (g : ℕ) (j : Fin 3) (b : CenteredBox 4) := (metricExpand (lo (angle g) j) (hi (angle g) j) b).restrict cap
  have keep (t : ℝ) (late : 6≤t) : cap.contains (state t) := by
    intro i
    have top := (state t i).isLt
    obtain ⟨floor,ceil⟩ := shape i
    constructor
    · by_cases zero : (state t i).val = 0
      · rw [left i t late (at0 i t zero),zero]
      · exact floor.trans (by omega)
    · by_cases endp : (state t i).val = 2*N
      · rw [endp]; exact right i t late (atN i t endp)
      · exact le_trans (by omega) ceil
  have travel (g : ℕ) (j : Fin 3) (b : CenteredBox 4) (t u : ℝ) (src : b.contains (state t))
      (dt : |t-u| ≤ (![1,θ (angle g),1-θ (angle g)] : Fin 3 → ℝ) j/2) (late : 6≤u) :
      (expand g j b).contains (state u) := by
    have hp : 0 < (![1,θ (angle g),1-θ (angle g)] : Fin 3 → ℝ) j/2 := by fin_cases j <;> simp <;> linarith [hθ (angle g),h₁ (angle g)]
    have mv := move _ hp (cost (angle g) j) (fun i => by convert speed (angle g) j i using 1 <;> ring)
      (lo (angle g) j) (hi (angle g) j) (low (angle g) j) (high (angle g) j) b t u src dt
    exact fun i => ⟨max_le (mv i).1 (keep u late i).1,le_min (mv i).2 (keep u late i).2⟩
  exact anchored_tail_reject angle θ hθ h₁ expand cap tree depth dead 6 (by norm_num) state keep visit travel

theorem anchored_metric_bound {N m a : ℕ} (hN : 0<N)
    (p : Fin m → Fin (N+1) → ℕ) (ordered : ∀ r i j, i ≤ j → p r i ≤ p r j)
    (zero : ∀ r, p r 0=0) (angle : ℕ → Fin a) (θ : Fin a → ℝ) (hθ : ∀ g, 0<θ g) (h₁ : ∀ g, θ g<1)
    (cost : Fin a → Fin 3 → Fin m → Fin 4 → ℕ) (lo hi : Fin a → Fin 3 → Fin 4 → MetricCell N → ℕ)
    (low : ∀ g j i (c e : MetricCell N), e.val < lo g j i c → ∀ r, p r e.upper+cost g j r i ≤ p r c.lower)
    (high : ∀ g j i (c e : MetricCell N), hi g j i c < e.val → ∀ r, p r c.upper+cost g j r i ≤ p r e.lower)
    (tree : MidTree 4) (depth : ℕ)
    (dead : let expand := fun g j b => (metricExpand (lo (angle g) j) (hi (angle g) j) b).restrict (equalGuardCells N)
      tree.checkMoves N (expand 0 0) (fun g => expand g 1) (fun g => expand g 2) depth none (equalGuardCells N) = true)
    (S : Schedule 4) (h : Patrols S) (coef : Fin m → ℝ) (positive : ∀ r, 0≤coef r)
    (hs : ∀ i, 0<S.v i)
    (speed : ∀ g (j : Fin 3) i, ![1,θ g,1-θ g] j * S.v i ≤ ∑ r,coef r*(cost g j r i:ℝ))
    (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) :
    2*S.L ≤ ∑ r,coef r*(p r (Fin.last N):ℝ) :=
  anchored_metric_bound_within hN p ordered zero angle θ hθ h₁ cost lo hi low high (equalGuardCells N)
    (by intro i; fin_cases i <;> simp [equalGuardCells]) tree depth dead S h coef positive hs speed
    (fun i t ht he => by rcases left i t ht he with rfl | rfl <;> rfl)
    (fun i t ht he => by rcases right i t ht he with rfl | rfl <;> exact le_rfl)

end Patrolling
