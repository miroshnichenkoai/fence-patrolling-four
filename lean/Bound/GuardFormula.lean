import Bound.ProbeRosters

namespace Patrolling

noncomputable def guardChainCost (m g o d : ℝ) : ℝ :=
  max (d/2) (2*atlasHarmonic g d) + max (d/2) (d*(3*m+o)/(2*(d+m)))

private theorem guard_chain_parameters {m g o d : ℝ} (hm : 0 < m) (hg : 0 < g) (ho : 0 ≤ o)
    (md : m ≤ d) (gd : g ≤ d) (od : o ≤ d) :
    ∃ p B D A : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ A ∧ 1 ≤ B+D ∧ p+1/2 ≤ B+A ∧ 3/2-p ≤ D+A ∧
      ¬ChainConditions (guardChainCost m g o d) m g o d p B D A := by
  let K := max (d/2) (2*atlasHarmonic g d)
  let Z := max (d/2) (d*(3*m+o)/(2*(d+m)))
  let Y := Z-o/2
  have hd := hm.trans_le md
  have gdpos : 0 < g+d := by linarith
  have mdpos : 0 < m+d := by linarith
  have mgpos : 0 < m+g := by linarith
  have kh := le_max_right (d/2) (2*atlasHarmonic g d)
  have kt : 2*g*d ≤ K*(g+d) := by
    change 2*(g*d/(g+d)) ≤ K at kh
    rw [←mul_div_assoc] at kh
    linarith only [(div_le_iff₀ gdpos).mp kh]
  have low : d/2 ≤ K := le_max_left ..
  have high : K ≤ d := by
    apply max_le (by linarith)
    change 2*(g*d/(g+d)) ≤ d
    rw [←mul_div_assoc,div_le_iff₀ gdpos]
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr gd)]
  have kz : 2 ≤ K/d+K/g := by
    rw [show K/d+K/g=K*(g+d)/(d*g) by field_simp <;> ring,le_div_iff₀ (mul_pos hd hg)]
    linarith only [kt]
  have zl : d/2 ≤ Z := le_max_left ..
  have zt : d*(3*m+o) ≤ Z*(2*(d+m)) :=
    (div_le_iff₀ (by linarith : 0<2*(d+m))).mp (le_max_right ..)
  have yb : m*d/(m+d) ≤ Y := by
    rw [div_le_iff₀ mdpos]
    dsimp [Y]; nlinarith only [zt,mul_nonneg hm.le (sub_nonneg.mpr od)]
  have ym : m/2 ≤ Y := by
    apply le_trans _ yb
    apply (le_div_iff₀ mdpos).mpr
    nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr md)]
  have yn : 0 ≤ Y := by linarith
  have yg : m*g/(m+g) ≤ Y := by
    apply le_trans _ yb
    apply (div_le_div_iff₀ mgpos mdpos).mpr
    nlinarith only [mul_nonneg (mul_self_nonneg m) (sub_nonneg.mpr gd)]
  have ypair : 1 ≤ Y/m+Y/g := by
    rw [show Y/m+Y/g=Y*(m+g)/(m*g) by field_simp <;> ring,le_div_iff₀ (mul_pos hm hg)]
    linarith only [(div_le_iff₀ mgpos).mp yg]
  have yz : 3/2 ≤ Y/m+Z/d := by
    rw [show Y/m+Z/d=(Y*d+Z*m)/(m*d) by field_simp <;> ring,le_div_iff₀ (mul_pos hm hd)]
    dsimp [Y]; nlinarith only [zt]
  let p := 3/2-K/d
  let B := (K+Y)/g-1/2
  let D := (K+Z)/d-1
  let A := Y/m-1/2
  have k0 : 1/2 ≤ K/d := (le_div_iff₀ hd).mpr (by linarith)
  have k1 : K/d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have bFloor : K/g-1/2 ≤ B := by
    dsimp [B]; rw [add_div]; linarith only [div_nonneg yn hg.le]
  have dFloor : K/d-1/2 ≤ D := by
    dsimp [D]; rw [add_div]; linarith only [show 1/2 ≤ Z/d from (le_div_iff₀ hd).mpr (by linarith)]
  refine ⟨p,B,D,A,by dsimp [p]; linarith,by dsimp [p]; linarith,by linarith,by linarith,?_,
    by linarith,?_,?_,?_⟩
  · dsimp [A]; linarith only [show 1/2 ≤ Y/m from (le_div_iff₀ hm).mpr (by linarith)]
  · dsimp [p,B,A]; rw [add_div]; linarith only [kz,ypair]
  · dsimp [p,D,A]; rw [add_div]; linarith only [yz]
  · have pm : (3/2-p)*d=K := by dsimp [p]; field_simp <;> ring
    have pg : (1/2+p)*g ≤ K := (le_div_iff₀ hg).mp (by dsimp [p]; linarith only [kz])
    have bEq : (1/2+B)*g=K+Y := by dsimp [B]; field_simp <;> ring
    have dEq : (1+D)*d=K+Z := by dsimp [D]; field_simp <;> ring
    have aEq : (1/2+A)*m=Y := by dsimp [A]; field_simp <;> ring
    have eq : guardChainCost m g o d=K+Z := rfl
    intro bad
    unfold ChainConditions at bad; rw [eq,bEq,dEq,aEq,pm] at bad
    have yEq : Y=Z-o/2 := rfl
    rcases bad with h | h | h | h | h | h <;> linarith only [h,pm,dEq,yEq,zl,od,pg]

theorem EndpointWitness.guard_formula {v : Fin 4 → ℝ} {L : ℝ} {g o : Fin 4} (w : EndpointWitness v L g o)
    (m : Fin 4) (all : ∀ i, i=m ∨ i=g ∨ i=o ∨ i=3) (diff : g≠3) (gain : (∑ i,v i)/2<L)
    (hm : 0<v m) (hg : 0<v g) (ho : 0 ≤ v o) (md : v m ≤ v 3) (gd : v g ≤ v 3) (od : v o ≤ v 3) :
    L ≤ guardChainCost (v m) (v g) (v o) (v 3) := by
  by_contra! better
  obtain ⟨p,B,D,A,p0,p1,b0,d0,a0,cr,gu,sh,bad⟩ := guard_chain_parameters hm hg ho md gd od
  exact bad (w.chain m all diff _ p B D A better gain p0 p1 b0 d0 a0 cr gu sh)

def GuardFormulaConditions (U m g o d q : ℝ) : Prop :=
  U < d/2+d/2 ∨ U < d/2+(o/2+(3-q)*atlasHarmonic m d/2) ∨
  U < d/2+(q*d/2+(3-q)*atlasHarmonic m d/2) ∨ U < 2*atlasHarmonic g d+d/2 ∨
  U < 2*atlasHarmonic g d+(o/2+(3-q)*atlasHarmonic m d/2) ∨
  U < 2*atlasHarmonic g d+(q*d/2+(3-q)*atlasHarmonic m d/2)

theorem EndpointWitness.formula_conditions {v : Fin 4 → ℝ} {L : ℝ} {g o : Fin 4}
    (w : EndpointWitness v L g o) (m : Fin 4) (all : ∀ i, i=m ∨ i=g ∨ i=o ∨ i=3) (diff : g≠3)
    (U q : ℝ) (better : U<L) (part : (∑ i,v i)/2<L) (hm : 0 < v m) (hg : 0 < v g)
    (ho : 0 ≤ v o) (md : v m ≤ v 3) (gd : v g ≤ v 3) (od : v o ≤ v 3) :
    GuardFormulaConditions U (v m) (v g) (v o) (v 3) q := by
  let M := max (v o) (q*v 3)
  have hd := hm.trans_le md
  have pos : 0 < v m+v 3 := by linarith
  have id : M/2+(3-q)*atlasHarmonic (v m) (v 3)/2-v 3*(3*v m+v o)/(2*(v 3+v m)) =
      (v 3*(M-v o)+v m*(M-q*v 3))/(2*(v m+v 3)) := by
    unfold atlasHarmonic; rw [add_comm (v 3) (v m)]; field_simp; ring
  have nonneg := add_nonneg (mul_nonneg hd.le (sub_nonneg.mpr (le_max_left (v o) (q*v 3))))
    (mul_nonneg hm.le (sub_nonneg.mpr (le_max_right (v o) (q*v 3))))
  have upper := sub_nonneg.mp ((div_nonneg nonneg (by positivity : 0 ≤ 2*(v m+v 3))).trans id.ge)
  have cap := better.trans_le (w.guard_formula m all diff part hm hg ho md gd od)
  unfold guardChainCost at cap
  have bound := cap.trans_le (add_le_add le_rfl (max_le_max_left (v 3/2) upper))
  unfold GuardFormulaConditions
  by_contra! no
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := no
  dsimp only [M] at bound
  simp only [max_def] at bound
  split_ifs at bound <;> linarith only [bound,h0,h1,h2,h3,h4,h5]

end Patrolling
