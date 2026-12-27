import Bound.PaddedExcursion

namespace Patrolling

def TwoVisitWindowConditions (U a b c d R H : ℝ) : Prop :=
  let X := 3/2-R
  let E := max 0 (max (2-H-R) (9/4-2*R))
  X*d ≤ 2*R*a ∨ U < (b+c+d)/2+R*a ∨ U < (1/2+H)*d ∨
    U < H*d+b/2 ∨ U < X*d+b/2+(1/2+E)*c

theorem EndpointWitness.two_visit_windows {v : Fin 4 → ℝ} {L : ℝ} {a b : Fin 4}
    (roster : EndpointWitness v L a b) (c : Fin 4) (all : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=3)
    (sum : ∑ i,v i = v a+v b+v c+v 3) (U R H : ℝ) (gain : U<L)
    (r0 : 1 ≤ R) (r1 : R ≤ 5/4) (h0 : 1/2 ≤ H) :
    TwoVisitWindowConditions U (v a) (v b) (v c) (v 3) R H := by
  obtain ⟨S,N,h,rfl,rfl,n0,left,right⟩ := roster
  by_contra! no
  simp only [TwoVisitWindowConditions,not_or,not_le,not_lt] at no
  obtain ⟨thin,room,far,upper,travel⟩ := no
  have part : (∑ i,S.v i)/2<S.L := by
    rw [sum]; nlinarith only [gain,room,mul_nonneg (show 0 ≤ R-1/2 by linarith) (S.v_nonneg a)]
  have high (M : ℝ) : ∃ t, M≤t ∧ R*S.v a<S.pos a t := by
    by_contra! bounded
    have e := Fin.sum_univ_succAbove S.v a
    have cap := four_agents_confined S h a (a:=0) (b:=R*S.v a) (t₀:=max N M) le_rfl
      (mul_nonneg (by linarith) (S.v_nonneg a)) (by linarith [S.v_nonneg b,S.v_nonneg c,S.v_nonneg 3]) (n0.trans (le_max_left ..))
      (fun t ht => ⟨(S.inside a t).1,bounded t ((le_max_right ..).trans ht)⟩)
    change S.L ≤ R*S.v a-0+(∑ j : Fin 3,S.v (a.succAbove j))/2 at cap
    linarith only [cap,e,room,gain,sum]
  have test := padded_excursion_of_reach S h a b c all N U R H (1/2+H) n0 gain part r0 r1 h0
    (by linarith) high left right
  unfold PaddedExcursion at test
  rw [max_eq_left (show 1+H-(1/2+H) ≤ (1/2:ℝ) by linarith)] at test
  rcases test with h | h | h | h | h <;> linarith [mul_nonneg (show 0≤R by linarith) (S.v_nonneg a)]

end Patrolling
