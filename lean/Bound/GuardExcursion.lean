import Bound.GuardCorridor
import Bound.Confined
import Bound.FourAgents

namespace Patrolling

open Set

theorem guard_block_of_reach (S : Schedule 4) (a : Fin 4) (R W : ℝ)
    (hR : 0≤R) (narrow : 2*R*S.v a < W/2)
    (high : ∀ M : ℝ, ∃ t, M≤t ∧ R*S.v a<S.pos a t)
    (zero : ∀ M : ℝ, ∃ t, M≤t ∧ S.pos a t=0) (N : ℝ) :
    ∃ w : ℝ, N≤w-R ∧ ∀ t∈Icc (w-R) (w+R), S.pos a t≠0 ∧ S.pos a t≤W/2 := by
  obtain ⟨t,ht,peak⟩ := high (N+R)
  obtain ⟨x,above,below⟩ := exists_between (lt_min (by linarith : R*S.v a<W/2-R*S.v a) peak)
  have cap := below.trans_le (min_le_left ..)
  have high := below.trans_le (min_le_right ..)
  have lo : 0≤x := (mul_nonneg hR (S.v_nonneg a)).trans above.le
  obtain ⟨u,hu,hit⟩ := zero t
  have crossed : x ∈ Icc (S.pos a u) (S.pos a t) := ⟨hit ▸ lo,high.le⟩
  obtain ⟨w,hw,atX⟩ := intermediate_value_Icc' hu (S.continuous_pos a).continuousOn crossed
  refine ⟨w,by linarith [hw.1],fun z hz => ?_⟩
  have dist : |z-w| ≤ R := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have H := (S.speed a z w).trans (mul_le_mul_of_nonneg_left dist (S.v_nonneg _))
  rw [atX] at H
  exact ⟨(by nlinarith only [above,(abs_le.mp H).1] : 0 < S.pos a z).ne',
    by nlinarith only [cap,(abs_le.mp H).2]⟩

theorem guard_excursion_block (S : Schedule 4) (h : Patrols S) (a : Fin 4) (R W : ℝ)
    (hR : 0 ≤ R) (narrow : 2*R*S.v a < W/2)
    (need : (∑ j : Fin 3, S.v (a.succAbove j))/2 + R*S.v a < S.L)
    (zero : ∀ t : ℝ, ∃ u, t ≤ u ∧ S.pos a u=0) (N : ℝ) (hN : 0 ≤ N) :
    ∃ w : ℝ, N ≤ w-R ∧ ∀ t ∈ Icc (w-R) (w+R), S.pos a t ≠ 0 ∧ S.pos a t ≤ W/2 := by
  apply guard_block_of_reach S a R W hR narrow _ zero N
  intro M
  by_contra! bounded
  have H := four_agents_confined S h a (a:=0) (b:=R*S.v a) (t₀:=max N M) le_rfl
    (mul_nonneg hR (S.v_nonneg a)) (by linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => S.v_nonneg (a.succAbove j))]) (hN.trans (le_max_left ..))
    (fun u hu => ⟨(S.inside a u).1,bounded u ((le_max_right ..).trans hu)⟩)
  change S.L≤R*S.v a-0+(∑ j : Fin 3,S.v (a.succAbove j))/2 at H
  linarith

theorem separated_guards_corridor_bound (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (hall : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=f)
    (N : ℝ) (hN : 0 ≤ N) (left : ∀ i t, N ≤ t → S.pos i t=0 → i=a ∨ i=f)
    (right : ∀ i t, N ≤ t → S.pos i t=S.L → i=b ∨ i=f)
    (R η : ℝ) (hη : 0 ≤ η) (hηhalf : η ≤ 1/2) (hR : 1+η ≤ R)
    (narrow : 2*R*S.v a < S.v f/2) :
    S.L ≤ max ((1-η)*S.v f) (max (((∑ i, S.v i)-S.v a)/2 + R*S.v a)
      ((S.v f+S.v b)/2 + max (S.v c/2) ((3+2*η-2*R)*S.v c))) := by
  by_contra! bigger
  have far := (le_max_left _ _).trans_lt bigger
  have bounds := (le_max_right _ _).trans_lt bigger
  have g := (le_max_left _ _).trans_lt bounds
  have lost := (le_max_right _ _).trans_lt bounds
  have gain : (∑ i, S.v i)/2 < S.L := by
    nlinarith only [g,mul_nonneg (by linarith : 0 ≤ R-1/2) (S.v_nonneg a)]
  have visits (t : ℝ) : ∃ u, t ≤ u ∧ S.pos a u=0 := by
    obtain ⟨j,u,hu,hit,diff⟩ := twoAtEnd0_four S h gain (max t N) f
    have owner := left j u ((le_max_right ..).trans hu) hit
    exact ⟨u,(le_max_left ..).trans hu,owner.resolve_right diff ▸ hit⟩
  have sum := Fin.sum_univ_succAbove S.v a
  obtain ⟨w,hw,band⟩ := guard_excursion_block S h a R (S.v f) (by linarith) narrow (by linarith) visits N hN
  exact lost.not_ge (guard_corridor_bound S h a b c f hall _ _ _
    (le_refl _) (le_refl _) (le_refl _) N hN left right w R η hη hηhalf hR hw far band)

end Patrolling
