import Patrolling.Tools
import Bound.SingleAgentHorizon

namespace Patrolling

open Set

theorem one_agent_between_guards (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (hall : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=f) (X Y C l r : ℝ) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hc : S.v c ≤ C) (start : 0 ≤ l) (time : 1 ≤ r-l)
    (band : ∀ t ∈ Icc l r, S.pos a t ≤ X ∧ S.L-Y ≤ S.pos b t ∧ S.pos f t ≤ X) :
    S.L ≤ X+Y+max (C/2) ((2-(r-l))*C) := by
  have C0 := (S.v_nonneg c).trans hc
  by_contra! hgain
  let K := max (C/2) ((2-(r-l))*C)
  let ε := (S.L - (X+Y) - K)/4
  have he : 0 < ε := by dsimp [ε,K]; linarith
  let x := X + ε
  let y := S.L - Y - ε
  have width : K < y-x := by dsimp [x,y,ε]; linarith only [he,show 0 < S.L-(X+Y)-K by dsimp [K]; linarith]
  have big : C/2 < y-x := (le_max_left _ _).trans_lt width
  have xy : x ≤ y := by linarith
  have x0 : X < x := by dsimp [x]; linarith
  have yL : y < S.L-Y := by dsimp [y]; linarith
  have forced (p : ℝ) (hp : p ∈ Icc x y) (T : ℝ) (hT : T ∈ Icc (l+1) r) :
      ∃ u ∈ Ico (T-1) T, S.pos c u=p := by
    obtain ⟨i,u,hu,hit⟩ := h p ⟨by linarith [hp.1],by linarith [hp.2]⟩ T (by linarith [hT.1])
    have bg := band u ⟨by linarith [hu.1,hT.1],by linarith [hu.2,hT.2]⟩
    rcases hall i with rfl | rfl | e | rfl
    · exact False.elim (by linarith [bg.1,hp.1])
    · exact False.elim (by linarith [bg.2.1,hp.2])
    · exact ⟨u,hu,e ▸ hit⟩
    · exact False.elim (by linarith [bg.2.2,hp.1])
  have lip (s t : ℝ) : |S.pos c t - S.pos c s| ≤ C*|t-s| :=
    (S.speed c t s).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  have H := one_agent_finite_span (S.pos c) C C0 lip l r x y time big
    (fun T hT => ⟨forced x ⟨le_rfl,xy⟩ T hT, forced y ⟨xy,le_rfl⟩ T hT⟩)
  have term : (2-(r-l))*C ≤ K := le_max_right ..
  linarith

theorem guard_corridor_bound (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (hall : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=f) (B C W : ℝ) (hb : S.v b ≤ B) (hc : S.v c ≤ C) (hf : S.v f ≤ W)
    (N : ℝ) (hN : 0 ≤ N) (left : ∀ i t, N ≤ t → S.pos i t=0 → i=a ∨ i=f)
    (right : ∀ i t, N ≤ t → S.pos i t=S.L → i=b ∨ i=f) (w R η : ℝ)
    (hη : 0 ≤ η) (hηhalf : η ≤ 1/2) (hR : 1+η ≤ R) (hs : N ≤ w-R) (hfar : (1-η)*W < S.L)
    (ha : ∀ t ∈ Icc (w-R) (w+R), S.pos a t ≠ 0 ∧ S.pos a t ≤ W/2) :
    S.L ≤ (W+B)/2 + max (C/2) ((3+2*η-2*R)*C) := by
  have W0 := (S.v_nonneg f).trans hf
  have B0 := (S.v_nonneg b).trans hb
  have C0 := (S.v_nonneg c).trans hc
  have close (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (t : ℝ) (ht : t ∈ Icc (w-R+δ) (w+R-δ)) :
      S.pos f t ≤ (1-δ)*W := by
    let z := max (w-R+1/2) (min t (w+R-1/2))
    have hz : z ∈ Icc (w-R+1/2) (w+R-1/2) :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have dt : |t-z| ≤ 1/2-δ := by
      rw [abs_le]; dsimp [z]; rw [max_def,min_def]; split_ifs <;> constructor <;> linarith [ht.1,ht.2]
    obtain ⟨j,u,hu,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg f⟩ (z+1/2) (by linarith [hz.1])
    have block : u ∈ Icc (w-R) (w+R) := ⟨by linarith [hu.1,hz.1],by linarith [hu.2,hz.2]⟩
    have who : j=f := (left j u (hs.trans block.1) hit).resolve_left (fun e => (ha u block).1 (e ▸ hit))
    subst j
    have du : |z-u| ≤ 1/2 := abs_le.2 ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have dist : |t-u| ≤ 1-δ := by linarith only [abs_sub_le t z u,dt,du]
    have mov := (S.speed f t u).trans (mul_le_mul hf dist (abs_nonneg _) W0)
    rw [hit,sub_zero,abs_of_nonneg (S.inside f t).1] at mov
    rwa [mul_comm] at mov
  let l := w-R+η+1/2
  let r := w+R-η-1/2
  have band (t : ℝ) (ht : t ∈ Icc l r) :
      S.pos a t ≤ W/2 ∧ S.L-B/2 ≤ S.pos b t ∧ S.pos f t ≤ W/2 := by
    dsimp [l,r] at ht
    obtain ⟨i,u,hu,hit⟩ := h S.L ⟨S.L_nonneg f,le_rfl⟩ (t+1/2) (by linarith [ht.1])
    have inner : u ∈ Icc (w-R+η) (w+R-η) := ⟨by linarith [hu.1,ht.1],by linarith [hu.2,ht.2]⟩
    have who : i=b := (right i u (by linarith [inner.1]) hit).resolve_right (fun e =>
      (not_le_of_gt hfar) ((e ▸ hit) ▸ close η hη hηhalf u inner))
    subst i
    have du : |t-u| ≤ 1/2 := abs_le.2 ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have mov := (S.speed b t u).trans (mul_le_mul hb du (abs_nonneg _) B0)
    rw [hit,abs_of_nonpos (sub_nonpos.mpr (S.inside b t).2)] at mov
    have middle := close (1/2) (by norm_num) le_rfl t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨(ha t ⟨by linarith [ht.1],by linarith [ht.2]⟩).2,by linarith,by linarith⟩
  have finish := one_agent_between_guards S h a b c f hall (W/2) (B/2) C l r (by linarith)
    (by linarith) hc (by dsimp [l]; linarith) (by dsimp [l,r]; linarith) band
  have duration : 2-(r-l)=3+2*η-2*R := by dsimp [l,r]; ring
  rw [duration] at finish; linarith

end Patrolling
