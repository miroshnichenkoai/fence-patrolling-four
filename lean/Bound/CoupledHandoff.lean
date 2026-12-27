import Bound.OppositeHandoff
import Bound.FiniteWindows
import Bound.ObservedBorder

namespace Patrolling

open Set

private theorem named_switch (S : Schedule 4) (h : Patrols S) (x l r : ℝ) (hx : x∈Icc 0 S.L)
    (late : 0 ≤ l) (m f : Fin 4) (ne : m≠f)
    (only : ∀ i w, w∈Ico l r → S.pos i w=x → i=m ∨ i=f)
    (first : ∃ u∈Ico l r, S.pos m u=x) (last : ∃ v∈Ico l r, S.pos f v=x) :
    SwitchWithin S x l r m f ∨ SwitchWithin S x l r f m := by
  obtain ⟨u,hu,hit⟩ := first
  obtain ⟨v,hv,other⟩ := last
  have build (a b : Fin 4) (diff : a≠b) (s t : ℝ) (ns : l ≤ s) (tr : t < r) (st : s ≤ t)
      (z : S.pos a s=x) (far : S.pos b t=x)
      (owners : ∀ i w, w∈Ico l r → S.pos i w=x → i=a ∨ i=b) : SwitchWithin S x l r a b := by
    obtain ⟨s',t',i,neq,ss,ord,tt,gap,one,two,quiet⟩ :=
      consecutive_between S h x hx a s t (late.trans ns) st z ⟨b,diff.symm,far⟩
    obtain rfl := (owners i t' ⟨ns.trans (ss.trans ord),tt.trans_lt tr⟩ two).resolve_left neq
    exact ⟨s',t',diff,ns.trans ss,ord,tt.trans_lt tr,gap,one,two,quiet⟩
  rcases le_total u v with uv | vu
  · exact Or.inl (build m f ne u v hu.1 hv.2 uv hit other only)
  · exact Or.inr (build f m ne.symm v u hv.1 hu.2 vu other hit (fun i w hw eq => (only i w hw eq).symm))

theorem complementary_switch_at_center (S : Schedule 4) (h : Patrols S) (i j m f : Fin 4)
    (all : ∀ k, k=i ∨ k=j ∨ k=m ∨ k=f) (different : m≠f)
    (s t r K p q : ℝ) (late : 3 ≤ r) (p0 : 0 ≤ p) (p1 : p ≤ 1/2) (q0 : 0 ≤ q) (q1 : q ≤ 1/2)
    (zi : S.pos i s=0) (zj : S.pos j t=0)
    (pi : S.v i*(1/2+|r-s|) ≤ K) (pj : S.v j*(1/2+|r-t|) ≤ K)
    (costM : K + max ((1/2+p)*max (S.v i) (S.v j)) (S.v f/2+max (p*max (S.v i) (S.v j)) ((1-p)*S.v m)) < S.L)
    (costF : K + max ((1/2+q)*max (S.v i) (S.v j)) (S.v m/2+max (q*max (S.v i) (S.v j)) ((1-q)*S.v f)) < S.L) :
    let a := r-(1+max p q)
    let b := r+(1+max p q)
    SwitchWithin S S.L a b m f ∨ SwitchWithin S S.L a b f m := by
  let C := max (S.v i) (S.v j)
  let R := max p q
  let J := Ico (r-(1+R)) (r+(1+R))
  have pR : p ≤ R := le_max_left ..
  have qR : q ≤ R := le_max_right ..
  have R0 := p0.trans pR
  have R1 : R ≤ 1/2 := max_le p1 q1
  have loc : K+(1/2+R)*C < S.L := by
    have lowP := lt_of_le_of_lt (add_le_add le_rfl (le_max_left _ _)) costM
    have lowQ := lt_of_le_of_lt (add_le_add le_rfl (le_max_left _ _)) costF
    rcases le_total p q with pq | qp
    · simpa only [R,max_eq_right pq,C] using lowQ
    · simpa only [R,max_eq_left qp,C] using lowP
  have owners (k : Fin 4) (z : ℝ) (hz : z∈J) (hit : S.pos k z=S.L) : k=m ∨ k=f := by
    have close : |z-r| ≤ 1/2+(1/2+R) := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    rcases all k with eq | eq | eq | eq <;> subst k
    · have cap := handoff_position_bound S i s r z K (1/2+R) zi pi close
      rw [hit] at cap
      linarith only [cap,loc,mul_le_mul_of_nonneg_left (le_max_left (S.v i) (S.v j)) (show 0 ≤ 1/2+R by linarith)]
    · have cap := handoff_position_bound S j t r z K (1/2+R) zj pj close
      rw [hit] at cap
      linarith only [cap,loc,mul_le_mul_of_nonneg_left (le_max_right (S.v i) (S.v j)) (show 0 ≤ 1/2+R by linarith)]
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply named_switch S h S.L _ _ ⟨S.L_nonneg i,le_rfl⟩ (by linarith) m f different owners
  · by_contra! no
    apply costM.not_ge
    apply shifted_handoff_bound_at_center S h i j m f all s t r K p p0 p1 late zi zj pi pj
    intro w hw; exact no w ⟨by linarith [hw.1],by linarith [hw.2]⟩
  · by_contra! no
    apply costF.not_ge
    apply shifted_handoff_bound_at_center S h i j f m (fun k => by rcases all k with eq | eq | eq | eq <;> tauto)
      s t r K q q0 q1 late zi zj pi pj
    intro w hw; exact no w ⟨by linarith [hw.1],by linarith [hw.2]⟩

end Patrolling
