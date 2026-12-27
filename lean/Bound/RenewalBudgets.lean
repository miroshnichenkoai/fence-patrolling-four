import Bound.GuardStripBudget
import Bound.ProbeRosters
import Bound.RenewalContact

namespace Patrolling.RenewalCoefficient

private theorem roster_strip {v : Fin 4 → ℝ} {L : ℝ} {g o : Fin 4}
    (w : EndpointWitness v L g o) (m : Fin 4)
    (all : ∀ i,i=g ∨ i=o ∨ i=m ∨ i=3) (comp : ({g,m,3} : Finset (Fin 4))ᶜ={o})
    (gm : g≠m) (om : o≠m) (mf : m≠3)
    (U : ℝ) (base : (v g+v o+v m+v 3)/2 ≤ U) (gain : U<L)
    (positive : ∀ i, 0 < v i) (cap : ∀ i,v i ≤ v 3) (long : v 3 ≤ U)
    (sum : ∑ i,v i=v g+v o+v m+v 3)
    (center : max (v 3/2) (2*atlasHarmonic (v m) (v 3))+atlasHarmonic (v g) (v 3)+atlasHarmonic (v o) (v 3) ≤ U)
    (first : 2*v g+atlasHarmonic (v o) (v 3) ≤ U ∨
      (v m ≤ v g ∧ 3*v g/2+atlasHarmonic (v o) (v 3) ≤ U ∧
        5*v g/2+(v o+v 3)/2+atlasHarmonic (v o) (v 3) ≤ 2*U))
    (last : v m ≤ v o ∧ 3*v o/2+atlasHarmonic (v g) (v 3) ≤ U ∧
      5*v o/2+(v g+v 3)/2+atlasHarmonic (v g) (v 3) ≤ 2*U) : False := by
  obtain ⟨S,N,h,rfl,rfl,nn,gl,gr⟩ := w
  have left (i t) (ht : N ≤ t) (hit : S.pos i t=0) : S.pos g t=0 ∨ S.pos 3 t=0 := by
    rcases gl i t ht hit with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  have right (i t) (ht : N ≤ t) (hit : S.pos i t=S.L) : S.pos o t=S.L ∨ S.pos 3 t=S.L := by
    rcases gr i t ht hit with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  have better : (∑ i,S.v i)/2 < S.L := by rw [sum]; exact base.trans_lt gain
  have bound := guard_strip_roster_bound S h g o m 3 all comp mf cap (positive 3) N nn left right better
    (U-atlasHarmonic (S.v o) (S.v 3)) (U-atlasHarmonic (S.v g) (S.v 3)) (by
      intro t ht
      have perm : ∀ i,i=g ∨ i=m ∨ i=o ∨ i=3 := fun i => by have := all i; tauto
      rcases first with cheap | ⟨order,one,two⟩
      · exact (guard_at_most_twice S h g o m 3 perm gm N nn left right (base.trans_lt gain)
          (long.trans_lt gain) t ht).trans (by linarith)
      · exact (guard_linear_budget S h g o m 3 perm gm N nn left right U base gain long order
          (positive g) t ht).trans (max_le (by linarith) (by linarith))) (by
      intro t ht
      have low (i s) (hs : N ≤ s) (hit : S.reflect.pos i s=0) :
          S.reflect.pos o s=0 ∨ S.reflect.pos 3 s=0 := by
        change S.L-S.pos i s=0 at hit
        change S.L-S.pos o s=0 ∨ S.L-S.pos 3 s=0
        rcases right i s hs (by linarith) with z | z <;> [left;right] <;> linarith
      have high (i s) (hs : N ≤ s) (hit : S.reflect.pos i s=S.reflect.L) :
          S.reflect.pos g s=S.reflect.L ∨ S.reflect.pos 3 s=S.reflect.L := by
        change S.L-S.pos i s=S.L at hit
        change S.L-S.pos g s=S.L ∨ S.L-S.pos 3 s=S.L
        rcases left i s hs (by linarith) with z | z <;> [left;right] <;> linarith
      have result := guard_linear_budget S.reflect h.reflect o g m 3 (fun i => by have := all i; tauto) om N nn
        low high U (by change (S.v o+S.v g+S.v m+S.v 3)/2 ≤ U; linarith) gain long last.1 (positive o) t ht
      change S.L-S.pos o t ≤ max (3*S.v o/2) (5*S.v o/2+(S.v g+S.v 3)/2-U) at result
      exact result.trans (max_le (by linarith [last.2.1]) (by linarith [last.2.2])))
  exact gain.not_ge (bound.trans (max_le center (max_le (by linarith) (by linarith))))

theorem cross_strip {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 0 2)
    (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < L) : CrossStrip a b c d := by
  by_contra no
  simp only [CrossStrip,not_or,not_lt] at no
  obtain ⟨long,p,q,r,s,t⟩ := no
  apply roster_strip w 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    _ _ gain _ _ long _ (cost_of_parts p q) (Or.inl r) ⟨bc,s,t⟩
  · simp [threshold]; linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring

theorem medium_strip {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < L) : MediumStrip a b c d := by
  by_contra no
  simp only [MediumStrip,not_or,not_lt] at no
  obtain ⟨long,p,q,r,s,t,u⟩ := no
  apply roster_strip w 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    _ _ gain _ _ long _ (cost_of_parts p q) (Or.inr ⟨ab,r,s⟩) ⟨ab.trans bc,t,u⟩
  · simp [threshold]; linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring

end Patrolling.RenewalCoefficient
