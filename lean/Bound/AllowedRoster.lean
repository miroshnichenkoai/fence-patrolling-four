import Bound.EndpointOrientation
import Bound.AtlasEdges

namespace Patrolling

open Set

theorem absent_of_no_outgoing (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L)
    (m : Fin 4) (N : ℝ) (hN : 0 ≤ N) (no : ∀ j, j ≠ m → ¬RootAt S m j N) :
    ∀ t, N ≤ t → S.pos m t ≠ 0 := by
  intro t ht hit
  obtain ⟨j,s,hs,hj,hjm⟩ := twoAtEnd0_four S h hL t m
  obtain ⟨u,v,b,hbm,hu,huv,hgap,h0,h1,hquiet⟩ := consecutive S h 0 ⟨le_rfl,S.L_nonneg m⟩ m t
    (hN.trans ht) hit ⟨j,hjm,s,hs,hj⟩
  exact no b hbm ⟨hbm.symm,u,v,ht.trans hu,huv,hgap,h0,h1,hquiet⟩

theorem endpoint_roster_of_obstructions (S : Schedule 4) (h : Patrols S) (a b f m : Fin 4)
    (cover : ∀ i, i=a ∨ i=b ∨ i=f ∨ i=m) (N : ℝ) (hN : 0≤N) (hL : (∑ i,S.v i)/2 < S.L)
    (slow : ∀ i, S.v i<S.L)
    (noOut : ∀ j, j≠m → ¬ RootAt S m j N ∧ ¬ RootAt S.reflect m j N)
    (apart : ∀ s t, N≤ s → N≤t → |s-t|≤1 →
      ¬((S.pos a s=0 ∧ S.pos b t=0) ∨ (S.pos a s=S.L ∧ S.pos b t=S.L))) :
    ((∀ i t, N ≤ t → S.pos i t=0 → i=a ∨ i=f) ∧ (∀ i t, N ≤ t → S.pos i t=S.L → i=b ∨ i=f)) ∨
    ((∀ i t, N ≤ t → S.pos i t=0 → i=b ∨ i=f) ∧ (∀ i t, N ≤ t → S.pos i t=S.L → i=a ∨ i=f)) := by
  have off0 := absent_of_no_outgoing S h hL m N hN fun j hj => (noOut j hj).1
  have offL := absent_of_no_outgoing S.reflect h.reflect hL m N hN fun j hj => (noOut j hj).2
  apply endpoint_orientation S h a b f N hN slow _ apart
  intro i t hn hit
  rcases cover i with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · rcases hit with h0 | h1
    · exact (off0 t hn h0).elim
    · exact (offL t hn (by change S.L-S.pos i t=0; rw [h1,sub_self])).elim

theorem no_close_visits_of_cost (S : Schedule 4) (h : Patrols S) (W U : ℝ)
    (hW : ∀ i, S.v i ≤ W) (hU : U<S.L) (i j : Fin 4) (hij : i≠j) (cost : pairBorderCost S.v W i j ≤ U)
    (s t : ℝ) (hs : 6 ≤ s) (hgap : |s-t| ≤ 1) :
    ¬((S.pos i s=0 ∧ S.pos j t=0) ∨ (S.pos i s=S.L ∧ S.pos j t=S.L)) := by
  rintro (⟨hs0,ht0⟩ | ⟨hsL,htL⟩)
  · have H := pair_border_bound S h W hW i j hij s t (by norm_num; exact hs) hgap hs0 ht0
    linarith
  · have H := pair_border_bound S.reflect h.reflect W hW i j hij s t (by norm_num; exact hs) hgap
      (by change S.L-S.pos i s=0; rw [hsL,sub_self]) (by change S.L-S.pos j t=0;rw [htL,sub_self])
    change S.L ≤ pairBorderCost S.v W i j at H
    linarith

end Patrolling
