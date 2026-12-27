import Bound.MidpointKnots
import Bound.CenteredKnapsack
import Bound.Exported.EqualMidpoint
import Bound.Exported.EqualMidpoint44411
import Bound.Exported.Roster2223
import Bound.OrderedSlowRoster
import Bound.SortStarLeaves
import Bound.FourPoints

namespace Patrolling

theorem equal_guard_rosters (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (bd : b ≤ d) (hv : S.v = ![b,b,b,d]) (better : (3*b+d)/2<S.L) :
    ∃ T : Schedule 4, Patrols T ∧ T.v=![b,b,b,d] ∧ T.L=S.L ∧
      (∀ i t, 6≤t → T.pos i t=0 → i=0 ∨ i=3) ∧ (∀ i t, 6≤t → T.pos i t=T.L → i=2 ∨ i=3) := by
  obtain ⟨T,pat,vel,len,_,order⟩ := order_three_equal_paths S h 3 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [hv]) (by simp [hv])
  have vs := vel.trans hv
  have separate (A : Schedule 4) (hA : Patrols A) (vA : A.v=![b,b,b,d]) (lA : A.L=S.L)
      (t : ℝ) (ht : 6≤t) (zero : A.pos 0 t=0 ∧ A.pos 1 t=0) : False := by
    have lim := simultaneous_border_bound A hA b b b d vA hb.le le_rfl le_rfl bd t ht zero
    have share := atlas_harmonic_tangent b d 1 hb.le (hb.le.trans bd)
    rw [lA] at lim
    linarith
  let P := T.reflect.reindex (Equiv.swap 0 2)
  have vp : P.v=![b,b,b,d] := by
    funext i; fin_cases i <;> norm_num [P,Schedule.reindex,Schedule.reflect,vs,Equiv.swap_apply_def]
  have front (i : Fin 4) (t : ℝ) (ht : 6≤t) (hit : T.pos i t=0) : i=0 ∨ i=3 := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · decide
    · exact (separate T pat vs len t ht ⟨le_antisymm ((order t).1.trans hit.le) (T.inside 0 t).1,hit⟩).elim
    · have h1 := le_antisymm ((order t).2.trans hit.le) (T.inside 1 t).1
      exact (separate T pat vs len t ht ⟨le_antisymm ((order t).1.trans h1.le) (T.inside 0 t).1,h1⟩).elim
    · decide
  have back (i : Fin 4) (t : ℝ) (ht : 6≤t) (hit : T.pos i t=T.L) : i=2 ∨ i=3 := by
    have avoid (h1 : T.pos 1 t=T.L) : False := by
      have h2 := le_antisymm (T.inside 2 t).2 (h1 ▸ (order t).2)
      apply separate P (pat.reflect.reindex _) vp len t ht
      constructor
      · change T.L-T.pos 2 t=0; rw [h2,sub_self]
      · change T.L-T.pos 1 t=0; rw [h1,sub_self]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact (avoid (le_antisymm (T.inside 1 t).2 (hit ▸ (order t).1))).elim
    · exact (avoid hit).elim
    · decide
    · decide
  exact ⟨T,pat,vs,len,front,back⟩

private theorem equal_interval {N depth : ℕ} (p hp q hq lo hi : ℕ) (hN : 0<N)
    (pos : ∀ i : Fin 4, 0 < ![p,hp,q,hq] i)
    (dead : ∀ s : CenteredState 4 N, ¬ MidSurvives N ![p,p,p,q] ![hp,hp,hp,hq] (equalGuardCells N) depth s)
    (check : ∀ i j k l : ℕ, p*i+hp*j+q*k+hq*l≤N →
      2*(2*i+j)+(2*k+l)*lo ≤ 12+2*lo ∧ 2*(2*i+j)+(2*k+l)*hi ≤ 12+2*hi)
    (b d : ℝ) (hb : 0<b) (bd : b≤d) (hlo : lo*b≤2*d) (hhi : 2*d≤hi*b)
    (S : Schedule 4) (h : Patrols S) (hv : S.v=![b,b,b,d]) : S.L ≤ (3*b+d)/2 := by
  by_contra! better
  obtain ⟨T,pat,vs,len,left,right⟩ := equal_guard_rosters S h b d hb bd hv better
  have values : ∀ i : Fin 4, 0 ≤ ![b,b/2,d,d/2] i := by
    intro i; fin_cases i <;> simp <;> linarith
  have packing (n : Fin 4 → ℕ) (budget : (∑ i, n i*(![p,hp,q,hq] i)) ≤ N) :
      (∑ i, (n i : ℝ)*(![b,b/2,d,d/2] i)) ≤ 2*((3*b+d)/2) := by
    rw [Fin.sum_univ_four] at budget ⊢
    change n 0*p + n 1*hp + n 2*q + n 3*hq ≤ N at budget
    simp only [mul_comm (n 0) p,mul_comm (n 1) hp,mul_comm (n 2) q,mul_comm (n 3) hq] at budget
    obtain ⟨ll,uu⟩ := check _ _ _ _ budget
    have low : 2*(2*(n 0:ℝ)+n 1)+(2*(n 2:ℝ)+n 3)*lo ≤ 12+2*(lo:ℝ) := by exact_mod_cast ll
    have high : 2*(2*(n 0:ℝ)+n 1)+(2*(n 2:ℝ)+n 3)*hi ≤ 12+2*(hi:ℝ) := by exact_mod_cast uu
    change (n 0:ℝ)*b + n 1*(b/2) + n 2*d + n 3*(d/2) ≤ 2*((3*b+d)/2)
    rcases le_total (2*(n 2:ℝ)+n 3) 2 with le | le
    · nlinarith only [mul_le_mul_of_nonneg_right low hb.le,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hlo)]
    · nlinarith only [mul_le_mul_of_nonneg_right high hb.le,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr hhi)]
  obtain ⟨g,mono,zero,span,gap⟩ := exists_knots_of_packings ![p,hp,q,hq] pos hN ![b,b/2,d,d/2]
    values S.L ((3*b+d)/2) better packing
  have full (i : Fin 4) (j : ℕ) (hj : j+(![p,p,p,q] i)≤N) : T.v i ≤ g (j+(![p,p,p,q] i))-g j := by
    rw [vs]; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact gap 0 j hj
    · exact gap 0 j hj
    · exact gap 0 j hj
    · exact gap 2 j hj
  have half (i : Fin 4) (j : ℕ) (hj : j+(![hp,hp,hp,hq] i)≤N) : T.v i/2 ≤ g (j+(![hp,hp,hp,hq] i))-g j := by
    rw [vs]; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact gap 1 j hj
    · exact gap 1 j hj
    · exact gap 1 j hj
    · exact gap 3 j hj
  have pw : ∀ i : Fin 4, 0 < ![p,p,p,q] i := by intro i; fin_cases i <;> first | exact pos 0 | exact pos 2
  have ph : ∀ i : Fin 4, 0 < ![hp,hp,hp,hq] i := by intro i; fin_cases i <;> first | exact pos 1 | exact pos 3
  have shape : ∀ i, ((equalGuardCells N) i).1 ≤ 1 ∧ 2*N-1 ≤ ((equalGuardCells N) i).2 := by
    intro i; rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [equalGuardCells]
  have result := midpoint_knot_bound ![p,p,p,q] ![hp,hp,hp,hq] pw ph hN g mono zero (equalGuardCells N)
    shape dead T pat 6 (by norm_num)
    (fun i t ht he => by rcases left i t ht he with rfl | rfl <;> rfl)
    (fun i t ht he => by rcases right i t ht he with rfl | rfl <;> exact le_rfl) full half
  exact span.not_ge (len ▸ result)

theorem three_equal_extended_greatest (b d : ℝ) (hb : 0<b) (hd : 0<d)
    (ratio : d≤3*b/2 ∨ d=2*b ∨ (5*b/2≤d ∧ d≤3*b) ∨ 7*b/2≤d) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![b,b,b,d] ∧ S.L=L} ((3*b+d)/2) := by
  rw [show 3*b+d=b+b+b+d by ring]
  apply greatest_of_partition_bound b b b d hb hb hb hd
  intro S h hv
  have previous (known : d≤b ∨ d=2*b ∨ d=3*b ∨ 4*b≤d) : S.L ≤ (b+b+b+d)/2 := by
    let T := S.reindex (Equiv.swap 0 3)
    have vT : T.v=![d,b,b,b] := by
      funext i; fin_cases i <;> norm_num [T,Schedule.reindex,hv,Equiv.swap_apply_def]
    have upper := four_agents_three_equal T (h.reindex _) d b hd hb known
      (by simp [vT]) (by simp [vT]) (by simp [vT]) (by simp [vT])
    change S.L ≤ _ at upper
    linarith
  rcases le_total d b with le | bd
  · exact previous (Or.inl le)
  rcases ratio with near | twice | ⟨lo,hi⟩ | fast
  · have upper := equal_interval (depth := 8) 2 2 3 3 2 3 (by decide : 0<9) (by decide)
      (fun s live => roster_2223_dead s live.1 live.within) (by
        intro i j k l h
        have hk : k≤3 := by omega
        have hl : l≤3 := by omega
        interval_cases k <;> interval_cases l <;> omega)
      b d hb bd (by push_cast; linarith) (by push_cast; linarith) S h hv
    linarith
  · exact previous (Or.inr (Or.inl twice))
  · have upper := equal_interval 4 2 11 6 5 6 (by decide : 0<23) (by decide) equal_mid_44411_dead (by
        intro i j k l h
        have hk : k≤2 := by omega
        have hl : l≤3 := by omega
        interval_cases k <;> interval_cases l <;> omega)
      b d hb bd (by push_cast; linarith) (by push_cast; linarith) S h hv
    linarith
  · rcases le_total d (4*b) with le | le
    · have upper := equal_interval 2 1 7 4 7 8 (by decide : 0<13) (by decide) equal_mid_2227_dead (by
          intro i j k l h
          have hk : k≤1 := by omega
          have hl : l≤3 := by omega
          interval_cases k <;> interval_cases l <;> omega)
        b d hb bd (by push_cast; linarith) (by push_cast; linarith) S h hv
      linarith
    · exact previous (Or.inr (Or.inr (Or.inr le)))

end Patrolling
