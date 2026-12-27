import Bound.Compactness
import Bound.Confined

namespace Patrolling

open Set

theorem Schedule.exists_turning_block {k : ℕ} (A : Schedule k) (f : Fin k) (H e : ℝ) (he : 0 < e) :
    ∃ start : ℝ, ∀ s ∈ Icc 0 H, ∀ u ∈ Icc 0 H,
      |(A.shift start).pos f s - (A.shift start).pos f u| ≤ (H/2)*A.v f+e := by
  let R := sSup (range (A.pos f))
  have bdd : BddAbove (range (A.pos f)) := ⟨A.L,fun x ⟨t,ht⟩ => ht ▸ (A.inside f t).2⟩
  have upper (t : ℝ) : A.pos f t ≤ R := le_csSup bdd ⟨t,rfl⟩
  obtain ⟨x,⟨t,ht⟩,high⟩ := exists_lt_of_lt_csSup (range_nonempty (A.pos f)) (show R-e < R by linarith)
  subst x
  let C := A.shift (t-H/2)
  have cap (u : ℝ) (hu : u ∈ Icc 0 H) : C.pos f u ∈ Icc (R-e-(H/2)*A.v f) R := by
    have d : |t-(u+(t-H/2))| ≤ H/2 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have dist := (A.speed f t (u+(t-H/2))).trans (mul_le_mul_of_nonneg_left d (A.v_nonneg f))
    exact ⟨by change _ ≤ A.pos f (u+(t-H/2)); linarith only [high,dist,le_abs_self (A.pos f t-A.pos f (u+(t-H/2)))],upper _⟩
  refine ⟨t-H/2,fun s hs u hu => ?_⟩
  exact abs_le.mpr ⟨by linarith [(cap s hs).1,(cap u hu).2],by linarith [(cap s hs).2,(cap u hu).1]⟩

theorem turning_omit_bound {k : ℕ} (S : Schedule (k+1)) (h : Patrols S)
    (f : Fin (k+1)) (H B : ℝ) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (small : ∀ T : Schedule k, PatrolsThrough T H → T.v = (fun j => S.v (f.succAbove j)) → 2*T.L ≤ B) :
    2*S.L ≤ B+H*S.v f := by
  obtain ⟨A,hL,hv,hA⟩ := exists_patrol_all_times S h
  by_contra! greater
  let e := (2*S.L-B-H*S.v f)/8
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨start,cap⟩ := A.exists_turning_block f H e he
  let C := A.shift start
  have room : B/2+e < C.L-((H/2)*A.v f+e) := by
    change _ < A.L-_
    rw [hL,hv]
    dsimp [e]; linarith
  obtain ⟨T,ht,hvT,hlen,_⟩ := contract_span_through C ((hA.shift start).patrols.through H) f hH
    ((H/2)*A.v f+e) (B/2+e) (by linarith) room cap
  have eql : T.v = (fun j => S.v (f.succAbove j)) := by
    change T.v = (fun j => A.v (f.succAbove j)) at hvT
    rwa [hv] at hvT
  linarith [small T ht eql]

end Patrolling
