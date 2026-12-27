import Bound.AtlasEdges
import Bound.OnePair
import Bound.OrderedPassage
import Bound.AllowedRoster
import Bound.SlowStar

namespace Patrolling

noncomputable def borderExcess (x W : ℝ) : ℝ := x*(W-x)/(x+W)

private theorem excess_id (x W : ℝ) (hx : 0<x) (hW : 0<W) :
    2*atlasHarmonic x W=x+borderExcess x W := by
  dsimp [atlasHarmonic,borderExcess]
  field_simp [show x+W≠0 by linarith]; ring

theorem edge_budget (x y z w W : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w) (hW : 0<W)
    (low : borderExcess z W + borderExcess w W ≤ min x y)
    (gap : (x+y)*(borderExcess z W+borderExcess w W) ≤ (y-x)^2) :
    max (max x y/2) (2*atlasHarmonic x y) + atlasHarmonic z W + atlasHarmonic w W ≤ (x+y+z+w)/2 := by
  have ez := excess_id z W hz hW
  have ew := excess_id w W hw hW
  have sum : 0<x+y := by linarith
  have edge : (x+y)*(2*atlasHarmonic x y)=2*x*y := by
    dsimp [atlasHarmonic]; field_simp [sum.ne']
  rcases le_total (max x y/2) (2*atlasHarmonic x y) with le | le
  · rw [max_eq_right le]
    apply le_of_mul_le_mul_left (a:=x+y) _ sum
    nlinarith only [gap,edge,congrArg (fun q : ℝ => (x+y)*q) ez,congrArg (fun q : ℝ => (x+y)*q) ew]
  · rw [max_eq_left le,max_def]
    split_ifs <;> linarith [low.trans (min_le_left x y),low.trans (min_le_right x y)]

theorem excess_le_self {x W : ℝ} (hx : 0<x) (hW : 0<W) : borderExcess x W ≤ x := by
  apply (div_le_iff₀ (by linarith : 0<x+W)).mpr
  nlinarith only [sq_nonneg x]

theorem shared_endpoint_witness_length (S : Schedule 4) (h : Patrols S) (f a b : Fin 4)
    (gain : (∑ i,S.v i)/2 < S.L) (N : ℝ) (hN : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos f t=0 ∨ S.pos a t=0)
    (right : ∀ i t, N ≤ t → S.pos i t=S.L → S.pos f t=S.L ∨ S.pos b t=S.L) :
    S.L ≤ (9/2)*S.v f := by
  have recurring (T : Schedule 4) (hp : Patrols T) (gt : (∑ i,T.v i)/2<T.L) (guard : Fin 4)
      (witness : ∀ i t, N ≤ t → T.pos i t=0 → T.pos f t=0 ∨ T.pos guard t=0) :
      0 ∈ T.recurrentPositions f := by
    intro M
    by_contra! no
    apply lemmaA_of' three_agents_all T hp gt (max N M) (hN.trans (le_max_left ..)) guard
    intro j t late hit
    exact (witness j t ((le_max_left ..).trans late) hit).resolve_left (no t ((le_max_right ..).trans late))
  have atZero := recurring S h gain a left
  have atFar := recurring S.reflect h.reflect gain b (by
    intro i t late hit
    change S.L-S.pos i t=0 at hit
    change S.L-S.pos f t=0 ∨ S.L-S.pos b t=0
    rcases right i t late (by linarith) with ef | eb
    · left; linarith
    · right; linarith)
  apply length_le_return_time S f (9/2) atZero
  · intro M
    obtain ⟨t,mt,hit⟩ := atFar M
    exact ⟨t,mt,by change S.L-S.pos f t=0 at hit; linarith⟩
  · refine ⟨N,?_⟩
    intro s late
    by_contra! no
    apply gain.not_ge
    apply two_endpoint_keepers_nine_halves S h a b s (hN.trans late)
    · intro T ht
      obtain ⟨i,t,win,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg f⟩ T (by linarith [ht.1])
      have inBlock : t ∈ Set.Ico s (s+9/2) := ⟨by linarith [ht.1,win.1],win.2.trans_le ht.2⟩
      exact ⟨t,win,(left i t (late.trans inBlock.1) hit).resolve_left (no t inBlock).1⟩
    · intro T ht
      obtain ⟨i,t,win,hit⟩ := h S.L ⟨S.L_nonneg f,le_rfl⟩ T (by linarith [ht.1])
      have inBlock : t ∈ Set.Ico s (s+9/2) := ⟨by linarith [ht.1,win.1],win.2.trans_le ht.2⟩
      exact ⟨t,win,(right i t (late.trans inBlock.1) hit).resolve_left (no t inBlock).2⟩

theorem equal_guard_witnesses (S : Schedule 4) (h : Patrols S) (W U : ℝ)
    (same : S.v 0=S.v 1) (gain : (∑ i,S.v i)/2<S.L) (better : U<S.L)
    (caps : ∀ i,S.v i≤W) (cost : ∀ i : Fin 4, i≠3 → pairBorderCost S.v W 3 i≤U) :
    ∃ T : Schedule 4, Patrols T ∧ T.v=S.v ∧ T.L=S.L ∧
      (∀ i t, 6≤t → T.pos i t=0 → T.pos 2 t=0 ∨ T.pos 0 t=0) ∧
      (∀ i t, 6≤t → T.pos i t=T.L → T.pos 2 t=T.L ∨ T.pos 1 t=T.L) := by
  let T := S.sort2 0 1 same
  have hp := h.sort2 (by decide : (0:Fin 4)≠1) same
  have total : (∑ i,T.v i)/2<T.L := gain
  have cap (i : Fin 4) : T.v i≤W := caps i
  have cheap (i : Fin 4) (diff : i≠3) : pairBorderCost T.v W 3 i≤U := cost i diff
  have no (R : Schedule 4) (hr : Patrols R) (size : R.L=T.L) (velR : R.v=T.v) (t : ℝ) (late : 6 ≤ t) :
      R.pos 3 t≠0 := by
    apply absent_of_no_outgoing R hr (by rwa [size,velR]) 3 6 (by norm_num) _ t late
    intro j diff
    rintro ⟨_,u,v,hu,uv,near,hit,done,_⟩
    have H := pair_border_bound R hr W (velR ▸ cap) 3 j diff.symm u v (by norm_num; exact hu)
      (abs_le.mpr ⟨by linarith,by linarith⟩) hit done
    rw [size,velR] at H
    exact (show U<T.L from better).not_ge (H.trans (cheap j diff))
  have ord (t : ℝ) : T.pos 0 t ≤ T.pos 1 t := by
    change min _ _ ≤ max _ _
    exact (min_le_left ..).trans (le_max_left ..)
  exact ⟨T,hp,rfl,rfl,(by
    intro i t late hit
    rcases ordered_left_cases T ord hit with l | center | bad
    · exact Or.inr l
    · exact Or.inl center
    · exact (no T hp rfl rfl t late bad).elim), (by
    intro i t late hit
    rcases ordered_right_cases T ord hit with r | center | bad
    · exact Or.inr r
    · exact Or.inl center
    · exact (no T.reflect hp.reflect rfl rfl t late (by change T.L-T.pos 3 t=0; rw [bad,sub_self])).elim)⟩

private theorem equal_fast_isolated (S : Schedule 4) (h : Patrols S) (a b d : ℝ) (ha : 0<a)
    (ab : a ≤ b) (bd : b ≤ d) (vel : S.v=![d,d,a,b]) (gain : (2*d+a+b)/2<S.L)
    (gap : (b+d)*borderExcess a d ≤ (d-b)^2) : S.L ≤ (9/2)*a := by
  have hb : 0<b := ha.trans_le ab
  have hd := hb.trans_le bd
  have dd : borderExcess d d=0 := by simp [borderExcess]
  have F := edge_budget b d a d d hb hd ha hd hd
    (by rw [min_eq_left bd,dd,add_zero]; exact (excess_le_self ha hd).trans ab) (by rwa [dd,add_zero])
  have A := edge_budget a b d d d ha hb hd hd hd (by rw [dd,min_eq_left ab]; linarith)
    (by rw [dd]; nlinarith only [sq_nonneg (b-a)])
  have cap (i : Fin 4) : S.v i ≤ d := by rw [vel]; fin_cases i <;> simp <;> linarith
  have total : (∑ i,S.v i)/2<S.L := by rw [vel,Fin.sum_univ_four]; change (d+d+a+b)/2<S.L; linarith
  have univ : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  have cheap (i : Fin 4) (ne : i≠3) : pairBorderCost S.v d 3 i ≤ (2*d+a+b)/2 := by
    fin_cases i
    · convert F using 1 <;> norm_num [pairBorderCost,vel,univ,atlasHarmonic] <;> ring_nf
    · convert F using 1 <;> norm_num [pairBorderCost,vel,univ,atlasHarmonic] <;> ring_nf
    · convert A using 1 <;> norm_num [pairBorderCost,vel,univ,atlasHarmonic,max_eq_left ab,max_eq_right ab] <;> ring_nf
    · exact (ne rfl).elim
  obtain ⟨T,hp,vt,len,left,right⟩ := equal_guard_witnesses S h d _ (by simp [vel]) total gain cap cheap
  have length := shared_endpoint_witness_length T hp 2 0 1 (by rwa [vt,len]) 6 (by norm_num) left right
  rwa [len,vt,vel] at length

theorem excess_fifth {x d : ℝ} (hx : 0<x) (hd : 0<d) : borderExcess x d ≤ d/5 := by
  apply (div_le_iff₀ (by linarith : 0<x+d)).mpr
  nlinarith only [sq_nonneg (5*x-2*d),sq_nonneg d]

theorem equal_fast_small_traverser_greatest (a b d : ℝ) (ha : 0<a) (ab : a ≤ b) (bd : b ≤ d)
    (gap : (b+d)*borderExcess a d ≤ (d-b)^2) (slow : 8*a ≤ 2*d+b) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![d,d,a,b] ∧ S.L=L} ((2*d+a+b)/2) := by
  rw [two_mul]
  apply greatest_of_partition_bound d d a b (ha.trans_le (ab.trans bd)) (ha.trans_le (ab.trans bd)) ha (ha.trans_le ab)
  intro S h hv
  by_contra! better
  have up := equal_fast_isolated S h a b d ha ab bd hv (by linarith) gap
  linarith

end Patrolling
