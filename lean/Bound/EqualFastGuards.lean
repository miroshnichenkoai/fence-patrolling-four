import Bound.GuardPassageLimit

namespace Patrolling

theorem equal_fast_switch_greatest (a b d : ℝ) (ha : 0<a) (ab : a≤b) (bd : b≤d)
    (room : borderExcess b d≤a)
    (gap : (a+d)*borderExcess b d≤(d-a)^2) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![d,d,a,b] ∧ S.L=L} ((2*d+a+b)/2) := by
  have hb := ha.trans_le ab
  have hd := hb.trans_le bd
  have dd : borderExcess d d=0 := by simp [borderExcess]
  have F := edge_budget a d b d d ha hd hb hd hd (by rwa [dd,add_zero,min_eq_left (ab.trans bd)])
    (by rwa [dd,add_zero])
  have A := edge_budget a b d d d ha hb hd hd hd (by rw [dd,min_eq_left ab]; linarith)
    (by rw [dd]; nlinarith only [sq_nonneg (b-a)])
  rw [two_mul]
  apply greatest_of_partition_bound d d a b hd hd ha hb
  intro S h vS
  by_contra! better
  let T := S.reindex (Equiv.swap 2 3)
  have vt : T.v=![d,d,b,a] := by funext i; change S.v _= _; rw [vS]; fin_cases i <;> rfl
  have total : (∑ i,T.v i)/2<T.L := by rw [vt,Fin.sum_univ_four]; change (d+d+b+a)/2<S.L; linarith
  have U : (2*d+a+b)/2<T.L := by change _<S.L; linarith
  have cap (i) : T.v i≤d := by rw [vt]; fin_cases i <;> simp <;> linarith
  have univ : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  have cheap (i : Fin 4) (ne : i≠3) : pairBorderCost T.v d 3 i ≤ (2*d+a+b)/2 := by
    fin_cases i
    · convert F using 1 <;> norm_num [pairBorderCost,vt,univ,atlasHarmonic] <;> ring_nf
    · convert F using 1 <;> norm_num [pairBorderCost,vt,univ,atlasHarmonic] <;> ring_nf
    · convert A using 1 <;> norm_num [pairBorderCost,vt,univ,atlasHarmonic,max_eq_left ab,max_eq_right ab] <;> ring_nf
    · exact (ne rfl).elim
  obtain ⟨R,hr,vel,len,left,right⟩ := equal_guard_witnesses T (h.reindex _) d _ (by simp [vt]) total U cap cheap
  have vr := vel.trans vt
  have key := shared_guard_speed_bound R hr 3 2 0 1 (by decide)
    (by rw [Fin.sum_univ_four]; ring) (by simpa [vr] using hb) (by simpa [vr] using ab)
    (by simpa [vr] using bd) (by simpa [vr] using bd) 6 left right
  exact total.not_ge (by rwa [len,vel] at key)

set_option linter.unusedVariables false in
theorem equal_fast_passage_greatest (a b d : ℝ) (ha : 0<a) (ab : a≤b) (bd : b≤d)
    (guards : 2*b≤a+d) (room : borderExcess b d≤a)
    (gap : (a+d)*borderExcess b d≤(d-a)^2) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![d,d,a,b] ∧ S.L=L} ((2*d+a+b)/2) :=
  equal_fast_switch_greatest a b d ha ab bd room gap

private theorem slow_gap_when_doubled (a b d : ℝ) (ha : 0<a) (ab : a≤b) (bd : b≤d) (dbl : 2*a≤d) :
    (a+d)*borderExcess b d ≤ (d-a)^2 := by
  have hb := ha.trans_le ab
  have hd := hb.trans_le bd
  have eq : borderExcess b d*(b+d)=b*(d-b) := div_mul_cancel₀ _ (by linarith)
  have nonneg : 0≤borderExcess b d := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr bd)) (add_nonneg hb.le hd.le)
  by_cases lower : 2*b≤d
  · nlinarith only [eq,mul_nonneg (sub_nonneg.mpr ab) nonneg,
      mul_nonneg (sub_nonneg.mpr bd) (show 0≤d-2*b by linarith),
      mul_nonneg (sub_nonneg.mpr ab) (show 0≤2*d-a-b by linarith)]
  · have sixth : borderExcess b d≤d/6 := by
      apply (mul_le_mul_iff_left₀ (a:=b+d) (add_pos hb hd)).mp
      nlinarith only [eq,mul_nonneg (show 0≤2*b-d by linarith) (show 0≤3*b-d by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left sixth (add_nonneg ha.le hd.le),
      mul_nonneg (show 0≤d/2-a by linarith) (show 0≤3*d/2-a by linarith),
      mul_nonneg hd.le (show 0≤d-2*a by linarith)]

theorem equal_fast_threshold_greatest (a b d : ℝ) (ha : 0≤a) (ab : a≤b) (dbl : 2*a≤d) (guards : 2*b≤a+d) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![d,d,a,b] ∧ S.L=L} ((2*d+a+b)/2) := by
  rcases ha.eq_or_lt with zero | hp
  · have nn (i : Fin 4) : 0 ≤ (![d,d,a,b] : Fin 4 → ℝ) i := by fin_cases i <;> simp <;> linarith
    obtain ⟨T,pat,vel,len⟩ := partition_attains_nonnegative _ nn
    constructor
    · exact ⟨T,pat,vel,by rw [Fin.sum_univ_four] at len; change T.L=(d+d+a+b)/2 at len; linarith⟩
    · rintro l ⟨S,h,vs,rfl⟩
      have cap := four_agents_of_zero_speed S h 2 (by simpa [vs] using zero.symm)
      rw [vs,Fin.sum_univ_four] at cap; change S.L≤(d+d+a+b)/2 at cap; linarith
  replace ha := hp
  have hb := ha.trans_le ab
  have bd : b≤d := by linarith
  have hd := hb.trans_le bd
  by_cases room : borderExcess b d≤a
  · exact equal_fast_passage_greatest a b d ha ab bd guards room (slow_gap_when_doubled a b d ha ab bd dbl)
  have eq : borderExcess b d*(b+d)=b*(d-b) := div_mul_cancel₀ _ (by linarith)
  have small : a*(b+d)≤b*(d-b) := (mul_le_mul_of_nonneg_right (le_of_not_ge room) (add_nonneg hb.le hd.le)).trans_eq eq
  have bd' : b*(d-a)≤(d-b)*(a+d) := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr guards)]
  apply equal_fast_small_traverser_greatest a b d ha ab bd
  · unfold borderExcess
    rw [←mul_div_assoc,div_le_iff₀ (add_pos ha hd)]
    nlinarith only [mul_le_mul_of_nonneg_right small (sub_nonneg.mpr (ab.trans bd)),
      mul_le_mul_of_nonneg_right bd' (sub_nonneg.mpr bd)]
  · linarith only [excess_fifth hb hd,lt_of_not_ge room,hb,hd]

theorem four_agents_equal_fast_envelope (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (hv : S.v=![c,d,a,b]) (ha : 0≤a) (ab : a≤b) (cd : c≤d) :
    2*S.L ≤ a+b+2*max d (max (2*a) (2*b-a)) := by
  let D := max d (max (2*a) (2*b-a))
  let v : Fin 4 → ℝ := ![D,D,a,b]
  have larger (i) : S.v i ≤ v i := by rw [hv]; fin_cases i <;> simp [v,D,cd.trans (le_max_left d (max (2*a) (2*b-a)))]
  let T : Schedule 4 := { S with
    v := v
    speed := fun i s t => (S.speed i s t).trans (mul_le_mul_of_nonneg_right (larger i) (abs_nonneg _)) }
  have upper := (equal_fast_threshold_greatest a b D ha ab ((le_max_left ..).trans (le_max_right ..)) (by dsimp [D]; linarith only [(le_max_right (2*a) (2*b-a)).trans (le_max_right d (max (2*a) (2*b-a)))])).2
    (show T.L ∈ {l : ℝ | ∃ R : Schedule 4, Patrols R ∧ R.v=![D,D,a,b] ∧ R.L=l} from ⟨T,h,rfl,rfl⟩)
  change S.L≤(2*D+a+b)/2 at upper
  change 2*S.L≤a+b+2*D; linarith

theorem four_agents_fast_gap_bound (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (hv : S.v=![a,b,c,d]) (ab : a≤b) (cd : c≤d) (wide : max (2*a) (2*b-a)≤d) :
    S.L ≤ (a+b+c+d)/2+(d-c)/2 := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  let T := S.reindex σ
  have v : T.v=![c,d,a,b] := by funext i; change S.v (σ i)=_; rw [hv]; fin_cases i <;> rfl
  have cap := four_agents_equal_fast_envelope T (h.reindex σ) a b c d v (by simpa [hv] using S.v_nonneg 0) ab cd
  rw [max_eq_left wide] at cap
  change 2*S.L≤a+b+2*d at cap; linarith

theorem equal_fast_sorted_greatest (a b d : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) (dbl : 2*a ≤ d) (guards : 2*b ≤ a+d) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  have nn (i : Fin 4) : 0 ≤ (![a,b,d,d] : Fin 4 → ℝ) i := by fin_cases i <;> simp <;> linarith
  obtain ⟨T,pat,vel,len⟩ := partition_attains_nonnegative _ nn
  constructor
  · exact ⟨T,pat,vel,by rw [Fin.sum_univ_four] at len; change T.L=(a+b+d+d)/2 at len; linarith⟩
  · rintro l ⟨S,h,vs,rfl⟩
    linarith only [four_agents_fast_gap_bound S h a b d d vs ab le_rfl (max_le dbl (by linarith))]

end Patrolling
