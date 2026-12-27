import Bound.HarmonicRoster
import Bound.TwoWindowOwnership

namespace Patrolling

open Set

private theorem no_inner_switch (S : Schedule 4) (h : Patrols S)
    (a b c d t q : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (late : 10 ≤ t) (low : 2*b < q) (large : (a+b+c)/2 < q)
    (off : ∀ u, 6 ≤ u → S.pos 2 u≠0)
    (pin : ∀ u, |u-t| ≤ 3 → q < S.pos 3 u)
    (i j : Fin 4) (pair : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0))
    (s r : ℝ) (hs : |s-t| ≤ 2) (close : |s-r| ≤ 1) (one : S.pos 2 s=q) (two : S.pos i r=q) :
    False := by
  have cap : S.v i ≤ b ∧ S.v j ≤ b ∧ ∀ k : Fin 4,k=i ∨ k=j ∨ k=2 ∨ k=3 := by
    rw [v]; rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by simp [ab],by simp [ab],by decide⟩
  have only (u : ℝ) (near : |u-s| ≤ 1/2) : S.pos j u ≤ S.v j/2 := by
    obtain ⟨k,w,hw,z⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (u+1/2)
      (by linarith [(abs_le.mp near).1,(abs_le.mp hs).1])
    have uw : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
    have ws : |w-s| ≤ 1 := by linarith only [uw,near,abs_sub_le w u s,abs_sub_comm w u]
    have wt : |w-t| ≤ 3 := by linarith only [abs_sub_le w s t,ws,hs]
    have eq : S.pos j w=0 := by
      rcases cap.2.2 k with rfl | rfl | rfl | rfl
      · have wr : |w-r| ≤ 2 := by linarith only [ws,close,abs_sub_le w s r]
        have mv := (abs_le.mp ((S.speed k w r).trans (mul_le_mul_of_nonneg_left wr (S.v_nonneg k)))).1
        linarith [cap.1]
      · exact z
      · exact (off w (by linarith [(abs_le.mp wt).1]) z).elim
      · linarith [pin w wt]
    have mv := (abs_le.mp ((S.speed j u w).trans (mul_le_mul_of_nonneg_left uw (S.v_nonneg j)))).2
    linarith
  obtain ⟨p,pl,ph⟩ := exists_between (lt_min (show b/2 < q-c/2 by linarith)
    (show b/2 < q-3*b/2 by linarith))
  obtain ⟨k,u,hu,hit⟩ := h p ⟨by linarith,by linarith [ph.trans_le (min_le_left ..),(S.inside 2 s).2]⟩
    (s+1/2) (by linarith [(abs_le.mp hs).1])
  have us : |u-s| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  rcases cap.2.2 k with rfl | rfl | rfl | rfl
  · have ur : |u-r| ≤ 3/2 := by linarith only [us,close,abs_sub_le u s r]
    have mv := (abs_le.mp ((S.speed k u r).trans (mul_le_mul_of_nonneg_left ur (S.v_nonneg k)))).1
    linarith [ph.trans_le (min_le_right ..),cap.1]
  · linarith [only u us,cap.2.1]
  · have mv := (abs_le.mp ((S.speed 2 u s).trans (mul_le_mul_of_nonneg_left us (S.v_nonneg 2)))).1
    rw [show S.v 2=c by simp [v]] at mv
    linarith [ph.trans_le (min_le_left ..)]
  · linarith [pin u (by linarith only [abs_sub_le u s t,hs,us] : |u-t| ≤ 3),ph.trans_le (min_le_left ..)]

private theorem exclusive_inner_test (S : Schedule 4) (h : Patrols S)
    (a b c d t q : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (late : 10 ≤ t) (low : 2*b < q) (large : (a+b+c)/2 < q) (top : q < S.L)
    (off : ∀ u, 6 ≤ u → S.pos 2 u≠0)
    (pin : ∀ u, |u-t| ≤ 3 → q < S.pos 3 u)
    (both : S.pos 0 t ≤ b/2 ∧ S.pos 1 t ≤ b/2)
    (i : Fin 4) (u : ℝ) (near : |u-t| ≤ 2) (hit : S.pos i u=q) : i=2 := by
  have hx : q∈Icc 0 S.L := ⟨by linarith,top.le⟩
  obtain ⟨k,w,hw,atQ⟩ := h q hx (t+1/2) (by linarith)
  have wt : |w-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have seed : S.pos 2 w=q := by
    have mv (j : Fin 4) := (abs_le.mp ((S.speed j w t).trans
      (mul_le_mul_of_nonneg_left wt (S.v_nonneg j)))).2
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · linarith [mv 0,show S.v 0=a by simp [v],both.1]
    · linarith [mv 1,show S.v 1=b by simp [v],both.2]
    · exact atQ
    · linarith [pin w (by linarith)]
  by_contra ne
  have clash (j : Fin 4) (s r : ℝ) (diff : j≠2) (hs : |s-t| ≤ 2) (hr : |r-t| ≤ 2)
      (close : |s-r| ≤ 1) (one : S.pos 2 s=q) (two : S.pos j r=q) : False := by
    have no := no_inner_switch S h a b c d t q v an ab bc late low large off pin
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact no 0 1 (by decide) s r hs close one two
    · exact no 1 0 (by decide) s r hs close one two
    · exact diff rfl
    · linarith [pin r (by linarith)]
  rw [abs_le] at wt near
  rcases le_total w u with wu | uw
  · obtain ⟨s,r,j,diff,ws,sr,ru,gap,one,two,_⟩ := consecutive_between S h q hx 2 w u
      (by linarith) wu seed ⟨i,ne,hit⟩
    exact clash j s r diff (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩) one two
  · obtain ⟨j,r,s,diff,ur,rs,gap,sw,two,one,_⟩ := finite_arrival_between S (h.through w).closed
      q hx 2 i ne u w (by linarith) uw le_rfl hit seed
    exact clash j s r diff (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩) one two

theorem isolated_third_left_gap (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : (a+b+c+d)/2 < S.L) (long : 4*b < S.L) (space : 2*b+d/2 < S.L)
    (off : ∀ u, 6 ≤ u → S.pos 2 u≠0 ∧ S.pos 2 u≠S.L)
    (t : ℝ) (late : 10 ≤ t) : S.pos 0 t ≤ S.L/2 → S.pos 0 t≠S.pos 1 t := by
  intro one eq
  have two : S.pos 1 t ≤ S.L/2 := eq ▸ one
  obtain ⟨q,ql,qr⟩ := exists_between (max_lt (show 2*b < S.L-d/2 by linarith)
    (show (a+b+c)/2 < S.L-d/2 by linarith))
  have low := (le_max_left ..).trans_lt ql
  have large := (le_max_right ..).trans_lt ql
  have vb : S.v 1=b := by simp [v]
  have va : S.v 0=a := by simp [v]
  have vc : S.v 2=c := by simp [v]
  have vd : S.v 3=d := by simp [v]
  have hold (R : ℝ) (rn : 0 ≤ R) (range : R ≤ 3) (x : ℝ)
      (left : S.pos 0 t ≤ x ∧ S.pos 1 t ≤ x) (width : x+b*(R+1/2) < S.L)
      (u : ℝ) (near : |u-t| ≤ R) : q < S.pos 3 u := by
    obtain ⟨i,w,hw,hit⟩ := h S.L ⟨S.L_nonneg 0,le_rfl⟩ (u+1/2) (by linarith [(abs_le.mp near).1])
    have uw : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
    have wt : |w-t| ≤ R+1/2 := by linarith only [uw,near,abs_sub_le w u t,abs_sub_comm w u]
    have full : S.pos 3 w=S.L := by
      have mv (j : Fin 4) (limit : S.v j ≤ b) := (abs_le.mp ((S.speed j w t).trans
        (mul_le_mul limit wt (abs_nonneg _) (an.trans ab)))).2
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · linarith [mv 0 (va.le.trans ab),left.1]
      · linarith [mv 1 vb.le,left.2]
      · exact ((off w (by linarith [(abs_le.mp wt).1])).2 hit).elim
      · exact hit
    have m := (abs_le.mp ((S.speed 3 u w).trans (mul_le_mul_of_nonneg_left uw (S.v_nonneg 3)))).1
    linarith
  obtain ⟨i,w,hw,z⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (t+1/2) (by linarith)
  have wt : |w-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have first : S.pos 0 t ≤ b/2 ∨ S.pos 1 t ≤ b/2 := by
    have mv := (abs_le.mp ((S.speed i w t).trans (mul_le_mul_of_nonneg_left wt (S.v_nonneg i)))).1
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · left; linarith
    · right; linarith
    · exact ((off w (by linarith [hw.1])).1 z).elim
    · linarith [hold (1/2) (by norm_num) (by norm_num) (S.L/2) ⟨one,two⟩ (by linarith) w wt]
  have both : S.pos 0 t ≤ b/2 ∧ S.pos 1 t ≤ b/2 := by
    rcases first with l | r <;> constructor <;> linarith
  have pin := hold (3) (by norm_num) le_rfl (b/2) both (by linarith)
  obtain ⟨p,pl,ph⟩ := exists_between (show (a+b)/2 < q-c/2 by linarith)
  have rn := div_nonneg (S.v_nonneg 0) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (S.v_nonneg 1))
  apply (show (S.v 0+S.v 1)/2 < p-0 by linarith).not_ge
  apply exclusive_strip_horizon S (h.through (t+2)).closed 0 1 (by decide)
    (by linarith) t 0 p (by linarith) (by linarith) le_rfl (by linarith)
  intro j u short pos
  have near : |u-t| ≤ 3/2 := by linarith
  obtain ⟨k,r,hr,hit⟩ := h q ⟨by linarith,by linarith⟩ (u+1/2) (by linarith [(abs_le.mp near).1])
  have ur : |u-r| ≤ 1/2 := abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩
  have rt : |r-t| ≤ 2 := by linarith only [abs_sub_le r u t,abs_sub_comm r u,ur,near]
  have id := exclusive_inner_test S h a b c d t q v an ab bc late low large (by linarith)
    (fun s hs => (off s hs).1) pin both k r rt hit
  subst k
  have m := (abs_le.mp ((S.speed 2 u r).trans (mul_le_mul_of_nonneg_left ur (S.v_nonneg 2)))).1
  have upper := pos.2
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · linarith
  · linarith [pin u (by linarith)]

private theorem guards_force_cost (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : (a+b+c+d)/2 < S.L) (long : 4*b < S.L)
    (off : ∀ u, 6 ≤ u → S.pos 2 u≠0 ∧ S.pos 2 u≠S.L)
    (ord : ∀ t, 10 ≤ t → S.pos 0 t < S.pos 1 t) :
    S.L ≤ atlasCosts a b c d 5 := by
  have cap (i) : S.v i ≤ S.v 3 := by rw [v]; fin_cases i <;> simp <;> linarith
  have total : (∑ i,S.v i)=a+b+c+d := by rw [v,Fin.sum_univ_four]; rfl
  have bound := four_agents_bound S h
  rw [total] at bound
  let K := max (d/2) (2*atlasHarmonic c d)
  have dn : 0 < d := by linarith
  have kc : c ≤ K := by
    apply le_trans _ (le_max_right ..)
    unfold atlasHarmonic
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < c+d)]
    nlinarith only [mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr cd)]
  have kp : 3*b/2 < K := by linarith [show d/2 ≤ K from le_max_left ..]
  have aa : atlasHarmonic a d ≤ a := by linarith only [atlas_harmonic_tangent a d 1 an dn.le]
  have bb : atlasHarmonic b d ≤ b := by linarith only [atlas_harmonic_tangent b d 1 (an.trans ab) dn.le]
  have key := harmonic_roster_bound S h 0 1 2 3 (by decide) (by decide) (by decide) cap
    (by simpa [v] using dn) 10 (by norm_num) (by
      intro i t late z
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact Or.inl z
      · linarith [ord t late,(S.inside 0 t).1]
      · exact ((off t (by linarith)).1 z).elim
      · exact Or.inr z) (by
      intro i t late z
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · linarith [ord t late,(S.inside 1 t).2]
      · exact Or.inl z
      · exact ((off t (by linarith)).2 z).elim
      · exact Or.inr z) (by rwa [total]) K (by rw [v]; rfl)
  rw [v] at key
  change S.L ≤ max (atlasHarmonic a d) (11/4*a-K)+max (K+atlasHarmonic b d) (11/4*b) at key
  change S.L ≤ K+atlasHarmonic a d+atlasHarmonic b d
  simp only [max_def] at key
  split_ifs at key <;> linarith

theorem isolated_third_bound (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : (a+b+c+d)/2 < S.L) (long : 4*b < S.L) (space : 2*b+d/2 < S.L)
    (off : ∀ u, 6 ≤ u → S.pos 2 u≠0 ∧ S.pos 2 u≠S.L) :
    S.L ≤ atlasCosts a b c d 5 := by
  have rev (u) (hu : 6 ≤ u) : S.reflect.pos 2 u≠0 ∧ S.reflect.pos 2 u≠S.reflect.L := by
    change S.L-S.pos 2 u≠0 ∧ S.L-S.pos 2 u≠S.L
    obtain ⟨l,r⟩ := off u hu
    constructor <;> intro eq
    · exact r (by linarith)
    · exact l (by linarith)
  have diff (t : ℝ) (late : 10 ≤ t) : S.pos 0 t≠S.pos 1 t := by
    rcases le_total (S.pos 0 t) (S.L/2) with left | right
    · exact isolated_third_left_gap S h a b c d v an ab bc cd gain long space off t late left
    · intro eq
      apply isolated_third_left_gap S.reflect h.reflect a b c d v an ab bc cd gain long space rev t late
      · change S.L-S.pos 0 t ≤ S.L/2; linarith
      · change S.L-S.pos 0 t=S.L-S.pos 1 t; rw [eq]
  let D := fun t => S.pos 0 t-S.pos 1 t
  have cont : Continuous D := (S.continuous_pos 0).sub (S.continuous_pos 1)
  have avoid (t) (ht : 10 ≤ t) : D t≠0 := sub_ne_zero.mpr (diff t ht)
  rcases lt_or_gt_of_ne (avoid 10 le_rfl) with neg | pos
  · apply guards_force_cost S h a b c d v an ab bc cd gain long off
    intro t ht
    by_contra! no
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht cont.continuousOn ⟨neg.le,show 0 ≤ D t from sub_nonneg.mpr no⟩
    exact avoid u hu.1 eq
  · apply guards_force_cost S.reflect h.reflect a b c d v an ab bc cd gain long rev
    intro t ht
    change S.L-S.pos 0 t < S.L-S.pos 1 t
    by_contra! no
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' ht cont.continuousOn ⟨show D t ≤ 0 from sub_nonpos.mpr (by linarith),pos.le⟩
    exact avoid u hu.1 eq

theorem four_agents_third_cut (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    S.L ≤ max (max ((a+b+c+d)/2) (max (4*b) (2*b+d/2)))
      (max (atlasCosts a b c d 1) (max (atlasCosts a b c d 3) (atlasCosts a b c d 5))) := by
  by_contra! longer
  simp only [max_lt_iff] at longer
  obtain ⟨⟨gain,long,space⟩,e1,e3,e5⟩ := longer
  have an : 0 ≤ a := by simpa [v] using S.v_nonneg 0
  have cap (i) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  let U := max (atlasCosts a b c d 1) (max (atlasCosts a b c d 3) (atlasCosts a b c d 5))
  have cheap (i) (ne : i≠2) : pairBorderCost S.v d 2 i ≤ U := by
    rw [v]; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact (atlas_costs_eq a b c d ab bc cd 1).2.le.trans (le_max_left ..)
    · exact (atlas_costs_eq a b c d ab bc cd 3).2.le.trans ((le_max_left ..).trans (le_max_right ..))
    · exact (ne rfl).elim
    · exact (atlas_costs_eq a b c d ab bc cd 5).1.le.trans ((le_max_right ..).trans (le_max_right ..))
  apply e5.not_ge
  apply isolated_third_bound S h a b c d v an ab bc cd gain long space
  intro u late
  have low := clearance_from_cost S h 2 d U cap cheap u late
  have high := clearance_from_cost S.reflect h.reflect 2 d U cap cheap u late
  change S.L-max U ((∑ i,S.v i)/2) ≤ S.L-S.pos 2 u at high
  have total : (∑ i,S.v i)/2 < S.L := by rw [v,Fin.sum_univ_four]; exact gain
  have pos := sub_pos.mpr (max_lt (show U < S.L from max_lt e1 (max_lt e3 e5)) total)
  constructor <;> intro eq <;> linarith

end Patrolling
