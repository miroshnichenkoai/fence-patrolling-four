import Bound.PairedSpeedBounds
import Bound.Partition
import Bound.OrderedPairs.OnePrivateEnd
import Bound.ObservedBorder
import Bound.TimeReverse

namespace Patrolling

open Set

noncomputable def endTrapCost (b c : ℝ) : ℝ :=
  max ((b+c)/2) (3*atlasHarmonic b c)

private theorem trap_center (b c u t y : ℝ) (bp : 0 < b) (bc : b ≤ c)
    (event : (|t-u| ≤ 1 ∧ y=b/2) ∨ (|t-u| ≤ 3/2 ∧ y=0)) :
    ∃ r : ℝ, u-3/2 ≤ r ∧ b+b*|r-u| ≤ endTrapCost b c ∧
      y+c*(1/2+|r-t|) ≤ endTrapCost b c := by
  let X := endTrapCost b c
  have cp := bp.trans_le bc
  have half : (b+c)/2 ≤ X := le_max_left ..
  have pay : 3*(b*c) ≤ X*(b+c) := by
    have low : 3*atlasHarmonic b c ≤ X := le_max_right ..
    unfold atlasHarmonic at low
    rw [← mul_div_assoc] at low
    exact (div_le_iff₀ (add_pos bp cp)).mp low
  let p := (X-b)/b
  let q := (X-y-c/2)/c
  have pn : 0 ≤ p := div_nonneg (by linarith) bp.le
  have qn : 0 ≤ q := div_nonneg (by rcases event with e | e <;> linarith [e.2]) cp.le
  have pval : p*b=X-b := div_mul_cancel₀ _ bp.ne'
  have qval : q*c=X-y-c/2 := div_mul_cancel₀ _ cp.ne'
  have span : 3/2 ≤ p+q+y/c := by
    apply (mul_le_mul_iff_left₀ (mul_pos bp cp)).mp
    linarith only [pay,congrArg (fun z : ℝ => z*c) pval,congrArg (fun z : ℝ => z*b) qval,
      congrArg (fun z : ℝ => z*b) (div_mul_cancel₀ y cp.ne')]
  have time : |t-u| ≤ 3/2 ∧ |t-u| ≤ p+q := by
    rcases event with ⟨near,rfl⟩ | ⟨near,rfl⟩
    · have h : b/2/c ≤ 1/2 := (div_le_iff₀ cp).mpr (by linarith)
      constructor <;> linarith
    · rw [zero_div] at span; exact ⟨near,by linarith⟩
  let r := max (u-3/2) (max (u-p) (t-q))
  have both : |r-u| ≤ p ∧ |r-t| ≤ q := by
    obtain ⟨hu,ht⟩ := time
    rw [abs_le] at hu ht
    dsimp [r]; simp only [abs_le,max_def]
    split_ifs <;> constructor <;> constructor <;> linarith
  refine ⟨r,le_max_left ..,?_,?_⟩
  · change _ ≤ X
    linarith only [pval,mul_le_mul_of_nonneg_left both.1 bp.le]
  · change _ ≤ X
    linarith only [qval,mul_le_mul_of_nonneg_left both.2 cp.le]

private theorem joint_border (S : Schedule 4) (h : Patrols S)
    (b W e : ℝ) (bp : 0 < b) (ep : 0 < e) (cap : ∀ i,S.v i ≤ W)
    (l m j k : Fin 4) (slow : S.v l ≤ b ∧ S.v m ≤ b) (comp : ({l,m,j} : Finset (Fin 4))ᶜ={k})
    (t u : ℝ) (late : 3 ≤ u) (joint : S.pos l u ≤ b/2+e ∧ S.pos m u ≤ b/2+e)
    (r y X : ℝ) (hit : S.pos j t ≤ y+e) (rl : u-3/2 ≤ r)
    (low : b+b*|r-u| ≤ X) (other : y+S.v j*(1/2+|r-t|) ≤ X) :
    S.L ≤ X+e+atlasHarmonic (S.v k) W := by
  have slow_bound (i : Fin 4) (ib : S.v i ≤ b) (pos : S.pos i u ≤ b/2+e) :
      S.wmax i (r+1/2) ≤ X+e := by
    have mv := S.wmax_le_of_visit i (s₀:=u) rfl (r+1/2)
    rw [add_sub_add_right_eq_sub] at mv
    linarith only [low,pos,mv,mul_le_mul_of_nonneg_right ib (show 0 ≤ 1/2+|r-u| by positivity)]
  have wn := S.wmax_le_of_visit j (s₀:=t) rfl (r+1/2)
  rw [add_sub_add_right_eq_sub] at wn
  have res := observed_window_border S h W cap {l,m,j} r (X+e)
    (by linarith [mul_nonneg bp.le (abs_nonneg (r-u))]) (by rw [comp]; norm_num; linarith) (by
      intro i hi
      rcases (show i=l ∨ i=m ∨ i=j by simpa using hi) with eq | eq | eq <;> subst i
      · exact slow_bound l slow.1 joint.1
      · exact slow_bound m slow.2 joint.2
      · linarith only [wn,hit,other])
  rw [comp,Finset.sum_singleton] at res
  exact res

noncomputable def stripEntryCost (b c : ℝ) : ℝ :=
  b/2+max (max b c/2) (2*atlasHarmonic b c)

theorem joint_strip_entry (S : Schedule 4) (h : Patrols S)
    (b W e : ℝ) (bp : 0 < b) (ep : 0 < e) (cap : ∀ i,S.v i ≤ W)
    (l m j k : Fin 4) (slow : S.v l ≤ b ∧ S.v m ≤ b) (comp : ({l,m,j} : Finset (Fin 4))ᶜ={k})
    (t u : ℝ) (late : 3 ≤ u) (joint : S.pos l u ≤ b/2+e ∧ S.pos m u ≤ b/2+e)
    (near : |t-u| ≤ 1) (hit : S.pos j t ≤ b/2+e) :
    S.L ≤ stripEntryCost b (S.v j)+e+atlasHarmonic (S.v k) W := by
  obtain ⟨r,ru,_,one,two⟩ := pair_visit_center bp.le (S.v_nonneg j) (show |u-t| ≤ 1 by rwa [abs_sub_comm])
  rw [show 2*b*S.v j/(b+S.v j)=2*atlasHarmonic b (S.v j) by unfold atlasHarmonic; ring] at one two
  exact joint_border S h b W e bp ep cap l m j k slow comp t u late joint r (b/2) _ hit
    (by linarith [(abs_le.mp ru).1]) (by unfold stripEntryCost; linarith only [one])
    (by unfold stripEntryCost; linarith only [two])

private theorem trap_observation (S : Schedule 4) (h : Patrols S)
    (b W e : ℝ) (bp : 0 < b) (ep : 0 < e) (cap : ∀ i,S.v i ≤ W)
    (slow : S.v 0 ≤ b ∧ S.v 1 ≤ b) (j k : Fin 4)
    (comp : ({0,1,j} : Finset (Fin 4))ᶜ={k}) (bj : b ≤ S.v j)
    (t u : ℝ) (late : 3 ≤ u)
    (joint : S.pos 0 u ≤ b/2+e ∧ S.pos 1 u ≤ b/2+e)
    (event : (|t-u| ≤ 1 ∧ S.pos j t ≤ b/2+e) ∨ (|t-u| ≤ 3/2 ∧ S.pos j t=0)) :
    S.L ≤ endTrapCost b (S.v j)+e+atlasHarmonic (S.v k) W := by
  obtain ⟨y,hit,times⟩ : ∃ y : ℝ, S.pos j t ≤ y+e ∧
      ((|t-u| ≤ 1 ∧ y=b/2) ∨ (|t-u| ≤ 3/2 ∧ y=0)) := by
    rcases event with ⟨gap,atT⟩ | ⟨gap,atT⟩
    · exact ⟨b/2,atT,Or.inl ⟨gap,rfl⟩⟩
    · exact ⟨0,by linarith,Or.inr ⟨gap,rfl⟩⟩
  obtain ⟨r,rl,low,other⟩ := trap_center b (S.v j) u t y bp bj times
  exact joint_border S h b W e bp ep cap 0 1 j k slow comp t u late joint r y _ hit rl low other

private theorem persistent_contact (S : Schedule 4) (h : Patrols S)
    (b p N : ℝ) (nn : 3 ≤ N) (bp : 0 < b) (room : b/2 < p) (inside : p ≤ S.L)
    (slow : S.v 0 ≤ b ∧ S.v 1 ≤ b)
    (start : S.pos 0 N ≤ p ∧ S.pos 1 N ≤ p)
    (renew : ∀ u, N ≤ u → S.pos 0 u ≤ p ∧ S.pos 1 u ≤ p →
      ∀ j t, (|t-u| ≤ 1 ∧ S.pos j t ≤ p) ∨ (|t-u| ≤ 3/2 ∧ S.pos j t=0) → j=0 ∨ j=1) :
    PrivateEnd S 0 1 N p := by
  intro i v late low
  let A := Icc N v ∩ {u | S.pos 0 u ≤ p ∧ S.pos 1 u ≤ p}
  have closed : IsClosed A := isClosed_Icc.inter
    ((isClosed_le (S.continuous_pos 0) continuous_const).inter
      (isClosed_le (S.continuous_pos 1) continuous_const))
  have mem : N∈A := ⟨⟨le_rfl,late⟩,start⟩
  have above : BddAbove A := ⟨v,fun _ hu => hu.1.2⟩
  let u := sSup A
  have hu : u∈A := closed.csSup_mem ⟨N,mem⟩ above
  have nu := hu.1.1
  have uv := hu.1.2
  have only := renew u nu hu.2
  rcases le_or_gt v (u+1) with close | far
  · exact only i v (Or.inl ⟨abs_le.mpr ⟨by linarith,by linarith⟩,low.le⟩)
  obtain ⟨j,t,ht,hit⟩ := h.visit_Ioc (x:=p) (T:=u+1) ⟨by linarith,inside⟩ (by linarith)
  have ut : u < t := by linarith [ht.1]
  have tu : |t-u| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [ht.2]⟩
  have who := only j t (Or.inl ⟨tu,hit.le⟩)
  obtain ⟨k,w,hw,zero⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (t+1/2) (by linarith)
  have tw : |t-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
  have wu : |w-u| ≤ 3/2 := by linarith only [abs_sub_le w t u,tu,tw,abs_sub_comm w t]
  have next := only k w (Or.inr ⟨wu,zero⟩)
  have mv := (abs_le.mp ((S.speed k t w).trans (mul_le_mul_of_nonneg_left tw (S.v_nonneg k)))).2
  have both : S.pos 0 t ≤ p ∧ S.pos 1 t ≤ p := by
    rcases who with rfl | rfl <;> rcases next with rfl | rfl <;>
      constructor <;> linarith [slow.1,slow.2]
  exact (ut.not_ge (le_csSup above (show t∈A from ⟨⟨by linarith,by linarith [ht.2]⟩,both⟩))).elim

private theorem short_bridge (S : Schedule 4) (h : Patrols S) (u : ℝ) (late : 3 ≤ u)
    (miss : ∀ t, |t-u| ≤ 1 → S.pos 3 t≠0)
    (off : ∀ t, |t-u| ≤ 3/2 → S.pos 2 t≠0)
    (apart : ∀ i, i=0 ∨ i=1 → ∀ s t, u-2 ≤ s → u-2 ≤ t → |s-t| ≤ 1 →
      S.pos i s=0 → S.pos 3 t≠0) (t : ℝ) (near : |t-u| ≤ 3/2) : S.pos 3 t≠0 := by
  intro hit
  have far : 1 < |t-u| := lt_of_not_ge (fun le => miss t le hit)
  obtain ⟨l,r⟩ := abs_le.mp near
  have clash (i : Fin 4) (s z : ℝ) (low : u-3/2 ≤ s) (high : s ≤ u+3/2)
      (sz : |s-z| ≤ 1) (zl : u-2 ≤ z) (one : S.pos i s=0) (two : S.pos 3 z=0)
      (other : i=3 → False) : False := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact apart 0 (Or.inl rfl) s z (by linarith) zl sz one two
    · exact apart 1 (Or.inr rfl) s z (by linarith) zl sz one two
    · exact off s (abs_le.mpr ⟨by linarith,by linarith⟩) one
    · exact other rfl
  rcases lt_abs.mp far with later | earlier
  · obtain ⟨z,hz,zero,first⟩ := S.first_visit 3 0 u t ⟨t,⟨by linarith,le_rfl⟩,hit⟩
    have big : u+1 < z := by
      by_contra! no
      exact miss z (abs_le.mpr ⟨by linarith [hz.1],by linarith⟩) zero
    obtain ⟨i,s,hs,eq⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ z (by linarith)
    exact clash i s z (by linarith [hs.1]) (by linarith [hs.2,hz.2])
      (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) (by linarith) eq zero
      (fun same => hs.2.not_ge (first s ⟨by linarith [hs.1],by linarith [hs.2,hz.2]⟩ (same ▸ eq)))
  · obtain ⟨z,hz,zero,last⟩ := S.last_visit 3 0 t u ⟨t,⟨le_rfl,by linarith⟩,hit⟩
    have big : z < u-1 := by
      by_contra! no
      exact miss z (abs_le.mpr ⟨by linarith,by linarith [hz.2]⟩) zero
    obtain ⟨i,s,hs,eq⟩ := h.visit_Ioc (x:=0) (T:=z+1) ⟨le_rfl,S.L_nonneg 0⟩ (by linarith [hz.1])
    exact clash i s z (by linarith [hs.1,hz.1]) (by linarith [hs.2])
      (abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) (by linarith [hz.1]) eq zero
      (fun same => by linarith [hs.1,last s ⟨by linarith [hs.1,hz.1],by linarith [hs.2]⟩ (same ▸ eq)])

theorem end_trap_alternative (S : Schedule 4) (h : Patrols S)
    (a b c d N : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (late : 3 ≤ N) (joint : S.pos 0 N ≤ b/2 ∧ S.pos 1 N ≤ b/2)
    (gain : (a+b+c+d)/2 < S.L) (third : endTrapCost b c+d/2 < S.L)
    (X : ℝ) (fast : X+atlasHarmonic c d < S.L)
    (options : X=endTrapCost b d ∨ (X=stripEntryCost b d ∧
      ∀ i, i=0 ∨ i=1 → ∀ s t, N-2 ≤ s → N-2 ≤ t → |s-t| ≤ 1 →
        S.pos i s=0 → S.pos 3 t≠0)) : False := by
  have total : (∑ i,S.v i)/2 < S.L := by rw [v,Fin.sum_univ_four]; exact gain
  have ap : 0 < a := by
    simpa [v] using (show 0 < S.v 0 from (S.v_nonneg 0).lt_of_ne
      (fun z => total.not_ge (four_agents_of_zero_speed S h 0 z.symm)))
  have bp := ap.trans_le ab
  have dp := bp.trans_le (bc.trans cd)
  have cap (i) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  have slow : S.v 0 ≤ b ∧ S.v 1 ≤ b := by simp [v,ab]
  obtain ⟨e,ep,small⟩ := exists_between (lt_min (show 0 < S.L-b/2 by linarith)
    (lt_min (show 0 < S.L-endTrapCost b c-d/2 by linarith)
      (show 0 < S.L-X-atlasHarmonic c d by linarith)))
  simp only [lt_min_iff] at small
  have own : PrivateEnd S 0 1 N (b/2+e) := by
    apply persistent_contact S h b _ N late bp (by linarith) (by linarith [small.1]) slow
      ⟨by linarith [joint.1],by linarith [joint.2]⟩
    intro u nu low j t event
    have block (w : ℝ) (z : (|w-u| ≤ 1 ∧ S.pos 2 w ≤ b/2+e) ∨ (|w-u| ≤ 3/2 ∧ S.pos 2 w=0)) :
        False := by
      have cost := trap_observation S h b d e bp ep cap slow 2 3 (by decide)
        (by simpa [v] using bc) w u (late.trans nu) low z
      rw [show S.v 2=c by simp [v],show S.v 3=d by simp [v]] at cost
      linarith [small.2.1,show atlasHarmonic d d ≤ d/2 from ratio_self d dp.le]
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (block t event).elim
    · rcases options with rfl | ⟨rfl,apart⟩
      · have cost := trap_observation S h b d e bp ep cap slow 3 2 (by decide)
          (by simpa [v] using bc.trans cd) t u (late.trans nu) low event
        rw [show S.v 2=c by simp [v],show S.v 3=d by simp [v]] at cost
        linarith [small.2.2]
      · have far (w : ℝ) (dw : |w-u| ≤ 1) (reach : S.pos 3 w ≤ b/2+e) : False := by
          have cost := joint_strip_entry S h b d e bp ep cap 0 1 3 2 slow (by decide)
            w u (late.trans nu) low dw reach
          rw [show S.v 2=c by simp [v],show S.v 3=d by simp [v]] at cost
          linarith [small.2.2]
        rcases event with ⟨dt,eq⟩ | ⟨dt,eq⟩
        · exact (far t dt eq).elim
        · exact (short_bridge S h u (late.trans nu) (fun w dw z => far w dw (by linarith))
            (fun w dw z => block w (Or.inr ⟨dw,z⟩))
            (fun i slow s t hs ht => apart i slow s t (by linarith) (by linarith)) t dt eq).elim
  apply total.not_ge
  apply one_private_end_partition S h 0 1 2 3 (by decide) N (b/2+e) (by linarith) own
    (by simpa [v] using ab) (by simp [v,ep])
  rw [v]
  change a*(b-a)/(a+b) ≤ min c d
  rw [min_eq_left cd]
  apply le_trans _ (ab.trans bc)
  apply (div_le_iff₀ (add_pos ap bp)).mpr
  nlinarith only [sq_nonneg a]

theorem end_trap_bound (S : Schedule 4) (h : Patrols S)
    (a b c d N : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (late : 3 ≤ N) (joint : S.pos 0 N ≤ b/2 ∧ S.pos 1 N ≤ b/2) :
    S.L ≤ max ((a+b+c+d)/2)
      (max (endTrapCost b c+d/2) (endTrapCost b d+atlasHarmonic c d)) := by
  by_contra! extra
  simp only [max_lt_iff] at extra
  obtain ⟨gain,third,fast⟩ := extra
  exact end_trap_alternative S h a b c d N v ab bc cd late joint gain third _ fast (Or.inl rfl)

theorem slow_exchange_limit (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (s t : ℝ) (ls : 3 ≤ s) (lt : 3 ≤ t) (near : |s-t| ≤ 1)
    (one : S.pos 0 s=0) (two : S.pos 1 t=0) :
    S.L ≤ max ((a+b+c+d)/2)
      (max (endTrapCost b c+d/2) (endTrapCost b d+atlasHarmonic c d)) := by
  let r := (s+t)/2
  have limits : |r-s| ≤ 1/2 ∧ |r-t| ≤ 1/2 := by
    obtain ⟨l,u⟩ := abs_le.mp near
    dsimp [r]; constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  have x := (abs_le.mp ((S.speed 0 r s).trans (mul_le_mul_of_nonneg_left limits.1 (S.v_nonneg 0)))).2
  have y := (abs_le.mp ((S.speed 1 r t).trans (mul_le_mul_of_nonneg_left limits.2 (S.v_nonneg 1)))).2
  rw [one,show S.v 0=a by simp [v]] at x
  rw [two,show S.v 1=b by simp [v]] at y
  exact end_trap_bound S h a b c d r v ab bc cd (by dsimp [r]; linarith) ⟨by linarith,by linarith⟩

end Patrolling
