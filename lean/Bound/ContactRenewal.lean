import Bound.EndTrap

namespace Patrolling

open Set

noncomputable def renewalCost (b v z : ℝ) : ℝ :=
  max (stripEntryCost b v) ((5/2+z)*atlasHarmonic b v)

private theorem renewal_shift (a b v z : ℝ) (ap : 0 < a) (ab : a ≤ b) (bv : b ≤ v)
    (zn : 0 ≤ z) (zh : z ≤ 1/2) (delay : 2*(1-z)*a ≤ b) :
    let X := renewalCost b v z
    ∃ f, 0 ≤ f ∧ f ≤ 1/2+z ∧ v*(1/2+f) ≤ X ∧
      b*(2+z-f) ≤ X ∧ b/2+a*(2-f) ≤ X := by
  intro X
  have bp := ap.trans_le ab
  have vp := bp.trans_le bv
  have entry : stripEntryCost b v ≤ X := le_max_left ..
  have pay : (5/2+z)*atlasHarmonic b v ≤ X := le_max_right ..
  have vb : v/2 ≤ X := by
    unfold stripEntryCost at entry
    linarith only [entry,bp,(le_max_right b v),le_max_left (max b v/2) (2*atlasHarmonic b v)]
  have price : (5/2+z)*(b*v) ≤ X*(b+v) := by
    unfold atlasHarmonic at pay
    rw [←mul_div_assoc] at pay
    exact (div_le_iff₀ (add_pos bp vp)).mp pay
  have twice : b ≤ 2*atlasHarmonic b v := by
    unfold atlasHarmonic
    rw [←mul_div_assoc,le_div_iff₀ (add_pos bp vp)]
    linarith only [mul_nonneg bp.le (sub_nonneg.mpr bv)]
  have cover : 3*b/2 ≤ X := by
    unfold stripEntryCost at entry
    linarith only [entry,twice,le_max_right (max b v/2) (2*atlasHarmonic b v)]
  let f := min (1/2+z) (X/v-1/2)
  have low : 0 ≤ f := le_min (by linarith) (by
    linarith [(le_div_iff₀ vp).mpr (show 1/2*v ≤ X by linarith)])
  have high : f ≤ 1/2+z := min_le_left ..
  have hit : v*(1/2+f) ≤ X := by
    rw [mul_comm,←le_div_iff₀ vp]
    linarith only [show f ≤ X/v-1/2 from min_le_right ..]
  have slow : b*(2+z-f) ≤ X := by
    unfold f; rw [min_def]; split
    · linarith only [cover]
    apply le_of_mul_le_mul_right _ vp
    linarith only [price,congrArg (fun y : ℝ => b*y) (div_mul_cancel₀ X vp.ne')]
  refine ⟨f,low,high,hit,slow,?_⟩
  have room : (1/2-z)*b ≤ b-a := by
    linarith only [delay,mul_le_mul_of_nonneg_left ab zn]
  linarith only [slow,room,mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ 1-f by linarith)]

private theorem renewal_border (S : Schedule 4) (h : Patrols S)
    (a b d z e u : ℝ) (ap : 0 < a) (ab : a ≤ b) (va : S.v 0=a) (vb : S.v 1=b)
    (cap : ∀ i, S.v i ≤ d) (zn : 0 ≤ z) (zh : z ≤ 1/2) (delay : 2*(1-z)*a ≤ b)
    (ep : 0 < e) (late : 3 ≤ u) (joint : S.pos 0 u ≤ b/2+e ∧ S.pos 1 u ≤ b/2+e)
    (j k : Fin 4) (bv : b ≤ S.v j) (comp : ({0,1,j} : Finset (Fin 4))ᶜ={k})
    (w : ℝ) (visit : S.pos j w=0) (lo : u+1 ≤ w) (hi : w ≤ u+3/2)
    (fresh : u+1+z < w → (∃ t, w-1/2 ≤ t ∧ t ≤ u+1 ∧ S.pos 1 t=b/2+e) ∨
      ∃ s ∈ Icc (u+z) (u+1+z), S.pos 1 s=0) :
    S.L ≤ renewalCost b (S.v j) z+e+atlasHarmonic (S.v k) d := by
  let X := renewalCost b (S.v j) z
  obtain ⟨f,fn,fh,price,slow,first⟩ := renewal_shift a b (S.v j) z ap ab bv zn zh delay
  let r := w-f
  have ru : u ≤ r := by unfold r; linarith
  have ru' : |r-u|=r-u := abs_of_nonneg (sub_nonneg.mpr ru)
  have bp := ap.trans_le ab
  have xn : 0 ≤ X := (mul_nonneg (S.v_nonneg j) (show 0 ≤ 1/2+f by linarith)).trans price
  have seen (i t) : S.wmax i (r+1/2) ≤ S.pos i t+S.v i*(1/2+|r-t|) := by
    have mv := S.wmax_le_of_visit i (s₀:=t) rfl (r+1/2)
    rwa [add_sub_add_right_eq_sub] at mv
  have second : S.wmax 1 (r+1/2) ≤ X+e := by
    rcases le_or_gt w (u+1+z) with early|later
    · have h1 := seen 1 u
      rw [vb,ru'] at h1
      linarith only [h1,slow,joint.2,mul_le_mul_of_nonneg_left
        (show r ≤ u+1+z-f by unfold r; linarith) bp.le]
    have room : 3*b/2 ≤ X := by linarith only [slow,mul_le_mul_of_nonneg_left fh bp.le]
    rcases fresh later with ⟨t,wt,tu,edge⟩|⟨s,hs,zero⟩
    · have rt : |r-t| ≤ 1/2 := by unfold r; rw [abs_le]; constructor <;> linarith
      have h1 := seen 1 t
      rw [vb,edge] at h1
      linarith only [h1,room,mul_le_mul_of_nonneg_left rt bp.le]
    have rs : |r-s| ≤ 3/2+z-f := by
      unfold r; rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
    have h1 := seen 1 s
    rw [vb,zero] at h1
    linarith only [h1,slow,ep,mul_le_mul_of_nonneg_left rs bp.le]
  have bound := observed_window_border S h d cap {0,1,j} r (X+e)
    (by linarith) (by rw [comp]; norm_num; linarith) (by
      intro i mem
      rcases (show i=0 ∨ i=1 ∨ i=j by simpa using mem) with eq|eq|eq <;> subst i
      · have h0 := seen 0 u
        rw [va,ru'] at h0
        linarith only [h0,joint.1,first,mul_le_mul_of_nonneg_left
          (show r ≤ u+3/2-f by unfold r; linarith) ap.le]
      · exact second
      have hj := seen j w
      rw [visit,show |r-w|=f by unfold r; rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg fn]] at hj
      linarith only [hj,price,ep])
  rw [comp,Finset.sum_singleton] at bound
  exact bound

private theorem short_renewal (S : Schedule 4) (h : Patrols S)
    (a b z e N : ℝ) (ap : 0 < a) (ab : a ≤ b) (va : S.v 0=a) (vb : S.v 1=b)
    (zn : 0 ≤ z) (zh : z ≤ 1/2) (delay : 2*(1-z)*a ≤ b)
    (ep : 0 < e) (late : 3 ≤ N) (inside : b/2+e ≤ S.L)
    (joint : S.pos 0 N ≤ b/2 ∧ S.pos 1 N ≤ b/2)
    (exclude : ∀ u, N ≤ u → S.pos 0 u ≤ b/2+e ∧ S.pos 1 u ≤ b/2+e →
      ∀ j w, S.pos j w ≤ b/2+e → (|w-u| ≤ 1 ∨
        (S.pos j w=0 ∧ u+1 ≤ w ∧ w ≤ u+3/2 ∧
          (u+1+z < w → (∃ t, w-1/2 ≤ t ∧ t ≤ u+1 ∧ S.pos 1 t=b/2+e) ∨
            ∃ s ∈ Icc (u+z) (u+1+z), S.pos 1 s=0))) → j=0 ∨ j=1) :
    PrivateEnd S 0 1 N (b/2+e) := by
  intro i v lateV low
  let p := b/2+e
  let A := Icc N v ∩ {u | S.pos 0 u ≤ p ∧ S.pos 1 u ≤ p}
  have closed : IsClosed A := isClosed_Icc.inter
    ((isClosed_le (S.continuous_pos 0) continuous_const).inter
      (isClosed_le (S.continuous_pos 1) continuous_const))
  have mem : N∈A := ⟨⟨le_rfl,lateV⟩,by unfold p; exact ⟨by linarith [joint.1],by linarith [joint.2]⟩⟩
  have above : BddAbove A := ⟨v,fun _ hu => hu.1.2⟩
  let u := sSup A
  have hu : u∈A := closed.csSup_mem ⟨N,mem⟩ above
  have nu := hu.1.1
  have uv := hu.1.2
  have only := exclude u nu hu.2
  rcases le_or_gt v (u+1) with close|far
  · exact only i v low.le (Or.inl (abs_le.mpr ⟨by linarith,by linarith⟩))
  obtain ⟨j,t,ht,hit⟩ := h.visit_Ioc (x:=p) (T:=u+1) ⟨by unfold p; linarith,inside⟩ (by linarith)
  have ut : u < t := by linarith [ht.1]
  have who := only j t hit.le (Or.inl (abs_le.mpr ⟨by linarith,by linarith [ht.2]⟩))
  obtain ⟨k,w,hw,zero⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (t+1/2) (by linarith)
  have tw : |t-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
  have next : k=0 ∨ k=1 := by
    apply only k w (by linarith)
    rcases le_or_gt w (u+1) with early|later
    · exact Or.inl (abs_le.mpr ⟨by linarith [hw.1],by linarith⟩)
    right
    refine ⟨zero,later.le,by linarith [ht.2,hw.2],?_⟩
    intro gap
    rcases who with first|second
    · obtain ⟨l,s,hs,at0⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (u+1+z) (by linarith)
      have st : s ∈ Icc (u+z) (u+1+z) := ⟨by linarith [hs.1],hs.2.le⟩
      have ls : l=0 ∨ l=1 := by
        apply only l s (by linarith)
        rcases le_or_gt s (u+1) with close|outside
        · exact Or.inl (abs_le.mpr ⟨by linarith [hs.1],by linarith⟩)
        right
        exact ⟨at0,outside.le,by linarith [hs.2],fun gt => (gt.not_ge st.2).elim⟩
      rcases ls with left|right
      · rw [first] at hit
        rw [left] at at0
        have dt : |t-s| ≤ 1-z := abs_le.mpr ⟨by linarith [st.2,hw.2],by linarith [st.1,ht.2]⟩
        have mv := (abs_le.mp ((S.speed 0 t s).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg 0)))).2
        rw [hit,at0,va] at mv
        unfold p at mv
        linarith only [delay,ep,mv]
      exact Or.inr ⟨s,st,right ▸ at0⟩
    exact Or.inl ⟨t,by linarith [hw.2],ht.2,second ▸ hit⟩
  have mv := (abs_le.mp ((S.speed k t w).trans (mul_le_mul_of_nonneg_left tw (S.v_nonneg k)))).2
  have both : S.pos 0 t ≤ p ∧ S.pos 1 t ≤ p := by
    rcases who with rfl|rfl <;> rcases next with rfl|rfl <;>
      unfold p at * <;> constructor <;> linarith
  exact (ut.not_ge (le_csSup above (show t∈A from ⟨⟨by linarith,by linarith [ht.2]⟩,both⟩))).elim

theorem joint_renewal_bound (S : Schedule 4) (h : Patrols S)
    (a b c d N z : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (late : 3 ≤ N) (joint : S.pos 0 N ≤ b/2 ∧ S.pos 1 N ≤ b/2)
    (zn : 0 ≤ z) (zh : z ≤ 1/2) (delay : 2*(1-z)*a ≤ b) :
    S.L ≤ max ((a+b+c+d)/2)
      (max (renewalCost b c z+d/2) (renewalCost b d z+atlasHarmonic c d)) := by
  by_contra! extra
  simp only [max_lt_iff] at extra
  obtain ⟨gain,third,fast⟩ := extra
  have total : (∑ i,S.v i)/2 < S.L := by rw [v,Fin.sum_univ_four]; exact gain
  have ap : 0 < a := by
    simpa [v] using (show 0 < S.v 0 from (S.v_nonneg 0).lt_of_ne
      (fun z => total.not_ge (four_agents_of_zero_speed S h 0 z.symm)))
  have bp := ap.trans_le ab
  have dp := bp.trans_le (bc.trans cd)
  have cap (i : Fin 4) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  have slow : S.v 0 ≤ b ∧ S.v 1 ≤ b := by simp [v,ab]
  have va : S.v 0=a := by simp [v]
  have vb : S.v 1=b := by simp [v]
  obtain ⟨e,ep,small⟩ := exists_between (lt_min (show 0 < S.L-b/2 by linarith)
    (lt_min (show 0 < S.L-renewalCost b c z-d/2 by linarith)
      (show 0 < S.L-renewalCost b d z-atlasHarmonic c d by linarith)))
  simp only [lt_min_iff] at small
  have own : PrivateEnd S 0 1 N (b/2+e) := by
    apply short_renewal S h a b z e N ap ab va vb zn zh delay ep late (by linarith [small.1]) joint
    intro u nu low j w hit event
    have block (k : Fin 4) (bj : b ≤ S.v j) (comp : ({0,1,j} : Finset (Fin 4))ᶜ={k}) :
        S.L ≤ renewalCost b (S.v j) z+e+atlasHarmonic (S.v k) d := by
      rcases event with near|⟨zero,lo,hi,fresh⟩
      · have result := joint_strip_entry S h b d e bp ep cap 0 1 j k slow comp w u
          (late.trans nu) low near hit
        exact result.trans (add_le_add (add_le_add (le_max_left ..) le_rfl) le_rfl)
      exact renewal_border S h a b d z e u ap ab va vb cap zn zh delay ep
        (late.trans nu) low j k bj comp w zero lo hi fresh
    rcases fin4_cases j with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h2 := block 3 (by simpa [v] using bc) (by decide)
      rw [show S.v 2=c by simp [v],show S.v 3=d by simp [v]] at h2
      linarith only [h2,small.2.1,show atlasHarmonic d d ≤ d/2 from ratio_self d dp.le]
    have h3 := block 2 (by simpa [v] using bc.trans cd) (by decide)
    rw [show S.v 2=c by simp [v],show S.v 3=d by simp [v]] at h3
    linarith only [h3,small.2.2]
  apply total.not_ge
  apply one_private_end_partition S h 0 1 2 3 (by decide) N (b/2+e) (by linarith) own
    (by simpa [v] using ab) (by simp [v,ep])
  rw [v]
  change a*(b-a)/(a+b) ≤ min c d
  rw [min_eq_left cd]
  apply le_trans _ (ab.trans bc)
  apply (div_le_iff₀ (add_pos ap bp)).mpr
  nlinarith only [sq_nonneg a]

end Patrolling
