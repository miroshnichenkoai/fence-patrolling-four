import Bound.MedianCrossing

namespace Patrolling.Passage

open OrderedPairs

def Credit (a b c d i j k P q r : ℝ) : Prop :=
  let X := P-atlasHarmonic k d
  a*(1-q) ≤ X-P/2 ∧ j*(1-q) ≤ X ∧
  0 ≤ r ∧ r ≤ 5/14 ∧ r ≤ q ∧ j*(q-r) ≤ X-atlasHarmonic i d-j/2 ∧
  a*(1/2+r) ≤ P/2-atlasHarmonic i d ∧ (r ≤ 1/4 ∨ 12*b ≤ 7*P) ∧
  (k=b → 40*P < 61*c → r ≤ 1/5) ∧
  (c ≤ i → 5/2+r ≤ P/j + (P-(i+d)/4)/k)

private def Travel (a i j k d P : ℝ) : Prop :=
  let Z := 4*P*k+(4*P-i-d)*j-10*j*k
  let W := 2*a+i+k-2*d
  0 ≤ Z ∧ ((3*a+d-i-j)*j-a*W)*k ≤ a*Z ∧ (4*j-4*P+k+d-W)*k ≤ Z

private def Shift (a i j k d P : ℝ) : Prop :=
  let W := 2*a+i+k-2*d
  let V := 4*P-4*atlasHarmonic i d-4*atlasHarmonic k d-2*j
  7*((4*a-2*P+4*atlasHarmonic k d)*j-a*V) ≤ 10*a*j ∧
  a*(4*j-4*P+k+d-W) ≤ (j+k-d-a)*j

theorem midpoint_generators (a b c d : ℝ) :
    (0 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ 2*d ≤ 2*a+b+c ∧ 3*d+4*a ≤ 3*b+3*c) ↔
    ∃ r s t u : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧
      a=3*s+3*t+3*u ∧ b=r+4*s+7*t+4*u ∧
      c=r+4*s+7*t+10*u ∧ d=r+4*s+10*t+10*u := by
  constructor
  · rintro ⟨_,_,bc,cd,top,gap⟩
    refine ⟨b+c-d-4*a/3,(2*a+b+c-2*d)/6,(d-c)/3,(c-b)/6,
      by linarith,by linarith,by linarith,by linarith,?_,?_,?_,?_⟩ <;> ring
  · rintro ⟨r,s,t,u,rn,sn,tn,un,rfl,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 8000000 in
private theorem passage_travel (a b c d P : ℝ) (ap : 0 < a)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (range : 2*d ≤ 2*a+b+c)
    (gap : 3*d+4*a ≤ 3*b+3*c) (total : 2*P=a+b+c+d) :
    Travel a c b d d P ∧ Travel a c d b d P ∧ Travel a d b c d P ∧ Travel a d c b d P := by
  obtain ⟨r,s,t,u,rn,sn,tn,un,ha,hb,hc,hd⟩ :=
    (midpoint_generators a b c d).mp ⟨ap.le,ab,bc,cd,range,gap⟩
  rw [show P=(a+b+c+d)/2 by linarith,ha,hb,hc,hd]
  unfold Travel
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    rw [←sub_nonneg] <;> ring_nf <;> positivity

set_option maxHeartbeats 1500000 in
private theorem ordinary_shift (a i j k d P : ℝ) (ap : 0 < a)
    (ip : 0 ≤ i) (jp : 0 ≤ j) (kp : 0 ≤ k) (dp : 0 ≤ d)
    (sum : 2*P=a+i+j+k)
    (cap : 7*((3*a+d-i-j)*j-a*(2*a+i+k-2*d)) ≤ 10*a*j)
    (cost : a*(4*j-4*P+k+d-(2*a+i+k-2*d)) ≤ (j+k-d-a)*j) :
    Shift a i j k d P := by
  refine ⟨?_,cost⟩
  have hi := atlas_harmonic_tangent i d (1/2) ip dp
  have hk := atlas_harmonic_tangent k d (1/2) kp dp
  linarith only [cap,mul_le_mul_of_nonneg_left hi ap.le,mul_le_mul_of_nonneg_left hk ap.le,
    mul_le_mul_of_nonneg_left hk jp,congrArg (fun x : ℝ => x*j) sum,congrArg (fun x : ℝ => x*a) sum]

private theorem second_shift (a i j k d P : ℝ) (ap : 0 < a)
    (ip : 0 ≤ i) (jp : 0 ≤ j) (kp : 0 ≤ k) (dp : 0 ≤ d)
    (sum : 2*P=a+i+j+k)
    (cap : 7*((3*a+d-i-j)*j-a*(2*a+i+k-2*d-(7*i-5*d)/9)) ≤ 10*a*j)
    (cost : a*(4*j-4*P+k+d-(2*a+i+k-2*d)) ≤ (j+k-d-a)*j) :
    Shift a i j k d P := by
  refine ⟨?_,cost⟩
  have hi := atlas_harmonic_tangent i d (2/3) ip dp
  have hk := atlas_harmonic_tangent k d (1/2) kp dp
  linarith only [cap,mul_le_mul_of_nonneg_left hi ap.le,mul_le_mul_of_nonneg_left hk ap.le,
    mul_le_mul_of_nonneg_left hk jp,congrArg (fun x : ℝ => x*j) sum,congrArg (fun x : ℝ => x*a) sum]

set_option maxHeartbeats 5000000 in
private theorem passage_shift (a b c d P : ℝ) (ap : 0 < a)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (range : 2*d ≤ 2*a+b+c)
    (gap : 3*d+4*a ≤ 3*b+3*c) (total : 2*P=a+b+c+d) :
    Shift a b c d d P ∧ Shift a b d c d P ∧ Shift a c b d d P ∧
    Shift a c d b d P ∧ Shift a d b c d P ∧ Shift a d c b d P := by
  obtain ⟨r,s,t,u,rn,sn,tn,un,ha,hb,hc,hd⟩ :=
    (midpoint_generators a b c d).mp ⟨ap.le,ab,bc,cd,range,gap⟩
  have hp : P=(a+b+c+d)/2 := by linarith
  have bp := (ap.trans_le ab).le
  have cp := bp.trans bc
  have dp := cp.trans cd
  refine ⟨?bcd,?bdc,?cbd,?cdb,?dbc,?dcb⟩
  case' bcd => apply second_shift a b c d d P ap bp cp dp dp total
  case' bdc => apply second_shift a b d c d P ap bp dp cp dp (by linarith)
  case' cbd => apply ordinary_shift a c b d d P ap cp bp dp dp (by linarith)
  case' cdb => apply ordinary_shift a c d b d P ap cp dp bp dp (by linarith)
  case' dbc => apply ordinary_shift a d b c d P ap dp bp cp dp (by linarith)
  case' dcb => apply ordinary_shift a d c b d P ap dp cp bp dp (by linarith)
  all_goals rw [←sub_nonneg]; simp only [hp,ha,hb,hc,hd]; ring_nf; positivity

set_option maxHeartbeats 3000000 in
private theorem credit_of_travel (a b c d i j k P : ℝ)
    (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (bi : b ≤ i) (bj : b ≤ j) (bk : b ≤ k) (id' : i ≤ d) (jd : j ≤ d) (kd : k ≤ d)
    (range : 2*d ≤ 2*a+b+c) (gap : 3*d+4*a ≤ 3*b+3*c)
    (sum : 2*P=a+i+j+k) (total : 2*P=a+b+c+d) (top : i=d ∨ j=d ∨ k=d)
    (shift : Shift a i j k d P) (travel : c ≤ i → Travel a i j k d P) :
    ∃ q r, Credit a b c d i j k P q r := by
  have jp := ap.trans_le (ab.trans bj)
  have kp := ap.trans_le (ab.trans bk)
  have dp := jp.trans_le jd
  have leader : d ≤ 2*a+b := by linarith
  have hi : atlasHarmonic i d ≤ (i+d)/4 := by
    linarith only [atlas_harmonic_tangent i d (1/2) (by linarith) dp.le]
  have hk : atlasHarmonic k d ≤ (k+d)/4 := by
    linarith only [atlas_harmonic_tangent k d (1/2) kp.le dp.le]
  have price := balanced_share a i j k d P ap (by linarith) jp.le kp.le kd id' (by linarith)
    (by linarith) sum top
  have cost : 2*(a*j) ≤ (P-atlasHarmonic i d-atlasHarmonic k d)*(a+j) := by
    rw [←div_le_iff₀ (add_pos ap jp),mul_div_assoc]
    unfold atlasHarmonic at *
    linarith only [price]
  obtain ⟨radius,center⟩ := shift
  let W := 2*a+i+k-2*d
  let V := 4*P-4*atlasHarmonic i d-4*atlasHarmonic k d-2*j
  let Q := (4*a-2*P+4*atlasHarmonic k d)/(4*a)
  let J := (4*j-4*P+k+d)/(4*j)
  let q := max 0 (max Q J)
  let r := max 0 (q-V/(4*j))
  have wn : 0 ≤ W := by unfold W; linarith [range]
  have wv : W ≤ V := by unfold W V; linarith
  have qn : 0 ≤ q := le_max_left ..
  have pay := (div_le_iff₀ (by positivity : 0 < 4*a)).mp
    (show Q ≤ q from (le_max_left ..).trans (le_max_right ..))
  have reach := (div_le_iff₀ (by positivity : 0 < 4*j)).mp
    (show J ≤ q from (le_max_right ..).trans (le_max_right ..))
  have short : J ≤ 1/4 := by
    unfold J; rw [div_le_iff₀ (by positivity)]; linarith
  have vn := div_nonneg (wn.trans wv) (show 0 ≤ 4*j by linarith)
  have rq : r ≤ q := max_le qn (sub_le_self _ vn)
  have spare := (le_div_iff₀ (by positivity : 0 < 4*j)).mp
    (show q-r ≤ V/(4*j) from sub_le_comm.mp (le_max_right ..))
  have split : r = max 0 (max (Q-V/(4*j)) (J-V/(4*j))) := by
    unfold r q
    rw [←max_sub_sub_right,←max_sub_sub_right,←max_assoc,max_eq_left (by linarith : 0 ≥ 0-V/(4*j))]
  refine ⟨q,r,by linarith,by linarith,le_max_left ..,?_,rq,?_,?_,?_,?_⟩
  · rw [split]
    refine max_le (by norm_num) (max_le ?_ (by linarith))
    unfold Q V
    field_simp
    linarith only [radius]
  · unfold V at spare
    linarith
  · have bound : r ≤ (2*P-4*atlasHarmonic i d-2*a)/(4*a) := by
      rw [split]
      refine max_le (div_nonneg (by linarith) (by linarith)) (max_le ?_ ?_)
      · unfold Q V
        field_simp
        linarith only [cost]
      · apply le_trans (sub_le_sub_left (div_le_div_of_nonneg_right wv (by linarith : 0 ≤ 4*j)) J)
        apply le_trans _ (div_le_div_of_nonneg_right
          (show j+k-d-a ≤ 2*P-4*atlasHarmonic i d-2*a by linarith) (by linarith))
        unfold W J
        field_simp
        linarith only [center]
    linarith [(le_div_iff₀ (by positivity : 0 < 4*a)).mp bound]
  · rcases le_or_gt (12*b) (7*P) with low|high
    · exact Or.inr low
    left
    exact rq.trans (max_le (by norm_num) (max_le
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) short))
  constructor
  · intro eq long
    apply rq.trans
    have slow : 11*a ≤ 5*c := by linarith
    have hi : J ≤ 1/5 := by
      unfold J; rw [div_le_iff₀ (by positivity)]
      linarith [range]
    exact max_le (by norm_num) (max_le
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) hi)
  intro fast
  obtain ⟨one,two,three⟩ := travel fast
  rw [split,add_max,add_max]
  refine max_le ?_ (max_le ?_ ?_)
  · field_simp; linarith only [one]
  · apply le_trans (add_le_add_right
      (sub_le_sub (div_le_div_of_nonneg_right
        (show 4*a-2*P+4*atlasHarmonic k d ≤ 3*a+d-i-j by linarith) (by linarith : 0 ≤ 4*a))
        (div_le_div_of_nonneg_right wv (by linarith : 0 ≤ 4*j))) (5/2))
    unfold W
    field_simp
    linarith only [two]
  · apply le_trans (add_le_add_right
      (sub_le_sub_left (div_le_div_of_nonneg_right wv (by linarith : 0 ≤ 4*j)) J) (5/2))
    unfold W J
    field_simp
    linarith only [three]

set_option maxHeartbeats 1500000 in
theorem Rates.credit {S : Schedule 4} {a b c d : ℝ} (R : Rates S a b c d)
    (range : 2*d ≤ 2*a+b+c) (gap : 3*d+4*a ≤ 3*b+3*c) (i j k : Fin 4)
    (ni : i≠0) (nj : j≠0) (nk : k≠0) (all : ∀ l, l=0 ∨ l=i ∨ l=j ∨ l=k)
    (P : ℝ) (sum : 2*P=a+S.v i+S.v j+S.v k) :
    ∃ q r, Credit a b c d (S.v i) (S.v j) (S.v k) P q r := by
  have total : 2*P=a+b+c+d := by
    linarith only [sum,R.total,OrderedPairs.sum_four S.v 0 i j k all,R.bottom]
  have top : S.v i=d ∨ S.v j=d ∨ S.v k=d := by
    rcases all 3 with eq | eq | eq | eq
    · contradiction
    · exact Or.inl (eq ▸ R.last)
    · exact Or.inr (Or.inl (eq ▸ R.last))
    · exact Or.inr (Or.inr (eq ▸ R.last))
  apply credit_of_travel a b c d _ _ _ P R.pos R.ab R.bc R.cd (R.floor i ni) (R.floor j nj)
    (R.floor k nk) (R.top i) (R.top j) (R.top k) range gap sum total top
  · obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆⟩ := passage_shift a b c d P R.pos R.ab R.bc R.cd range gap total
    have choices : (i=1 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=3 ∧ k=2) ∨ (i=2 ∧ j=1 ∧ k=3) ∨
        (i=2 ∧ j=3 ∧ k=1) ∨ (i=3 ∧ j=1 ∧ k=2) ∨ (i=3 ∧ j=2 ∧ k=1) := by
      clear * - all
      have p := all 1; have q := all 2; have r := all 3
      omega
    rw [R.vel]
    rcases choices with h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
    · exact s₁
    · exact s₂
    · exact s₃
    · exact s₄
    · exact s₅
    · exact s₆
  intro ci
  have bj := R.floor j nj
  have bk := R.floor k nk
  obtain ⟨one,two,three,four⟩ := passage_travel a b c d P R.pos R.ab R.bc R.cd range gap total
  rcases top with high|high|high
  · have sides : (S.v j=b ∧ S.v k=c) ∨ (S.v j=c ∧ S.v k=b) := by
      have first : S.v 1=b := by simp [R.vel]
      rcases all 1 with eq|eq|eq|eq
      · contradiction
      · exact Or.inl ⟨by linarith [(show S.v i=b from eq ▸ first),R.bc],by linarith [(show S.v i=b from eq ▸ first),R.bc]⟩
      · exact Or.inl ⟨eq ▸ first,by linarith [(show S.v j=b from eq ▸ first)]⟩
      · exact Or.inr ⟨by linarith [(show S.v k=b from eq ▸ first)],eq ▸ first⟩
    rcases sides with ⟨l,r⟩|⟨l,r⟩ <;> rw [high,l,r]
    · exact three
    · exact four
  · rw [high,show S.v i=c by linarith,show S.v k=b by linarith]
    exact two
  · rw [high,show S.v i=c by linarith,show S.v j=b by linarith]
    exact one

end Patrolling.Passage
