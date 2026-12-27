import Bound.GuardedMidpoint
import Bound.PassageHandoff

namespace Patrolling.Passage

open OrderedPairs Set

variable {S : Schedule 4} {a b c d : ℝ}

private theorem Rates.race (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (gain : (∑ i,S.v i)/2 < S.L)
    (j l r : Fin 4) (all : ∀ i, i=0 ∨ i=j ∨ i=l ∨ i=r) (nj : j≠0)
    (T p q u v : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T = S.L/2)
    (left : S.v l/2 < p) (right : q < S.L-S.v r/2)
    (wide : (a+S.v j)/2 < q-p) (fl : S.v j-a/2 < S.L-p) (fr : S.v j-a/2 < q)
    (inside : p+a/2 < S.L/2 ∧ S.L/2 < q-a/2)
    (pins : ∀ w, |w-T| ≤ 1/2 → S.pos l w ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r w)
    (hu : u∈Icc (T-1/2) (T+1/2)) (hv : v∈Icc (T-1/2) (T+1/2))
    (uv : u ≤ v) (one : S.pos j u=p) (two : S.pos j v=q) : False := by
  have ap := R.pos
  have jd := R.top j
  have bj := R.floor j nj
  have jp := (ap.trans_le R.ab).trans_le bj
  have dp := jp.trans_le jd
  have lt : 3*d/2-a/2 < S.L := by linarith [R.total,range]
  let D := 2-(q-p)/S.v j
  have span : 1/2 < (q-p)/S.v j := (lt_div_iff₀ jp).mpr (by linarith)
  have short : d*D < 3*d/2-a/2 := by
    have dur := (div_mul_cancel₀ (q-p) jp.ne')
    unfold D
    nlinarith only [dur,wide,mul_le_mul_of_nonneg_right jd (by linarith : 0 ≤ (q-p)/S.v j-1/2)]
  have out (i) : S.v i*D < S.L := by
    rcases le_total D 0 with neg | pos
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (S.v_nonneg i) neg) (by linarith [R.total,R.ab,R.bc])
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (R.top i) pos) (short.trans lt)
  have clear : a*D < S.L/2 := by
    unfold D
    rcases le_total (2*a) d with high|low
    · linarith only [gain,R.total,high,small,ap,mul_lt_mul_of_pos_left span ap]
    have far : 3/4 < (q-p)/S.v j := (lt_div_iff₀ jp).mpr (by linarith)
    linarith only [gain,R.total,small,R.cd,R.bc,mul_lt_mul_of_pos_left far ap]
  have guard (n : Fin 4) : S.v n*(1-(q-p)/S.v j) < q-p := by
    rcases le_total ((q-p)/S.v j) 1 with fast|slow
    · have step := mul_le_mul_of_nonneg_right (R.top n) (sub_nonneg.mpr fast)
      unfold D at short
      linarith only [step,short,wide,bj,range,R.cd,R.pos]
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (S.v_nonneg n)
        (sub_nonpos.mpr slow)) (by linarith)
  have pay : S.v j*(3/2-(q-p)/S.v j) < S.v j-a/2 := by
    rw [mul_sub,mul_div_cancel₀ _ jp.ne']
    linarith
  apply midpoint_guard_race_with_delay S h 0 j l r all T p q u v (by linarith)
    (by rwa [R.bottom]) (by linarith [R.bottom,R.ab]) left right (by rwa [R.bottom])
    (guard l) (guard r) (pay.trans fl) (pay.trans fr) _ _ (out l) (out r)
    (fun w hw _ => pins w hw) hu hv uv one two
  · rwa [mid,R.bottom]
  · rw [R.bottom,mid]
    exact lt_min clear (by change a*D < _; linarith)

theorem Rates.no_passage (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (gain : (∑ i,S.v i)/2 < S.L)
    (T : ℝ) (late : 6 ≤ T)
    (mid : S.pos 0 T = S.L/2) : False := by
  obtain ⟨⟨l,nl,left⟩,⟨r,nr,right⟩⟩ := R.both h range small gain T late mid
  have pins (w) (hw : |w-T| ≤ 1/2) : S.pos l w ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r w :=
    ⟨left w hw,by have hi : S.L-S.pos r w ≤ S.v r/2 := right w hw; linarith⟩
  have center := pins T (by simp)
  have lr : l ≠ r := by
    rintro rfl
    linarith [center.1,center.2,R.top l,R.total,R.bc,R.pos]
  obtain ⟨j,nj,_,_,_,labels⟩ := remaining l r lr nl nr
  have all (i) : i=0 ∨ i=j ∨ i=l ∨ i=r := by have := labels i; tauto
  have sum := OrderedPairs.sum_four S.v 0 j l r all
  rw [R.bottom] at sum
  have room : a+d < S.L := by linarith [R.total,R.bc,R.pos]
  obtain ⟨e,ep,slack⟩ := exists_between (lt_min
    (show 0 < (S.L-(∑ i,S.v i)/2)/2 by linarith)
    (show 0 < (S.L-a-d)/2 by linarith))
  let p := S.v l/2+e
  let q := S.L-S.v r/2-e
  have pl : S.v l/2 < p := by unfold p; linarith
  have qr : q < S.L-S.v r/2 := by unfold q; linarith
  have wide : (a+S.v j)/2 < q-p := by
    unfold p q; linarith [slack.trans_le (min_le_left ..)]
  have inside : p+a/2 < S.L/2 ∧ S.L/2 < q-a/2 := by
    unfold p q; constructor <;> linarith [slack.trans_le (min_le_right ..),R.top l,R.top r]
  have fl : S.v j-a/2 < S.L-p := by linarith [R.top j,R.floor r nr,range,R.cd,R.pos]
  have fr : S.v j-a/2 < q := by linarith [R.top j,R.floor l nl,range,R.cd,R.pos]
  have reach (x) (edge : x=p ∨ x=q) :
      ∃ u∈Icc (T-1/2) (T+1/2), S.pos j u=x := by
    have loc : x∈Icc 0 S.L := by
      rcases edge with rfl | rfl <;> constructor <;> linarith [R.pos,S.v_nonneg r,S.v_nonneg l,S.v_nonneg j]
    obtain ⟨i,u,hu,hit⟩ := h x loc (T+1/2) (by linarith)
    have dt : |u-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have mv := abs_le.mp ((S.speed 0 u T).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg 0)))
    rw [mid,R.bottom] at mv
    obtain ⟨lo,hi⟩ := pins u dt
    refine ⟨u,⟨by linarith [hu.1],hu.2.le⟩,?_⟩
    rcases all i with eq | eq | eq | eq <;> rw [eq] at hit <;> first
      | exact hit
      | rcases edge with e | e <;> linarith [mv.1,mv.2,inside.1,inside.2,R.pos]
  obtain ⟨u,hu,one⟩ := reach p (Or.inl rfl)
  obtain ⟨v,hv,two⟩ := reach q (Or.inr rfl)
  rcases le_total u v with uv | vu
  · exact R.race h range small gain j l r all nj T p q u v late mid pl qr wide fl fr inside pins hu hv uv one two
  · have rev : ∀ i, i=0 ∨ i=j ∨ i=r ∨ i=l := by intro i; have := all i; tauto
    have flip : S.reflect.pos 0 T=S.reflect.L/2 := by change S.L-S.pos 0 T=S.L/2; linarith
    apply R.reflect.race h.reflect range small gain j r l rev nj T (S.L-q) (S.L-p) v u late flip _ _ _ _ _ _ _ hv hu vu _ _
    all_goals simp only [Schedule.reflect]
    all_goals first
      | intro w hw; constructor <;> linarith [(pins w hw).1,(pins w hw).2]
      | constructor <;> linarith [inside.1,inside.2]
      | linarith

end Patrolling.Passage
