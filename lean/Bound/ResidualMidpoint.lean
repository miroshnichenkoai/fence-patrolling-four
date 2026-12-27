import Bound.EqualFastWindow
import Bound.TwoWindowOwnership

namespace Patrolling

open Set

set_option maxHeartbeats 1500000 in
theorem residual_left_endpoint (S : Schedule 4) (h : Patrols S)
    (a b d T : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (lo : a+b < d)
    (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (late : 6 ≤ T) (R : ℝ) (time : d*R=(a+b)/2)
    (away : a*(2-R) < S.pos 0 T)
    (edge : S.pos 0 T+a*(3/2-R) < d/2 ∨ d/2+a*(3/2-R) < S.pos 0 T)
    (far : S.pos 0 T+a*(3/2-R) < S.L-d/2) : ∃ t, |t-T| ≤ 2-R ∧ S.pos 1 t=0 := by
  by_contra! no
  have va : S.v 0=a := by simp [v]
  have vb : S.v 1=b := by simp [v]
  have vl : S.v 2=d := by simp [v]
  have vr : S.v 3=d := by simp [v]
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  have rn : 0 ≤ R := by nlinarith only [time,ap,bp,dp]
  have rh : R ≤ 1/2 := by nlinarith only [time,lo,dp]
  have upper : S.pos 0 T+a/2 < S.L-d/2 := by nlinarith only [far,ap,rh]
  let H := if S.pos 0 T+a*(3/2-R) < d/2 then d/2+1 else S.pos 0 T-a*(3/2-R)
  have lh : d/2 < H := by unfold H; split <;> rcases edge with l | r <;> linarith
  have bm : d/2+b*(3/2-R) < S.L := by
    apply (mul_lt_mul_iff_right₀ dp).mp
    nlinarith only [congrArg (fun z : ℝ => b*z) time,mul_lt_mul_of_pos_left gain dp,
      sq_nonneg (d-b),mul_pos ap (add_pos bp dp)]
  have left (t : ℝ) (near : |t-T| ≤ 3/2-R) : S.pos 2 t ≤ d/2 := by
    obtain ⟨i,u,hu,z⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (t+1/2) (by linarith [(abs_le.mp near).1])
    have ut : |u-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have dt : |u-T| ≤ 2-R := by linarith only [abs_sub_le u t T,ut,near,rn]
    have zero : S.pos 2 u=0 := by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · have mv := (abs_le.mp ((S.speed 0 u T).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg 0)))).1
        rw [z,va] at mv; linarith
      · exact ((no u dt) z).elim
      · exact z
      · linarith [ord u,(S.inside 2 u).1]
    have mv := (abs_le.mp ((S.speed 2 u t).trans (mul_le_mul_of_nonneg_left ut (S.v_nonneg 2)))).1
    rw [zero,vl] at mv; linarith
  obtain ⟨p,pl,high⟩ := exists_between (lt_min lh
    (lt_min (show d/2 < S.L-b*(3/2-R) by linarith) (show d/2 < S.L-(a+b+d)/2 by linarith)))
  simp only [lt_min_iff] at high
  obtain ⟨smallA,smallB,space⟩ := high
  have test : p∈Icc 0 S.L := ⟨by linarith,by linarith⟩
  have full : S.L∈Icc 0 S.L := ⟨S.L_nonneg 0,le_rfl⟩
  have owners (i t) (near : |t-T| ≤ 3/2-R) (edge : S.pos i t=p ∨ S.pos i t=S.L) : i=1 ∨ i=3 := by
    have mv := abs_le.mp ((S.speed 0 t T).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg 0)))
    rw [va] at mv
    have off : S.pos 0 t≠p := by
      intro eq
      unfold H at smallA
      split at smallA <;> linarith [mv.1,mv.2]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact (edge.elim off (fun e => by linarith [mv.2])).elim
    · exact Or.inl rfl
    · rcases edge with e | e <;> linarith [left t near]
    · exact Or.inr rfl
  obtain ⟨i,who,⟨t,nt,atP⟩,low⟩ := unique_window_owner S (h.through (T+2)).closed 1 3 (by decide) b d T R p S.L (by linarith) (by linarith) vb vr rn rh
    (by linarith [neg_le_abs (p-S.L)]) (by linarith [neg_le_abs (p-S.L)]) test full owners
  obtain ⟨j,other,_,high⟩ := unique_window_owner S (h.through (T+2)).closed 1 3 (by decide) b d T R S.L p (by linarith) (by linarith) vb vr rn rh
    (by linarith [le_abs_self (S.L-p)]) (by linarith [le_abs_self (S.L-p)]) full test (fun i t ht x => owners i t ht x.symm)
  have ne : i≠j := by
    rintro rfl
    have f := (abs_le.mp (high t nt)).1
    rcases who with rfl | rfl <;> linarith
  have pair : S.v i+S.v j=b+d ∧ S.v j ≤ d ∧ ∀ k : Fin 4,k=0 ∨ k=2 ∨ k=i ∨ k=j := by
    rcases who with rfl | rfl <;> rcases other with rfl | rfl <;> first | contradiction | exact ⟨by linarith,by linarith,by decide⟩
  obtain ⟨sum,top,all⟩ := pair
  obtain ⟨x,above,below⟩ := exists_between (max_lt (show p+S.v i/2 < S.L-S.v j/2 by linarith)
    (show S.pos 0 T+a/2 < S.L-S.v j/2 by linarith))
  obtain ⟨k,w,hw,hit⟩ := h x ⟨by linarith [(le_max_right ..).trans_lt above,(S.inside 0 T).1],by linarith [S.v_nonneg j]⟩
    (T+1/2) (by linarith)
  have near : |w-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have mv := (abs_le.mp ((S.speed 0 w T).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg 0)))).2
  rw [va] at mv
  rcases all k with e | e | e | e <;> rw [e] at hit <;>
    linarith [(le_max_left ..).trans_lt above,(le_max_right ..).trans_lt above,left w (by linarith),
      (abs_le.mp (low w near)).2,(abs_le.mp (high w near)).1,S.v_nonneg i]

private theorem needs_left_endpoint (S : Schedule 4) (h : Patrols S)
    (a b d T : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (small : 4*a*b < a^2+b^2) (lo : a+b < d) (hi : d ≤ 2*b)
    (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (late : 6 ≤ T) (mid : S.pos 0 T=S.L/2) : ∃ t, |t-T| ≤ 2 ∧ S.pos 1 t=0 := by
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  let R := (a+b)/(2*d)
  have rn : 0 ≤ R := by dsimp [R]; positivity
  have rh : R ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*d)).mpr (by linarith)
  have time : d*R=(a+b)/2 := by dsimp [R]; field_simp
  have am : d/2+a*(3/2-R) < S.L/2 := by
    have lower : (a+b)/(4*b) ≤ R := div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have lim : a*(3/2-(a+b)/(4*b)) < (a+b)/4 := by field_simp; linarith only [small]
    linarith only [mul_le_mul_of_nonneg_left lower ap.le,gain,lim]
  obtain ⟨t,ht,hit⟩ := residual_left_endpoint S h a b d T v ap ab bd lo gain ord late R time
    (by rw [mid]; nlinarith only [am,rh,rn,ap,lo,ab]) (Or.inr (by rwa [mid])) (by rw [mid]; linarith)
  exact ⟨t,by linarith,hit⟩

private theorem no_short_crossing (S : Schedule 4) (h : Patrols S)
    (a b d T : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (small : 4*a*b < a^2+b^2) (gain : (a+b)/2+d < S.L)
    (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t) (late : 6 ≤ T) (mid : S.pos 0 T=S.L/2)
    (s t : ℝ) (hs : |s-T| ≤ 2) (ht : |t-T| ≤ 2) (st : s ≤ t)
    (zero : S.pos 1 s=0) (full : S.pos 1 t=S.L) : False := by
  have triple : 3*a < b := by
    by_contra! bad
    nlinarith only [small,mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr ab),sq_nonneg a]
  have clear (u : ℝ) (lo : s-1/2 ≤ u) (hi : u ≤ t+1/2) : 0 < S.pos 0 u ∧ S.pos 0 u < S.L := by
    have dt : |u-T| ≤ 5/2 := abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp ht).2]⟩
    have mv := abs_le.mp ((S.speed 0 u T).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg 0)))
    rw [mid,show S.v 0=a by simp [v]] at mv
    constructor <;> linarith [mv.1,mv.2]
  have bound := local_guard_speed_bound S h 0 1 2 3 (by decide) (by rw [Fin.sum_univ_four])
    (by simp [v]; linarith) (by simpa [v] using ab) (by simpa [v] using bd) (by simpa [v] using bd)
    s t (by linarith [(abs_le.mp hs).1]) st zero full (by
      intro i u lo hi hit
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · linarith [(clear u lo hi).1]
      · exact Or.inl hit
      · exact Or.inr hit
      · exact Or.inr (by linarith [(S.inside 2 u).1,ord u])) (by
      intro i u lo hi hit
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · linarith [(clear u lo hi).2]
      · exact Or.inl hit
      · exact Or.inr (by linarith [(S.inside 3 u).2,ord u])
      · exact Or.inr hit)
  rw [v,Fin.sum_univ_four] at bound
  change S.L ≤ (a+b+d+d)/2 at bound
  linarith

theorem equal_leaders_no_midpoint (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (an : 0 ≤ a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L) (T : ℝ) (late : 6 ≤ T) : S.pos 0 T≠S.L/2 := by
  intro mid
  have impossible (cap : IsGreatest {L : ℝ | ∃ Z : Schedule 4, Patrols Z ∧ Z.v=![a,b,d,d] ∧ Z.L=L}
      ((a+b+2*d)/2)) : False := by
    have lim : S.L ≤ (a+b+2*d)/2 := cap.2 ⟨S,h,v,rfl⟩
    linarith
  have small : 4*a*b < a^2+b^2 := by
    by_contra! close; exact impossible (equal_leaders_all_ratios a b d an ab bd close)
  have lo : a+b < d := by
    by_contra! low; exact impossible (equal_fast_window_greatest a b d an ab bd low)
  have hi : d ≤ 2*b := by
    by_contra! high; exact impossible (equal_leaders_greatest a b d an ab bd (Or.inr (Or.inr (by linarith))))
  have ap : 0 < a := by
    by_contra! nonpos
    have cap := four_agents_of_zero_speed S h 0 (by simp [v]; linarith)
    rw [v,Fin.sum_univ_four] at cap; change S.L ≤ (a+b+d+d)/2 at cap; linarith
  let R := S.sort2 2 3 (by simp [v])
  have pat : Patrols R := h.sort2 (by decide) _
  have ordered (t) : R.pos 2 t ≤ R.pos 3 t := by simp [R,Schedule.sort2]
  have rm : R.pos 0 T=R.L/2 := by simpa [R,Schedule.sort2] using mid
  let σ := Equiv.swap (2:Fin 4) 3
  let Z := R.reflect.reindex σ
  have hz : Patrols Z := pat.reflect.reindex σ
  have vz : Z.v=![a,b,d,d] := by funext i; change S.v (σ i)=_; rw [v]; fin_cases i <;> rfl
  have oz (t) : Z.pos 2 t ≤ Z.pos 3 t := sub_le_sub_left (ordered t) _
  have zm : Z.pos 0 T=Z.L/2 := by change R.L-R.pos 0 T=R.L/2; linarith
  obtain ⟨s,hs,z⟩ := needs_left_endpoint R pat a b d T v ap ab bd small lo hi gain ordered late rm
  obtain ⟨t,ht,e⟩ := needs_left_endpoint Z hz a b d T vz ap ab bd small lo hi gain oz late zm
  rcases le_total s t with st | ts
  · have eq : R.pos 1 t=R.L := by change R.L-R.pos 1 t=0 at e; linarith
    exact no_short_crossing R pat a b d T v ap ab bd small gain ordered late rm s t hs ht st z eq
  · have eq : Z.pos 1 s=Z.L := by change R.L-R.pos 1 s=R.L; rw [z,sub_zero]
    exact no_short_crossing Z hz a b d T vz ap ab bd small gain oz late zm t s ht hs ts e eq

end Patrolling
