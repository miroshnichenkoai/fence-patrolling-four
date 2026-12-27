import Bound.SharedGuardPassage
import Bound.TimeReverse

namespace Patrolling

open Set

private theorem passage_guard (g : ℝ → ℝ) (b d u v t x : ℝ) (bp : 0 < b) (bd : b ≤ d)
    (lip : ∀ s w, |g s-g w| ≤ d*|s-w|)
    (home : ∀ z, u ≤ z → z+1 ≤ v+1/2 → ∃ w ∈ Ioc z (z+1), g w=0)
    (span : u+1 ≤ v) (early : t ≤ v) (outside : d/2 < x)
    (timing : u+1/2 ≤ t ∨ ((b+d)/2 < x ∧ (b+d)/2 ≤ b*(t-u+1))) : g t≠x := by
  intro hit
  let z := max u (t-1/2)
  have last : z+1 ≤ v+1/2 := by dsimp [z]; rw [max_def]; split <;> linarith
  obtain ⟨w,hw,zero⟩ := home z (le_max_left ..) last
  have move := lip t w
  rw [hit,zero,sub_zero,abs_of_pos (by linarith : 0 < x)] at move
  have dp := bp.trans_le bd
  have far : 1/2 < |t-w| := by
    by_contra! no
    linarith only [mul_le_mul_of_nonneg_left no dp.le,move,outside]
  have wt : t+1/2 < w := by
    have low : t-1/2 < w := (le_max_right ..).trans_lt hw.1
    rcases lt_abs.mp far with lt | lt <;> linarith
  have upper := hw.2
  dsimp [z] at upper; rw [max_def] at upper
  split at upper
  · linarith
  rcases timing with ready | ⟨wide,elapsed⟩
  · linarith
  rw [abs_of_nonpos (by linarith : t-w ≤ 0)] at move
  nlinarith only [mul_lt_mul_of_pos_right wide bp,mul_le_mul_of_nonneg_left move bp.le,
    mul_le_mul_of_nonneg_left elapsed dp.le,mul_le_mul_of_nonneg_left upper (mul_pos bp dp).le,
    sq_nonneg (b-d)]

set_option maxHeartbeats 2400000 in
theorem trimmed_guard_passage (S : Schedule 4) (h : Patrols S) (m f l r : Fin 4)
    (all : ∀ i, i=m ∨ i=f ∨ i=l ∨ i=r) (total : ∑ i,S.v i=S.v m+S.v f+S.v l+S.v r)
    (positive : 0 < S.v f) (order : S.v m ≤ S.v f)
    (lf : S.v f ≤ S.v l) (rf : S.v f ≤ S.v r)
    (u v : ℝ) (un : 4 ≤ u) (uv : u < v) (zu : S.pos f u=0) (fv : S.pos f v=S.L)
    (clean : ∀ w∈Ioo u v, S.pos f w ≠ 0 ∧ S.pos f w ≠ S.L)
    (α β : ℝ) (al : 0 ≤ α) (ah : α ≤ 1/2) (bl : 0 ≤ β) (bh : β ≤ 1/2)
    (first : (1+α)*S.v f+S.v l/2 < S.L) (last : (1+β)*S.v f+S.v r/2 < S.L)
    (both : (2+α+β)*S.v f < S.L+(S.v m+S.v f)/2)
    (left : ∀ i w, u ≤ w → w ≤ v+1/2-α → S.pos i w=0 → S.pos f w=0 ∨ S.pos l w=0)
    (right : ∀ i w, u-1/2+β ≤ w → w ≤ v → S.pos i w=S.L → S.pos f w=S.L ∨ S.pos r w=S.L) :
    S.L ≤ (∑ i,S.v i)/2 := by
  by_contra! gain
  rw [total] at gain
  have mn := S.v_nonneg m
  have long : 3*S.v f/2 < S.L := by linarith
  have span : u+3/2 ≤ v := by
    have move := S.speed f v u
    rw [zu,fv,sub_zero,abs_of_pos (show 0 < S.L by linarith),abs_of_pos (sub_pos.mpr uv)] at move
    by_contra! short
    linarith [mul_lt_mul_of_pos_left (show v-u < 3/2 by linarith) positive]
  have L (w : ℝ) (lo : u ≤ w) (hi : w+1 ≤ v-α+1/2) :
      ∃ y∈Ioc w (w+1), S.pos l y=0 := by
    obtain ⟨i,y,hy,hit⟩ := h.visit_Ioc (x:=0) (T:=w+1) ⟨le_rfl,S.L_nonneg f⟩ (by linarith)
    have off : S.pos f y≠0 := by
      rcases lt_or_ge y v with small | big
      · exact (clean y ⟨by linarith [hy.1],small⟩).1
      · have dist := (S.speed f y v).trans (mul_le_mul_of_nonneg_left
          (show |y-v| ≤ 1/2 from abs_le.mpr ⟨by linarith,by linarith [hy.2]⟩) positive.le)
        intro eq; linarith [(abs_le.mp dist).1]
    exact ⟨y,⟨by linarith [hy.1],hy.2⟩,(left i y (by linarith [hy.1]) (by linarith [hy.2]) hit).resolve_left off⟩
  have R (w : ℝ) (lo : -v ≤ w) (hi : w+1 ≤ -u-β+1/2) :
      ∃ y∈Ioc w (w+1), S.L-S.pos r (-y)=0 := by
    obtain ⟨i,y,hy,hit⟩ := h S.L ⟨S.L_nonneg f,le_rfl⟩ (-w) (by linarith)
    have off : S.pos f y≠S.L := by
      rcases lt_or_ge u y with big | small
      · exact (clean y ⟨big,by linarith [hy.2]⟩).2
      · have dist := (S.speed f y u).trans (mul_le_mul_of_nonneg_left
          (show |y-u| ≤ 1/2 from abs_le.mpr ⟨by linarith [hy.1],by linarith⟩) positive.le)
        intro eq; linarith [(abs_le.mp dist).2]
    have eq := (right i y (by linarith [hy.1]) (by linarith [hy.2]) hit).resolve_left off
    exact ⟨-y,⟨by linarith [hy.2],by linarith [hy.1]⟩,by rw [neg_neg,eq,sub_self]⟩
  have rev (x y : ℝ) : |(S.L-S.pos r (-x))-(S.L-S.pos r (-y))| ≤ S.v r*|x-y| := by
    simpa only [sub_sub_sub_cancel_left,neg_sub_neg,abs_sub_comm] using S.speed r (-y) (-x)
  let A := (S.v m+S.v f)/2
  let τ := A/S.v f
  have tp : 1/2 ≤ τ := (le_div_iff₀ positive).mpr (by dsimp [A]; linarith)
  have th : τ ≤ 1 := (div_le_iff₀ positive).mpr (by dsimp [A]; linarith)
  have time : S.v f*τ=A := mul_div_cancel₀ _ positive.ne'
  have cost : S.v m*(2-τ) ≤ A := by
    apply (mul_le_mul_iff_right₀ positive).mp
    have eq := congrArg (fun z : ℝ => S.v m*z) time
    dsimp [A] at eq ⊢
    nlinarith only [eq,sq_nonneg (S.v m-S.v f)]
  obtain ⟨q,lo,hi⟩ := exists_between (show max (S.v l/2+A) ((1+β)*S.v f) <
      min (S.L-S.v r/2) (S.L-(1+α-τ)*S.v f) by
    rw [lt_min_iff,max_lt_iff,max_lt_iff]
    dsimp [A] at time ⊢
    constructor <;> constructor <;> linarith)
  obtain ⟨ql,ql'⟩ := max_lt_iff.mp lo
  obtain ⟨qr,qr'⟩ := lt_min_iff.mp hi
  obtain ⟨p,pl,gap⟩ := exists_between (show S.v l/2 < q-A by linarith)
  have an : 0 ≤ A := by dsimp [A]; linarith
  have pq : A < q-p := by linarith
  have q0 : 0 < q := by dsimp [A] at ql; linarith
  have p0 : 0 < p := by linarith
  have qL : q < S.L := by linarith
  obtain ⟨y,hy,atQ,first⟩ := S.first_visit f q u v (intermediate_value_Icc uv.le
    (S.continuous_pos f).continuousOn (show q∈Icc (S.pos f u) (S.pos f v) by rw [zu,fv]; exact ⟨q0.le,qL.le⟩))
  have fromZero := (le_abs_self _).trans (S.speed f y u)
  have toEnd := (le_abs_self _).trans (S.speed f v y)
  rw [atQ,zu,sub_zero,abs_of_nonneg (sub_nonneg.mpr hy.1)] at fromZero
  rw [atQ,fv,abs_of_nonneg (sub_nonneg.mpr hy.2)] at toEnd
  have yl : u+τ+1/2 < y := by
    apply (mul_lt_mul_iff_right₀ positive).mp; linarith
  have yr : y+1/2 < v := by
    apply (mul_lt_mul_iff_right₀ positive).mp; linarith
  have extraL : u+1+β < y := by
    apply (mul_lt_mul_iff_right₀ positive).mp; linarith
  have extraR : y+1-τ < v-α := by
    apply (mul_lt_mul_iff_right₀ positive).mp; linarith
  obtain ⟨j,w,hw,hit⟩ := h q ⟨q0.le,qL.le⟩ y (by linarith)
  have wm : S.pos m w=q := by
    rcases all j with eq | eq | eq | eq <;> rw [eq] at hit
    · exact hit
    · exact (hw.2.not_ge (first w ⟨by linarith [hw.1],by linarith [hw.2]⟩ hit)).elim
    · apply False.elim
      apply passage_guard (S.pos l) (S.v f) (S.v l) u (v-α) w q positive lf (S.speed l) L (by linarith)
        (by linarith [hw.2]) (by dsimp [A] at ql; linarith) _ hit
      exact Or.inr ⟨by dsimp [A] at ql; linarith,by dsimp [A] at ql; linarith [mul_le_mul_of_nonneg_left hw.1 positive.le]⟩
    · apply False.elim
      apply passage_guard (fun x => S.L-S.pos r (-x)) (S.v f) (S.v r) (-v) (-u-β) (-w) (S.L-q)
        positive rf rev R (by linarith) (by linarith [hw.1]) (by linarith) (Or.inl (by linarith [hw.2]))
      simp only [neg_neg,hit]
  obtain ⟨i,z',hz,visit⟩ := h p ⟨p0.le,by linarith⟩ (y+1-τ) (by linarith)
  have owner : i=l ∨ i=r := by
    rcases all i with eq | eq | eq | eq
    · rw [eq] at visit
      have move := (S.speed m w z').trans (mul_le_mul_of_nonneg_left
        (show |w-z'| ≤ 2-τ from abs_le.mpr ⟨by linarith [hw.1,hz.2],by linarith [hw.2,hz.1]⟩) mn)
      linarith [wm,(abs_le.mp move).2]
    · rw [eq] at visit
      have move := (S.speed f y z').trans (mul_le_mul_of_nonneg_left
        (show |y-z'| ≤ τ from abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩) positive.le)
      linarith [(abs_le.mp move).2]
    · exact Or.inl eq
    · exact Or.inr eq
  rcases owner with eq | eq <;> rw [eq] at visit
  · exact passage_guard (S.pos l) (S.v f) (S.v l) u (v-α) z' p positive lf (S.speed l) L (by linarith)
      (by linarith [hz.2]) pl (Or.inl (by linarith [hz.1])) visit
  · apply passage_guard (fun x => S.L-S.pos r (-x)) (S.v f) (S.v r) (-v) (-u-β) (-z') (S.L-p)
      positive rf rev R (by linarith) (by linarith [hz.1]) (by linarith) (Or.inr ⟨?_,?_⟩)
    · simp only [neg_neg,visit]
    · dsimp [A] at gap; linarith
    · have half : S.v f/2 ≤ A := by dsimp [A]; linarith
      linarith only [toEnd,mul_le_mul_of_nonneg_left hz.2.le positive.le,time,half,qr]

set_option maxHeartbeats 1500000 in
theorem local_guard_speed_bound (S : Schedule 4) (h : Patrols S) (m f l r : Fin 4)
    (all : ∀ i, i=m ∨ i=f ∨ i=l ∨ i=r) (total : ∑ i,S.v i=S.v m+S.v f+S.v l+S.v r)
    (positive : 0 < S.v f) (order : S.v m ≤ S.v f)
    (lf : S.v f ≤ S.v l) (rf : S.v f ≤ S.v r) (s t : ℝ) (lateStart : 4 ≤ s) (st : s ≤ t) (z : S.pos f s=0) (far : S.pos f t=S.L)
    (left : ∀ i w, s-1/2 ≤ w → w ≤ t+1/2 → S.pos i w=0 → S.pos f w=0 ∨ S.pos l w=0)
    (right : ∀ i w, s-1/2 ≤ w → w ≤ t+1/2 → S.pos i w=S.L → S.pos f w=S.L ∨ S.pos r w=S.L) :
    S.L ≤ (∑ i,S.v i)/2 := by
  by_contra! gain
  rw [total] at gain
  have mn := S.v_nonneg m
  obtain ⟨u,v,su,uv,vt,zu,fv,clean⟩ := clean_guard_passage S f s t st z far (by linarith)
  apply gain.not_ge
  rw [← total]
  apply trimmed_guard_passage S h m f l r all total positive order lf rf u v (by linarith)
    uv zu fv clean 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
    (by linarith) (by linarith) (by linarith)
  · intro i w lo hi
    apply left i w <;> linarith
  · intro i w lo hi
    apply right i w <;> linarith

theorem shared_guard_speed_bound (S : Schedule 4) (h : Patrols S) (m f l r : Fin 4)
    (all : ∀ i, i=m ∨ i=f ∨ i=l ∨ i=r) (total : ∑ i,S.v i=S.v m+S.v f+S.v l+S.v r)
    (positive : 0 < S.v f) (order : S.v m ≤ S.v f)
    (lf : S.v f ≤ S.v l) (rf : S.v f ≤ S.v r) (N : ℝ)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos f t=0 ∨ S.pos l t=0)
    (right : ∀ i t, N ≤ t → S.pos i t=S.L → S.pos f t=S.L ∨ S.pos r t=S.L) :
    S.L ≤ (∑ i,S.v i)/2 := by
  by_contra! gain
  obtain ⟨s,hs,z⟩ := shared_at_zero S h f l N gain left (max N 0+4)
  obtain ⟨t,st,far⟩ := shared_at_zero S.reflect h.reflect f r N gain (by
    intro i w late hit
    change S.L-S.pos i w=0 at hit
    change S.L-S.pos f w=0 ∨ S.L-S.pos r w=0
    rcases right i w late (by linarith) with ef | er
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)) s
  change S.L-S.pos f t=0 at far
  exact gain.not_ge (local_guard_speed_bound S h m f l r all total positive order lf rf s t
    (by linarith [le_max_right N (0:ℝ)]) st z (by linarith)
    (fun i w low _ => left i w (by linarith [le_max_left N (0:ℝ)]))
    (fun i w low _ => right i w (by linarith [le_max_left N (0:ℝ)])))

end Patrolling
