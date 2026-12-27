import Bound.TimeReverse
import Bound.OneOdd

namespace Patrolling

open Set

private theorem protected_test (S : Schedule 4) (h : Patrols S) (i j l r : Fin 4)
    (all : ∀ k,k=i ∨ k=j ∨ k=l ∨ k=r)
    (T p q v w : ℝ) (late : 3 ≤ T) (far : S.pos j v=q) (hit : S.pos l w=p ∨ S.pos r w=p)
    (near : |v-T| ≤ 1/2) (radius : |w-v| ≤ 1/2)
    (left : S.v l/2 < p) (right : q < S.L-S.v r/2) (width : S.v r*|w-v| < q-p)
    (long : S.v j*(1/2+|w-v|) < q) (outer : S.v r*(1+|w-v|) < S.L)
    (pin : S.L-S.v r/2 ≤ S.pos r v) (strict : S.v i*(1+|w-v|) < S.pos i T) : False := by
  have move := (abs_le.mp (S.speed r w v)).1
  obtain ⟨k,t,ht,z⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (w+1/2)
    (by linarith [(abs_le.mp near).1,(abs_le.mp radius).1])
  have tw : |t-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have dt : |t-T| ≤ 1+|w-v| := by linarith only [tw,near,abs_sub_le t w T,abs_sub_le w v T]
  have dv : |t-v| ≤ 1/2+|w-v| := by linarith only [tw,abs_sub_le t w v]
  have zero : S.pos l t=0 := by
    rcases all k with e | e | e | e <;> rw [e] at z
    · have m := (abs_le.mp ((S.speed i t T).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg i)))).1
      linarith
    · have m := (abs_le.mp ((S.speed j t v).trans (mul_le_mul_of_nonneg_left dv (S.v_nonneg j)))).1
      linarith
    · exact z
    · have m := (abs_le.mp ((S.speed r t v).trans (mul_le_mul_of_nonneg_left dv (S.v_nonneg r)))).1
      linarith
  have keep := (abs_le.mp ((S.speed l t w).trans (mul_le_mul_of_nonneg_left tw (S.v_nonneg l)))).1
  rcases hit with z | z <;> linarith

set_option maxHeartbeats 1500000 in
theorem midpoint_guard_race_with_delay (S : Schedule 4) (h : Patrols S) (i j l r : Fin 4)
    (all : ∀ k,k=i ∨ k=j ∨ k=l ∨ k=r)
    (T p q u v : ℝ) (late : 3 ≤ T) (ap : 0 < S.v i) (ab : S.v i ≤ S.v j)
    (left : S.v l/2 < p) (right : q < S.L-S.v r/2)
    (wide : (S.v i+S.v j)/2 < q-p)
    (wl : S.v l*(1-(q-p)/S.v j) < q-p) (wr : S.v r*(1-(q-p)/S.v j) < q-p)
    (farL : S.v j*(3/2-(q-p)/S.v j) < S.L-p) (farR : S.v j*(3/2-(q-p)/S.v j) < q)
    (inside : p+S.v i/2 < S.pos i T ∧ S.pos i T < q-S.v i/2)
    (clear : S.v i*(2-(q-p)/S.v j) < min (S.pos i T) (S.L-S.pos i T))
    (outL : S.v l*(2-(q-p)/S.v j) < S.L) (outR : S.v r*(2-(q-p)/S.v j) < S.L)
    (pins : ∀ w, |w-T| ≤ 1/2 → S.pos j w ∈ Icc p q → S.pos l w ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r w)
    (hu : u∈Icc (T-1/2) (T+1/2)) (hv : v∈Icc (T-1/2) (T+1/2)) (uv : u ≤ v)
    (one : S.pos j u=p) (two : S.pos j v=q) : False := by
  have bp := ap.trans_le ab
  obtain ⟨y,hy,qy,first⟩ := S.first_visit j q u v ⟨v,⟨uv,le_rfl⟩,two⟩
  obtain ⟨x,hx,px,last⟩ := S.last_visit j p u y ⟨u,⟨le_rfl,hy.1⟩,one⟩
  have xy := hx.2
  have lox := hu.1.trans hx.1
  have hiy := hy.2.trans hv.2
  have duration : (q-p)/S.v j ≤ y-x := by
    have mv := (le_abs_self _).trans (S.speed j y x)
    rw [qy,px,abs_of_nonneg (sub_nonneg.mpr xy)] at mv
    apply (div_le_iff₀ bp).mpr; linarith only [mv]
  have half : 1/2 < (q-p)/S.v j := (lt_div_iff₀ bp).mpr (by linarith)
  have xc : |x-T| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have yc : |y-T| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have p0 := lt_of_le_of_lt (by linarith [S.v_nonneg l] : 0 ≤ S.v l/2) left
  have qL := lt_of_lt_of_le right (by linarith [S.v_nonneg r] : S.L-S.v r/2 ≤ S.L)
  obtain ⟨k,s,hs,eq⟩ := h q ⟨by linarith,qL.le⟩ y (by linarith)
  obtain ⟨m,t,ht,hit⟩ := h.visit_Ioc (x:=p) (T:=x+1) ⟨p0.le,by linarith⟩ (by linarith)
  have active (w : ℝ) (low : x ≤ w) (high : w ≤ y) : S.pos j w ∈ Icc p q := by
    constructor
    · by_contra! less
      obtain ⟨z,hz,eq⟩ := intermediate_value_Icc high (S.continuous_pos j).continuousOn
        (show p∈Icc (S.pos j w) (S.pos j y) from ⟨less.le,by linarith⟩)
      have zx := last z ⟨hx.1.trans (low.trans hz.1),hz.2⟩ eq
      have same : z=w := le_antisymm (zx.trans low) hz.1
      rw [same] at eq; linarith
    · by_contra! more
      obtain ⟨z,hz,eq⟩ := intermediate_value_Icc low (S.continuous_pos j).continuousOn
        (show q∈Icc (S.pos j x) (S.pos j w) from ⟨by linarith,more.le⟩)
      have yz := first z ⟨hx.1.trans hz.1,hz.2.trans (high.trans hy.2)⟩ eq
      have same : z=w := le_antisymm hz.2 (high.trans yz)
      rw [same] at eq; linarith
  have guard (w : ℝ) (low : x ≤ w) (high : w ≤ y) :=
    pins w (abs_le.mpr ⟨by linarith,by linarith⟩) (active w low high)
  have ss : s < x := by
    by_contra! before
    have center : |s-T| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith [hs.2]⟩
    have mv := (abs_le.mp ((S.speed i s T).trans (mul_le_mul_of_nonneg_left center ap.le))).2
    rcases all k with e | e | e | e <;> rw [e] at eq
    · linarith [inside.2]
    · linarith [first s ⟨by linarith [hx.1],by linarith [hs.2,hy.2]⟩ eq,hs.2]
    · linarith [(guard s before hs.2.le).1]
    · linarith [(guard s before hs.2.le).2]
  have tt : y < t := by
    by_contra! before
    have center : |t-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith⟩
    have mv := (abs_le.mp ((S.speed i t T).trans (mul_le_mul_of_nonneg_left center ap.le))).1
    rcases all m with e | e | e | e <;> rw [e] at hit
    · linarith [inside.1]
    · linarith [last t ⟨by linarith [ht.1,hx.1],before⟩ hit,ht.1]
    · linarith [(guard t (by linarith [ht.1]) before).1]
    · linarith [(guard t (by linarith [ht.1]) before).2]
  have delayS : |s-x| ≤ 1-(q-p)/S.v j := by rw [abs_of_nonpos (by linarith : s-x ≤ 0)]; linarith [hs.1]
  have delayT : |t-y| ≤ 1-(q-p)/S.v j := by rw [abs_of_nonneg (by linarith : 0 ≤ t-y)]; linarith [ht.2]
  have ki : k=i := by
    rcases all k with e | e | e | e
    · exact e
    · rw [e] at eq
      have mv := (abs_le.mp ((S.speed j s x).trans (mul_le_mul_of_nonneg_left (show |s-x| ≤ 1/2 by linarith) bp.le))).2
      linarith
    all_goals
      have rev : ∀ k,k=i ∨ k=j ∨ k=r ∨ k=l := by intro n; have := all n; tauto
      have safe : S.v i*(1+|s-x|) < S.L-S.pos i T :=
        (mul_le_mul_of_nonneg_left (by linarith : 1+|s-x| ≤ 2-(q-p)/S.v j) ap.le).trans_lt
          (clear.trans_le (min_le_right ..))
      apply False.elim
      apply protected_test S.reflect h.reflect i j r l rev
        T (S.L-q) (S.L-p) x s late (by change S.L-S.pos j x=_; rw [px]) _ xc (by linarith)
        (by change S.v r/2 < _; linarith) (by change _ < S.L-S.v l/2; linarith)
        (by
          change S.v l*|s-x| < _
          linarith only [wl,mul_le_mul_of_nonneg_left delayS (S.v_nonneg l)])
        ((mul_le_mul_of_nonneg_left (by linarith : 1/2+|s-x| ≤ 3/2-(q-p)/S.v j) bp.le).trans_lt farL)
        ((mul_le_mul_of_nonneg_left (by linarith : 1+|s-x| ≤ 2-(q-p)/S.v j) (S.v_nonneg l)).trans_lt outL)
        (by change S.L-S.v l/2 ≤ S.L-S.pos l x; linarith [(guard x le_rfl xy).1]) safe
      rw [e] at eq
      simp only [Schedule.reflect,eq]; tauto
  have mi : m=i := by
    rcases all m with e | e | e | e
    · exact e
    · rw [e] at hit
      have mv := (abs_le.mp ((S.speed j t y).trans (mul_le_mul_of_nonneg_left (show |t-y| ≤ 1/2 by linarith) bp.le))).1
      linarith
    all_goals
      have safe : S.v i*(1+|t-y|) < S.pos i T :=
        (mul_le_mul_of_nonneg_left (by linarith : 1+|t-y| ≤ 2-(q-p)/S.v j) ap.le).trans_lt
          (clear.trans_le (min_le_left ..))
      apply False.elim
      exact protected_test S h i j l r all T p q y t late qy (by rw [e] at hit; tauto) yc
        (by linarith) left right ((mul_le_mul_of_nonneg_left delayT (S.v_nonneg r)).trans_lt wr)
        ((mul_le_mul_of_nonneg_left (by linarith : 1/2+|t-y| ≤ 3/2-(q-p)/S.v j) bp.le).trans_lt farR)
        ((mul_le_mul_of_nonneg_left (by linarith : 1+|t-y| ≤ 2-(q-p)/S.v j) (S.v_nonneg r)).trans_lt outR)
        (guard y xy le_rfl).2 safe
  rw [ki] at eq; rw [mi] at hit
  have crossing := (le_abs_self _).trans (S.speed i s t)
  rw [eq,hit,abs_of_nonpos (by linarith : s-t ≤ 0)] at crossing
  have fast := (div_le_iff₀ bp).mp duration
  nlinarith only [mul_lt_mul_of_pos_right wide (add_pos ap bp),mul_le_mul_of_nonneg_left crossing bp.le,
    mul_le_mul_of_nonneg_left fast ap.le,mul_le_mul_of_nonneg_left (show t-s+(y-x) ≤ 2 by linarith [hs.1,ht.2]) (mul_pos ap bp).le,
    sq_nonneg (S.v i-S.v j)]

theorem midpoint_guard_race (S : Schedule 4) (h : Patrols S) (i j l r : Fin 4)
    (all : ∀ k,k=i ∨ k=j ∨ k=l ∨ k=r)
    (T p q u v : ℝ) (late : 3 ≤ T) (ap : 0 < S.v i) (ab : S.v i ≤ S.v j)
    (left : S.v l/2 < p) (right : q < S.L-S.v r/2)
    (wide : (S.v i+S.v j)/2 < q-p) (wl : S.v l/2 < q-p) (wr : S.v r/2 < q-p)
    (farL : S.v j < S.L-p) (farR : S.v j < q)
    (inside : p+S.v i/2 < S.pos i T ∧ S.pos i T < q-S.v i/2)
    (clear : S.v i*(2-(q-p)/S.v j) < min (S.pos i T) (S.L-S.pos i T))
    (outL : S.v l*(2-(q-p)/S.v j) < S.L) (outR : S.v r*(2-(q-p)/S.v j) < S.L)
    (pins : ∀ w, |w-T| ≤ 1/2 → S.pos j w ∈ Icc p q → S.pos l w ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r w)
    (hu : u∈Icc (T-1/2) (T+1/2)) (hv : v∈Icc (T-1/2) (T+1/2)) (uv : u ≤ v)
    (one : S.pos j u=p) (two : S.pos j v=q) : False := by
  have jp := ap.trans_le ab
  have half : 1/2 < (q-p)/S.v j := (lt_div_iff₀ jp).mpr (by linarith)
  have short : 1-(q-p)/S.v j ≤ 1/2 := by linarith
  have quick : S.v j*(3/2-(q-p)/S.v j) ≤ S.v j :=
    mul_le_of_le_one_right jp.le (by linarith)
  apply midpoint_guard_race_with_delay S h i j l r all T p q u v late ap ab left right wide
    _ _ (quick.trans_lt farL) (quick.trans_lt farR) inside clear outL outR pins hu hv uv one two
  · linarith only [wl,mul_le_mul_of_nonneg_left short (S.v_nonneg l)]
  · linarith only [wr,mul_le_mul_of_nonneg_left short (S.v_nonneg r)]

theorem ordered_interior_tests (S : Schedule 4) (h : Patrols S) (l r : Fin 4)
    (all : ∀ k : Fin 4,k=0 ∨ k=1 ∨ k=l ∨ k=r)
    (T p q u v : ℝ) (late : 3 ≤ T) (ap : 0 < S.v 0) (ab : S.v 0 ≤ S.v 1)
    (bl : S.v 1 ≤ S.v l) (br : S.v 1 ≤ S.v r)
    (lc : S.v l ≤ S.v 0+S.v 1) (rc : S.v r ≤ S.v 0+S.v 1)
    (left : S.v l/2 < p) (right : q < S.L-S.v r/2)
    (wide : (S.v 0+S.v 1)/2 < q-p)
    (inside : p+S.v 0/2 < S.pos 0 T ∧ S.pos 0 T < q-S.v 0/2)
    (pins : ∀ w, |w-T| ≤ 1/2 → S.pos 1 w ∈ Icc p q → S.pos l w ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r w)
    (hu : u∈Icc (T-1/2) (T+1/2)) (hv : v∈Icc (T-1/2) (T+1/2)) (uv : u ≤ v)
    (one : S.pos 1 u=p) (two : S.pos 1 v=q) : False := by
  let a := S.v 0
  let b := S.v 1
  have bp := ap.trans_le ab
  let D := 2-(q-p)/b
  have clear : a*D < (a+b)/2 := by
    apply (mul_lt_mul_iff_right₀ bp).mp
    dsimp [a,D,b]
    nlinarith only [mul_lt_mul_of_pos_left wide ap,sq_nonneg (S.v 0-S.v 1),
      congrArg (fun z : ℝ => S.v 0*z) (div_mul_cancel₀ (q-p) bp.ne')]
  have away (i j : Fin 4) (le : S.v i ≤ a+b) (lower : b ≤ S.v j)
      (room : (S.v i+S.v j)/2 < S.L-(q-p)) : S.v i*D < S.L := by
    have H : D-1/2 < (2*b-a)/(2*b) := by
      dsimp [D,b,a]; field_simp; linarith
    have K : (a+b)*((2*b-a)/(2*b)) ≤ (a+2*b)/2 := by
      have positive : 0 < b := bp
      field_simp; nlinarith only [sq_nonneg a]
    have nonneg : 0 ≤ (2*b-a)/(2*b) := div_nonneg (by dsimp [a,b]; linarith) (by dsimp [b]; positivity)
    have lim := (mul_le_mul_of_nonneg_left H.le (S.v_nonneg i)).trans
      ((mul_le_mul_of_nonneg_right le nonneg).trans K)
    change (a+b)/2 < q-p at wide
    linarith
  apply midpoint_guard_race S h 0 1 l r all T p q u v late ap ab left right wide (by linarith) (by linarith)
    (by linarith) (by linarith) inside _ (away l r lc br (by linarith)) (away r l rc bl (by linarith))
    pins hu hv uv one two
  apply clear.trans_le; dsimp [a,b]; apply le_min <;> linarith [inside.1,inside.2]

end Patrolling
