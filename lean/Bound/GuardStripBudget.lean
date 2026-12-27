import Bound.HarmonicRoster
import Bound.TwoWindowOwnership

namespace Patrolling

open Set

private theorem companion_reach (S : Schedule 4) (h : Patrols S) (a f : Fin 4)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (T D t e : ℝ) (late : N+D ≤ T) (radius : 1/2 ≤ D)
    (away : S.v a*D < S.pos a T) (en : 0 ≤ e) (near : |t-T| ≤ D-1/2+e) :
    S.pos f t ≤ S.v f*(1/2+e) := by
  let z := max (T-(D-1/2)) (t-e)
  have both : |z-T| ≤ D-1/2 ∧ |z-t| ≤ e := by
    obtain ⟨l,r⟩ := abs_le.mp near
    dsimp [z]; rw [max_def]; split <;> simp only [abs_le] <;> constructor <;> constructor <;> linarith
  obtain ⟨i,u,hu,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg f⟩ (z+1/2) (by linarith [(abs_le.mp both.1).1])
  have uz : |u-z| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have ut : |u-T| ≤ D := by linarith only [uz,both.1,abs_sub_le u z T]
  have zero : S.pos f u=0 := by
    apply (left i u (by linarith [(abs_le.mp ut).1]) hit).resolve_left
    intro eq
    have mv := (abs_le.mp ((S.speed a u T).trans (mul_le_mul_of_nonneg_left ut (S.v_nonneg a)))).1
    linarith only [eq,mv,away]
  have gap : |u-t| ≤ 1/2+e := by linarith only [uz,both.2,abs_sub_le u z t]
  have mv := (abs_le.mp ((S.speed f u t).trans (mul_le_mul_of_nonneg_left gap (S.v_nonneg f)))).1
  linarith only [zero,mv]

theorem guard_strip_limit (S : Schedule 4) (h : Patrols S) (a b m f i j : Fin 4)
    (all : ∀ l, l=i ∨ l=j ∨ l=b ∨ l=f) (ne : i≠j)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ k t, N ≤ t → S.pos k t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (right : ∀ k t, N ≤ t → S.pos k t=S.L → S.pos b t=S.L ∨ S.pos f t=S.L)
    (pair : S.v i+S.v j=S.v a+S.v m)
    (gain : (S.v a+S.v b+S.v m+S.v f)/2 < S.L)
    (R η : ℝ) (rn : 0 ≤ R) (rh : R ≤ 1/2) (en : 0 ≤ η) (eh : η ≤ 1/2)
    (reach : (1-η)*S.v f < S.L)
    (first : S.v i*(3/2-R)+(S.v f+S.v b)/2 < S.L)
    (second : S.v j*(1/2+R)+(S.v f+S.v b)/2 < S.L)
    (T : ℝ) (late : N+3 ≤ T) : S.pos a T ≤ S.v a*(2-R+η) := by
  by_contra! away
  let X := max ((S.v i+S.v j)/2) (max (S.v i*(3/2-R)) (S.v j*(1/2+R)))
  have width : X < S.L-(S.v f+S.v b)/2 :=
    max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have xn : 0 ≤ X := le_trans (by linarith [S.v_nonneg i,S.v_nonneg j] : 0 ≤ (S.v i+S.v j)/2)
    (le_max_left ..)
  obtain ⟨x,xl,xh⟩ := exists_between (show S.v f/2 < S.L-S.v b/2-X by linarith)
  obtain ⟨y,yl,yh⟩ := exists_between (show x+X < S.L-S.v b/2 by linarith)
  have cover (k u) (near : |u-T| ≤ 3/2-R) (mid : S.pos k u∈Icc x y) : k=i ∨ k=j := by
    have limit := companion_reach S h a f N nn left T (2-R+η)
    rcases all k with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · subst k
      obtain ⟨l,v,hv,hit⟩ := h S.L ⟨S.L_nonneg b,le_rfl⟩ (u+1/2) (by linarith [(abs_le.mp near).1])
      have vu : |v-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
      have vt : |v-T| ≤ 2-R := by linarith only [abs_sub_le v u T,vu,near]
      have full : S.pos b v=S.L := by
        apply (right l v (by linarith [(abs_le.mp vt).1]) hit).resolve_right
        have lo := limit v (1/2-η) (by linarith) (by linarith) away (by linarith) (by linarith)
        intro eq
        linarith only [reach,lo,eq]
      have mv := (abs_le.mp ((S.speed b v u).trans (mul_le_mul_of_nonneg_left vu (S.v_nonneg b)))).2
      linarith only [mid.2,full,mv,yh]
    · subst k
      have lo := limit u 0 (by linarith) (by linarith) away le_rfl (by linarith)
      linarith only [lo,mid.1,xl]
  have bound := two_agent_strip S (h.through (T+2)).closed i j ne _ _ T R x y
    (by linarith) (by linarith) rfl rfl rn rh (by linarith [S.v_nonneg f]) (by linarith [S.v_nonneg b]) cover
  exact (show X < y-x by linarith).not_ge bound

theorem guard_strip_clearance (S : Schedule 4) (h : Patrols S) (a b m f : Fin 4)
    (all : ∀ l, l=a ∨ l=m ∨ l=b ∨ l=f) (ne : a≠m)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ k t, N ≤ t → S.pos k t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (right : ∀ k t, N ≤ t → S.pos k t=S.L → S.pos b t=S.L ∨ S.pos f t=S.L)
    (gain : (S.v a+S.v b+S.v m+S.v f)/2 < S.L)
    (R η : ℝ) (rn : 0 ≤ R) (rh : R ≤ 1/2) (en : 0 ≤ η) (eh : η ≤ 1/2)
    (reach : (1-η)*S.v f < S.L)
    (room : max (S.v a) (S.v m)*(1/2+R)+(S.v f+S.v b)/2 < S.L)
    (T : ℝ) (late : N+3 ≤ T) : S.pos a T ≤ S.v a*(2-R+η) := by
  obtain ⟨i,j,ij,order,eq,high,cover⟩ :
      ∃ i j, i≠j ∧ S.v i ≤ S.v j ∧ S.v i+S.v j=S.v a+S.v m ∧
        S.v j=max (S.v a) (S.v m) ∧ ∀ l,l=i ∨ l=j ∨ l=b ∨ l=f := by
    rcases le_total (S.v a) (S.v m) with l | r
    · exact ⟨a,m,ne,l,rfl,(max_eq_right l).symm,all⟩
    · exact ⟨m,a,ne.symm,r,add_comm ..,(max_eq_left r).symm,fun l => by have := all l; tauto⟩
  let q := S.v i/(2*S.v j)
  have small : q ≤ 1/2 ∧ S.v j*q=S.v i/2 := by
    rcases (S.v_nonneg j).eq_or_lt with z | pos
    · have l : S.v i=0 := by linarith [S.v_nonneg i]
      norm_num [q,l]
    · refine ⟨(div_le_iff₀ (by linarith : 0 < 2*S.v j)).mpr (by linarith),?_⟩
      dsimp [q]; field_simp
  have cheap : S.v i*(3/2-q) ≤ (S.v i+S.v j)/2 := by
    rcases (S.v_nonneg j).eq_or_lt with z | pos
    · have l : S.v i=0 := by linarith [S.v_nonneg i]
      rw [l,← z]; norm_num
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [sq_nonneg (S.v i-S.v j),congrArg (fun z : ℝ => S.v i*z) small.2]
  refine (guard_strip_limit S h a b m f i j cover ij N nn left right eq gain
    (max R q) η (rn.trans (le_max_left ..)) (max_le rh small.1) en eh reach ?_ ?_ T late).trans
      (mul_le_mul_of_nonneg_left (by linarith [le_max_left R q]) (S.v_nonneg a))
  · have le := mul_le_mul_of_nonneg_left (show 3/2-max R q ≤ 3/2-q by linarith [le_max_right R q]) (S.v_nonneg i)
    linarith only [le,cheap,eq,gain]
  · rw [←high] at room
    rcases max_choice R q with e | e <;> rw [e]
    · exact room
    · linarith only [small.2,eq,gain]

theorem guard_at_most_twice (S : Schedule 4) (h : Patrols S) (a b m f : Fin 4)
    (all : ∀ l, l=a ∨ l=m ∨ l=b ∨ l=f) (ne : a≠m)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ k t, N ≤ t → S.pos k t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (right : ∀ k t, N ≤ t → S.pos k t=S.L → S.pos b t=S.L ∨ S.pos f t=S.L)
    (gain : (S.v a+S.v b+S.v m+S.v f)/2 < S.L) (long : S.v f < S.L)
    (T : ℝ) (late : N+3 ≤ T) : S.pos a T ≤ 2*S.v a := by
  have room : max (S.v a) (S.v m)*(1/2+0)+(S.v f+S.v b)/2 < S.L := by
    rw [max_def]; split <;> linarith [S.v_nonneg a,S.v_nonneg m]
  linarith only [guard_strip_clearance S h a b m f all ne N nn left right gain 0 0
    le_rfl (by norm_num) le_rfl (by norm_num) (by linarith) room T late]

theorem guard_linear_budget (S : Schedule 4) (h : Patrols S) (a b m f : Fin 4)
    (all : ∀ l, l=a ∨ l=m ∨ l=b ∨ l=f) (ne : a≠m)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ k t, N ≤ t → S.pos k t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (right : ∀ k t, N ≤ t → S.pos k t=S.L → S.pos b t=S.L ∨ S.pos f t=S.L)
    (U : ℝ) (part : (S.v a+S.v b+S.v m+S.v f)/2 ≤ U) (gain : U < S.L)
    (long : S.v f ≤ U) (order : S.v m ≤ S.v a) (pos : 0 < S.v a)
    (T : ℝ) (late : N+3 ≤ T) :
    S.pos a T ≤ max (3*S.v a/2) (5*S.v a/2+(S.v b+S.v f)/2-U) := by
  let R := min (1/2) ((U-(S.v b+S.v f)/2-S.v a/2)/S.v a)
  have rn : 0 ≤ R := le_min (by norm_num) (div_nonneg (by linarith [S.v_nonneg m]) pos.le)
  have rh : R ≤ 1/2 := min_le_left ..
  have price := mul_le_mul_of_nonneg_right
    (show R ≤ (U-(S.v b+S.v f)/2-S.v a/2)/S.v a from min_le_right ..) pos.le
  rw [div_mul_cancel₀ _ pos.ne'] at price
  have room : max (S.v a) (S.v m)*(1/2+R)+(S.v f+S.v b)/2 < S.L := by
    rw [max_eq_left order]; linarith
  have bound := guard_strip_clearance S h a b m f all ne N nn left right (part.trans_lt gain)
    R 0 rn rh le_rfl (by norm_num) (by linarith) room T late
  apply bound.trans
  rw [mul_add,mul_sub,mul_comm (S.v a) R]
  dsimp only [R]; rw [min_def]; split
  · apply le_trans _ (le_max_left ..); linarith
  · rw [div_mul_cancel₀ _ pos.ne']; apply le_trans _ (le_max_right ..); linarith

theorem guard_strip_roster_bound (S : Schedule 4) (h : Patrols S) (a b m f : Fin 4)
    (all : ∀ i,i=a ∨ i=b ∨ i=m ∨ i=f) (comp : ({a,m,f} : Finset (Fin 4))ᶜ={b})
    (mf : m≠f) (cap : ∀ i,S.v i ≤ S.v f) (fp : 0 < S.v f)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (right : ∀ i t, N ≤ t → S.pos i t=S.L → S.pos b t=S.L ∨ S.pos f t=S.L)
    (gain : (∑ i,S.v i)/2 < S.L) (A B : ℝ)
    (lo : ∀ t,N+3 ≤ t → S.pos a t ≤ A) (hi : ∀ t,N+3 ≤ t → S.L-S.pos b t ≤ B) :
    S.L ≤ max ((max (S.v f/2) (2*atlasHarmonic (S.v m) (S.v f)))+
      atlasHarmonic (S.v a) (S.v f)+atlasHarmonic (S.v b) (S.v f))
      (max (A+atlasHarmonic (S.v b) (S.v f)) (B+atlasHarmonic (S.v a) (S.v f))) := by
  by_contra! extra
  simp only [max_lt_iff] at extra
  obtain ⟨central,la,lb⟩ := extra
  let K := max (S.v f/2) (2*atlasHarmonic (S.v m) (S.v f))
  let Y := atlasHarmonic (S.v b) (S.v f)
  have yn : 0 ≤ Y := div_nonneg (mul_nonneg (S.v_nonneg b) fp.le) (add_nonneg (S.v_nonneg b) fp.le)
  obtain ⟨x,high,room⟩ := exists_between (lt_min
    (show atlasHarmonic (S.v a) (S.v f) < S.L-K-Y by dsimp [K,Y]; linarith)
    (show atlasHarmonic (S.v a) (S.v f) < S.L-B by linarith))
  have cx := room.trans_le (min_le_left ..)
  have dx := room.trans_le (min_le_right ..)
  have price : K ≤ max K (A-x) := le_max_left ..
  obtain ⟨u,late,z⟩ := shared_at_zero S h f a N gain (fun i t ht h0 => (left i t ht h0).symm) (N+5)
  obtain ⟨w,uw,e⟩ := shared_at_zero S.reflect h.reflect f b N gain (by
    intro i t ht hit
    change S.L-S.pos i t=0 at hit
    change S.L-S.pos f t=0 ∨ S.L-S.pos b t=0
    rcases right i t ht (by linarith) with g | g
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)) u
  change S.L-S.pos f w=0 at e
  have reach := harmonic_team_strip S h a b m f all comp mf cap fp N nn left _ x price high (by
    change x+max K (A-x)+Y < S.L
    change A+Y < S.L at la
    rw [max_def]; split <;> linarith)
    (fun t ht => by linarith [lo t ht,le_max_right K (A-x)])
    (fun t ht => by linarith [hi t ht]) u w late uw z
  linarith only [reach,yn,e,cx,show S.v f/2 ≤ K from le_max_left ..]

end Patrolling
