import Bound.GuardPassageLimit
import Bound.ProbeRosters

namespace Patrolling

open Set

private theorem clamp_to_block (u v t e : ℝ) (span : u+1 < v)
    (hi : e ≤ 1/2) (early : u-1/2+e ≤ t) (late : t ≤ v+1/2-e) :
    ∃ z ∈ Icc (u+1/2) (v-1/2), |t-z| ≤ 1-e := by
  refine ⟨max (u+1/2) (min t (v-1/2)),?_,?_⟩
  · exact ⟨le_max_left ..,max_le (by linarith) (min_le_right ..)⟩
  · rw [abs_le,max_def,min_def]
    split_ifs <;> constructor <;> linarith

private theorem pinned_crossing_limit (S : Schedule 4) (h : Patrols S) (m f l r : Fin 4)
    (all : ∀ i, i=m ∨ i=f ∨ i=l ∨ i=r) (total : ∑ i,S.v i=S.v m+S.v f+S.v l+S.v r)
    (positive : 0 < S.v f) (order : S.v m ≤ S.v f)
    (lf : S.v f ≤ S.v l) (rf : S.v f ≤ S.v r)
    (u v : ℝ) (un : 4 ≤ u) (span : u+1 < v) (zu : S.pos f u=0) (fv : S.pos f v=S.L)
    (clean : ∀ w∈Ioo u v, S.pos f w ≠ 0 ∧ S.pos f w ≠ S.L)
    (off : ∀ w, u-1/2 ≤ w → S.pos m w ≠ 0 ∧ S.pos m w ≠ S.L)
    (pins : ∀ y ∈ Ioo (u+1/2) (v-1/2), S.pos l y ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r y)
    (α β : ℝ) (al : 0 ≤ α) (ah : α ≤ 1/2) (bl : 0 ≤ β) (bh : β ≤ 1/2)
    (first : (1+α)*S.v f+S.v l/2 < S.L) (last : (1+β)*S.v f+S.v r/2 < S.L)
    (both : (2+α+β)*S.v f < S.L+(S.v m+S.v f)/2)
    (leftShort : (3/2-β)*S.v l < S.L) (rightShort : (3/2-α)*S.v r < S.L) :
    S.L ≤ (∑ i,S.v i)/2 := by
  have closed : Icc (u+1/2) (v-1/2) ⊆
      {y | S.pos l y ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r y} := by
    rw [←closure_Ioo (by linarith : u+1/2 ≠ v-1/2)]
    exact closure_minimal (fun y hy => pins y hy)
      ((isClosed_le (S.continuous_pos l) continuous_const).inter
        (isClosed_le continuous_const (S.continuous_pos r)))
  apply trimmed_guard_passage S h m f l r all total positive order lf rf u v un (by linarith)
    zu fv clean α β al ah bl bh first last both
  · intro i w lo hi hit
    rcases all i with eq|eq|eq|eq <;> rw [eq] at hit
    · exact ((off w (by linarith)).1 hit).elim
    · exact Or.inl hit
    · exact Or.inr hit
    obtain ⟨z,hz,near⟩ := clamp_to_block u v w α span ah (by linarith) hi
    have mv := (abs_le.mp ((S.speed r w z).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg r)))).1
    linarith [(closed hz).2]
  · intro i w lo hi hit
    rcases all i with eq|eq|eq|eq <;> rw [eq] at hit
    · exact ((off w (by linarith)).2 hit).elim
    · exact Or.inl hit
    · obtain ⟨z,hz,near⟩ := clamp_to_block u v w β span bh lo (by linarith)
      have mv := (abs_le.mp ((S.speed l w z).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg l)))).2
      linarith [(closed hz).1]
    exact Or.inr hit

set_option maxHeartbeats 1600000 in
theorem equal_middle_no_crossing (S : Schedule 4) (h : Patrols S) (m f l r : Fin 4)
    (all : ∀ i, i=m ∨ i=f ∨ i=l ∨ i=r) (total : ∑ i,S.v i=S.v m+S.v f+S.v l+S.v r)
    (positive : 0 < S.v f) (order : S.v m ≤ S.v f)
    (eq : S.v f = S.v l) (rf : S.v f ≤ S.v r)
    (gain : (∑ i,S.v i)/2 < S.L) (short : S.v r < S.L)
    (space : ∃ α ∈ Icc (0:ℝ) (1/2), (3/2+α)*S.v f < S.L ∧ (3/2-α)*S.v r < S.L)
    (N : ℝ) (off : ∀ w, N ≤ w → S.pos m w≠0 ∧ S.pos m w≠S.L)
    (s t : ℝ) (late : max N 0+4 ≤ s) (st : s ≤ t) (z : S.pos f s=0) (far : S.pos f t=S.L) :
    False := by
  have mn := S.v_nonneg m
  have len : (S.v m+S.v f+S.v l+S.v r)/2 < S.L := by rwa [←total]
  obtain ⟨u,v,su,uv,_,zu,fv,clean⟩ := clean_guard_passage S f s t st z far (by linarith)
  have span : u+1 < v := by
    have move := S.speed f v u
    rw [zu,fv,sub_zero,abs_of_pos (show 0 < S.L by linarith),abs_of_pos (sub_pos.mpr uv)] at move
    by_contra! no
    linarith [mul_le_mul_of_nonneg_left (show v-u ≤ 1 by linarith) positive.le]
  have un : 4 ≤ u := by linarith [le_max_right N (0:ℝ)]
  have miss (w) (lo : u-1/2 ≤ w) := off w (by linarith [le_max_left N (0:ℝ)])
  have choices (i w) (hw : w∈Ioo u v) (hit : S.pos i w=0 ∨ S.pos i w=S.L) : i=l ∨ i=r := by
    rcases all i with e|e|e|e <;> rw [e] at hit
    · have h0 := miss w (by linarith [hw.1])
      exact (hit.elim h0.1 h0.2).elim
    · exact (hit.elim (clean w hw).1 (clean w hw).2).elim
    · exact Or.inl e
    · exact Or.inr e
  obtain ⟨α,⟨al,ah⟩,first,last⟩ := space
  have side : (3/2+α)*S.v l < S.L := eq ▸ first
  apply gain.not_ge
  rcases only_two_guard_pins S h l r (by linarith) short u v (by linarith) choices with pins|pins
  · apply pinned_crossing_limit S h m f l r all total positive order eq.le rf
      u v un span zu fv clean miss pins α 0 <;> linarith
  · have swapped (i) : i=m ∨ i=f ∨ i=r ∨ i=l := by have := all i; tauto
    apply pinned_crossing_limit S h m f r l swapped (by rw [total]; ring) positive order rf eq.le
      u v un span zu fv clean miss pins 0 α <;> linarith

theorem middle_witness_of_absence (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (vel : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : (a+2*c+d)/2 < S.L) (short : d < S.L)
    (space : ∃ α ∈ Icc (0:ℝ) (1/2), (3/2+α)*c < S.L ∧ (3/2-α)*d < S.L)
    (N : ℝ) (off : ∀ t, N ≤ t → S.pos 0 t≠0 ∧ S.pos 0 t≠S.L) :
    EndpointWitness ![a,b,c,d] S.L 1 2 := by
  let v : Fin 4 → ℝ := ![a,c,c,d]
  have larger (i) : S.v i ≤ v i := by rw [vel]; fin_cases i <;> simp [v,bc]
  let T : Schedule 4 := { S with
    v := v
    speed := fun i u w => (S.speed i u w).trans (mul_le_mul_of_nonneg_right (larger i) (abs_nonneg _)) }
  have pat : Patrols T := h
  have above : (∑ i,T.v i)/2 < T.L := by
    change (∑ i,v i)/2 < S.L
    rw [Fin.sum_univ_four]
    change (a+c+c+d)/2 < S.L
    linarith
  let M := max N 0+4
  have mn : N ≤ M := by dsimp [M]; linarith [le_max_left N (0:ℝ)]
  have no (R : Schedule 4) (hr : Patrols R) (vr : R.v=v) (len : R.L=S.L)
      (miss : ∀ t, N ≤ t → R.pos 0 t≠0 ∧ R.pos 0 t≠R.L)
      (i : Fin 4) (mid : i=1 ∨ i=2) (s t : ℝ) (late : M ≤ s)
      (st : s ≤ t) (zero : R.pos i s=0) (full : R.pos i t=R.L) : False := by
    have cp : 0 < c := ap.trans_le (ab.trans bc)
    have better : (∑ i,R.v i)/2 < R.L := by rw [vr,len]; exact above
    rcases mid with rfl|rfl
    · exact equal_middle_no_crossing R hr 0 1 2 3 (by decide) (Fin.sum_univ_four _)
        (by simpa [vr,v] using cp) (by simpa [vr,v] using ab.trans bc) (by simp [vr,v])
        (by simpa [vr,v] using cd) better (by simpa [vr,v,len] using short)
        (by simpa [vr,v,len] using space) N miss s t late st zero full
    · exact equal_middle_no_crossing R hr 0 2 1 3 (by decide) (by rw [Fin.sum_univ_four]; ring)
        (by simpa [vr,v] using cp) (by simpa [vr,v] using ab.trans bc) (by simp [vr,v])
        (by simpa [vr,v] using cd) better (by simpa [vr,v,len] using short)
        (by simpa [vr,v,len] using space) N miss s t late st zero full
  have rev (t) (nt : N ≤ t) : T.reflect.pos 0 t≠0 ∧ T.reflect.pos 0 t≠T.reflect.L := by
    change S.L-S.pos 0 t≠0 ∧ S.L-S.pos 0 t≠S.L
    obtain ⟨l,r⟩ := off t nt
    exact ⟨fun eq => r (by linarith),fun eq => l (by linarith)⟩
  have apart (i : Fin 4) (mid : i=1 ∨ i=2) (s t : ℝ) (ms : M ≤ s) (mt : M ≤ t)
      (z : S.pos i s=0) (e : S.pos i t=S.L) : False := by
    rcases le_total s t with st|ts
    · exact no T pat rfl rfl off i mid s t ms st z e
    exact no T.reflect pat.reflect rfl rfl rev i mid t s mt ts
      (by change S.L-S.pos i t=0; rw [e,sub_self]) (by change S.L-S.pos i s=S.L; rw [z,sub_zero])
  obtain ⟨i,s,ms,zi,ni⟩ := twoAtEnd0_four T pat above M 3
  obtain ⟨j,t,mt,ej,nj⟩ := twoAtEnd0_four T.reflect pat.reflect above M 3
  change S.pos i s=0 at zi
  change S.L-S.pos j t=0 at ej
  have full : S.pos j t=S.L := by linarith
  have ni0 : i≠0 := by rintro rfl; exact (off s (mn.trans ms)).1 zi
  have nj0 : j≠0 := by rintro rfl; exact (off t (mn.trans mt)).2 full
  have diff : i≠j := by rintro rfl; exact apart i (by omega) s t ms mt zi full
  have left (k u) (mu : M ≤ u) (hit : S.pos k u=0) : k=i ∨ k=3 := by
    have nk : k≠0 := by rintro rfl; exact (off u (mn.trans mu)).1 hit
    have neq : k≠j := by rintro rfl; exact apart k (by omega) u t mu mt hit full
    omega
  have right (k u) (mu : M ≤ u) (hit : S.pos k u=S.L) : k=j ∨ k=3 := by
    have nk : k≠0 := by rintro rfl; exact (off u (mn.trans mu)).2 hit
    have neq : i≠k := by intro eq; subst k; exact apart i (by omega) s u ms mu zi hit
    omega
  have nonneg : 0 ≤ M := by dsimp [M]; linarith [le_max_right N (0:ℝ)]
  rcases (show (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨S,M,h,vel,rfl,nonneg,left,right⟩
  exact ⟨S.reflect,M,h.reflect,vel,rfl,nonneg,
    fun k w late hit => right k w late (by change S.L-S.pos k w=0 at hit; linarith),
    fun k w late hit => left k w late (by change S.L-S.pos k w=S.L at hit; linarith)⟩

end Patrolling
