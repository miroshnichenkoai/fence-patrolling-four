import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric8

private def cap : CenteredBox 4 := ![(1,15),(0,15),(1,16),(0,16)]

def pos (i : Fin 1) (j : Fin 9) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,4,4,6]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 17) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 17) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,16,16],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,16,16,16,16],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,16,16,16,16],
    #[5,7,7,9,9,11,11,13,13,15,15,16,16,16,16,16,16]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[1,2,2,3]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 17) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15],
    #[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15],
    #[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 17) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,16,16],
    #[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,16,16],
    #[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,16,16],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,16,16,16,16]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 8 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 8 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 8 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 6 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 4 ![.empty, node6, node3, node4]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .ask 3 ![node8, .empty, .empty, node4]

private def node10 : MidTree 4 := .endState node9

private def node11 : MidTree 4 := .endState node0

private def node12 : MidTree 4 := .ask 6 ![.empty, .empty, node11, .empty]

private def node13 : MidTree 4 := .endState node12

private def node14 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node13]

private def node15 : MidTree 4 := .endState node14

private def node16 : MidTree 4 := .ask 2 ![.empty, node15, .empty, node13]

private def node17 : MidTree 4 := .split 1 3 node16 node1

private def node18 : MidTree 4 := .ask 2 ![.empty, node4, .empty, .empty]

private def node19 : MidTree 4 := .split 3 11 node17 node18

private def node20 : MidTree 4 := .split 1 7 node19 node1

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .ask 3 ![node21, node4, .empty, .empty]

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .ask 6 ![.empty, node10, .empty, node23]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .ask 8 ![.empty, .empty, node25, .empty]

private def node27 : MidTree 4 := .ask 2 ![.empty, node3, .empty, node11]

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .ask 4 ![.empty, node3, node28, node11]

private def node30 : MidTree 4 := .endState node29

private def node31 : MidTree 4 := .ask 5 ![node30, .empty, .empty, node11]

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .endState node18

private def node34 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node33]

private def node35 : MidTree 4 := .endState node34

private def node36 : MidTree 4 := .ask 6 ![.empty, .empty, node35, node33]

private def node37 : MidTree 4 := .split 2 12 node0 node36

private def node38 : MidTree 4 := .split 1 3 node37 node37

private def node39 : MidTree 4 := .split 3 4 node12 node38

private def node40 : MidTree 4 := .split 2 8 node0 node39

private def node41 : MidTree 4 := .endState node40

private def node42 : MidTree 4 := .ask 5 ![node41, .empty, node11, .empty]

private def node43 : MidTree 4 := .endState node42

private def node44 : MidTree 4 := .ask 2 ![.empty, .empty, node32, node43]

private def node45 : MidTree 4 := .endState node44

private def node46 : MidTree 4 := .ask 3 ![.empty, .empty, node3, node4]

private def node47 : MidTree 4 := .endState node46

private def node48 : MidTree 4 := .ask 6 ![.empty, node47, node35, .empty]

private def node49 : MidTree 4 := .endState node48

private def node50 : MidTree 4 := .split 3 5 node0 node1

private def node51 : MidTree 4 := .split 3 6 node0 node1

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .ask 6 ![.empty, .empty, node52, node4]

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 4 ![.empty, node54, .empty, .empty]

private def node56 : MidTree 4 := .midState node1

private def node57 : MidTree 4 := .split 3 10 node11 node56

private def node58 : MidTree 4 := .split 1 4 node57 node4

private def node59 : MidTree 4 := .split 0 6 node58 node58

private def node60 : MidTree 4 := .split 1 5 node59 node4

private def node61 : MidTree 4 := .split 3 8 node11 node60

private def node62 : MidTree 4 := .split 1 7 node61 node4

private def node63 : MidTree 4 := .split 3 5 node11 node62

private def node64 : MidTree 4 := .ask 6 ![.empty, .empty, node63, .empty]

private def node65 : MidTree 4 := .ask 4 ![.empty, node6, .empty, node4]

private def node66 : MidTree 4 := .split 1 8 node64 node65

private def node67 : MidTree 4 := .split 3 2 node55 node66

private def node68 : MidTree 4 := .split 1 10 node67 node65

private def node69 : MidTree 4 := .split 2 12 node0 node68

private def node70 : MidTree 4 := .split 3 5 node69 node1

private def node71 : MidTree 4 := .split 2 8 node50 node70

private def node72 : MidTree 4 := .endState node71

private def node73 : MidTree 4 := .split 0 9 node50 node50

private def node74 : MidTree 4 := .endState node73

private def node75 : MidTree 4 := .ask 3 ![node72, .empty, node74, node4]

private def node76 : MidTree 4 := .endState node75

private def node77 : MidTree 4 := .ask 5 ![node49, node76, node11, .empty]

private def node78 : MidTree 4 := .endState node77

private def node79 : MidTree 4 := .ask 0 ![.empty, node45, .empty, node78]

private def node80 : MidTree 4 := .split 0 8 node26 node79

private def node81 : MidTree 4 := .split 2 8 node0 node80

private def node82 : MidTree 4 := .split 3 6 node48 node1

private def node83 : MidTree 4 := .split 2 8 node51 node82

private def node84 : MidTree 4 := .endState node83

private def node85 : MidTree 4 := .split 3 7 node0 node1

private def node86 : MidTree 4 := .endState node85

private def node87 : MidTree 4 := .ask 6 ![.empty, .empty, node86, node4]

private def node88 : MidTree 4 := .endState node87

private def node89 : MidTree 4 := .ask 4 ![.empty, node88, .empty, node4]

private def node90 : MidTree 4 := .split 1 8 node12 node89

private def node91 : MidTree 4 := .split 3 2 node55 node90

private def node92 : MidTree 4 := .split 1 10 node91 node89

private def node93 : MidTree 4 := .split 2 12 node0 node92

private def node94 : MidTree 4 := .split 1 7 node57 node4

private def node95 : MidTree 4 := .split 3 6 node11 node94

private def node96 : MidTree 4 := .ask 6 ![.empty, .empty, node95, node56]

private def node97 : MidTree 4 := .split 1 8 node96 node65

private def node98 : MidTree 4 := .split 1 10 node97 node65

private def node99 : MidTree 4 := .split 2 12 node0 node98

private def node100 : MidTree 4 := .split 3 4 node93 node99

private def node101 : MidTree 4 := .split 2 8 node0 node100

private def node102 : MidTree 4 := .split 3 8 node101 node1

private def node103 : MidTree 4 := .endState node102

private def node104 : MidTree 4 := .ask 3 ![node103, .empty, node3, node4]

private def node105 : MidTree 4 := .endState node104

private def node106 : MidTree 4 := .split 0 8 node51 node51

private def node107 : MidTree 4 := .endState node106

private def node108 : MidTree 4 := .ask 5 ![node84, node105, node107, node4]

private def node109 : MidTree 4 := .split 1 7 node81 node108

private def node110 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, .empty]

private def node111 : MidTree 4 := .split 3 8 node110 node1

private def node112 : MidTree 4 := .endState node111

private def node113 : MidTree 4 := .ask 5 ![.empty, node112, .empty, node11]

private def node114 : MidTree 4 := .endState node113

private def node115 : MidTree 4 := .ask 2 ![.empty, node15, node114, .empty]

private def node116 : MidTree 4 := .split 3 9 node0 node115

private def node117 : MidTree 4 := .endState node116

private def node118 : MidTree 4 := .split 3 9 node0 node1

private def node119 : MidTree 4 := .split 0 8 node118 node118

private def node120 : MidTree 4 := .endState node119

private def node121 : MidTree 4 := .endState node110

private def node122 : MidTree 4 := .ask 4 ![.empty, .empty, node28, node121]

private def node123 : MidTree 4 := .ask 4 ![.empty, .empty, node28, node11]

private def node124 : MidTree 4 := .midState node0

private def node125 : MidTree 4 := .split 3 6 node124 node4

private def node126 : MidTree 4 := .split 0 10 node125 node125

private def node127 : MidTree 4 := .split 2 11 node11 node126

private def node128 : MidTree 4 := .split 3 7 node127 node4

private def node129 : MidTree 4 := .split 2 9 node11 node128

private def node130 : MidTree 4 := .split 3 10 node129 node4

private def node131 : MidTree 4 := .ask 2 ![.empty, node130, .empty, .empty]

private def node132 : MidTree 4 := .split 2 8 node123 node131

private def node133 : MidTree 4 := .split 3 10 node0 node132

private def node134 : MidTree 4 := .split 1 1 node133 node133

private def node135 : MidTree 4 := .split 2 6 node122 node134

private def node136 : MidTree 4 := .split 2 8 node123 node18

private def node137 : MidTree 4 := .endState node118

private def node138 : MidTree 4 := .ask 2 ![.empty, node137, .empty, node11]

private def node139 : MidTree 4 := .endState node138

private def node140 : MidTree 4 := .ask 4 ![.empty, .empty, node139, .empty]

private def node141 : MidTree 4 := .split 3 14 node136 node140

private def node142 : MidTree 4 := .split 1 1 node141 node141

private def node143 : MidTree 4 := .split 2 6 node122 node142

private def node144 : MidTree 4 := .split 3 12 node135 node143

private def node145 : MidTree 4 := .split 1 3 node144 node1

private def node146 : MidTree 4 := .split 1 7 node145 node1

private def node147 : MidTree 4 := .split 3 8 node0 node146

private def node148 : MidTree 4 := .endState node147

private def node149 : MidTree 4 := .ask 5 ![node148, node3, .empty, node11]

private def node150 : MidTree 4 := .endState node149

private def node151 : MidTree 4 := .ask 3 ![node117, node120, node150, node11]

private def node152 : MidTree 4 := .endState node115

private def node153 : MidTree 4 := .split 1 1 node132 node132

private def node154 : MidTree 4 := .split 3 13 node153 node140

private def node155 : MidTree 4 := .split 2 6 node122 node154

private def node156 : MidTree 4 := .split 1 3 node155 node1

private def node157 : MidTree 4 := .split 3 10 node0 node156

private def node158 : MidTree 4 := .split 3 10 node0 node1

private def node159 : MidTree 4 := .split 1 7 node157 node158

private def node160 : MidTree 4 := .endState node159

private def node161 : MidTree 4 := .split 0 8 node158 node158

private def node162 : MidTree 4 := .endState node161

private def node163 : MidTree 4 := .ask 5 ![node160, node162, .empty, node11]

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .ask 3 ![node152, node4, node164, .empty]

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node166]

private def node168 : MidTree 4 := .endState node167

private def node169 : MidTree 4 := .ask 2 ![.empty, node3, node114, node11]

private def node170 : MidTree 4 := .split 2 8 node169 node19

private def node171 : MidTree 4 := .split 1 7 node170 node1

private def node172 : MidTree 4 := .endState node171

private def node173 : MidTree 4 := .split 3 8 node110 node145

private def node174 : MidTree 4 := .split 1 7 node173 node2

private def node175 : MidTree 4 := .endState node174

private def node176 : MidTree 4 := .ask 5 ![node175, node3, .empty, node11]

private def node177 : MidTree 4 := .endState node176

private def node178 : MidTree 4 := .ask 3 ![node172, node4, node177, .empty]

private def node179 : MidTree 4 := .endState node178

private def node180 : MidTree 4 := .ask 6 ![.empty, .empty, node168, node179]

private def node181 : MidTree 4 := .ask 0 ![.empty, node45, .empty, .empty]

private def node182 : MidTree 4 := .split 0 8 node180 node181

private def node183 : MidTree 4 := .split 2 8 node151 node182

private def node184 : MidTree 4 := .split 1 7 node183 node1

private def node185 : MidTree 4 := .split 3 8 node109 node184

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 8 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 8)
    (branch : ∀ i : Fin 4, let e := expand 0 0 b
      if (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 then
        checked (ch i) n (some (j,expand j 1 b)) (e.pin i (2*x)) else True) :
    checked (.askAt j x ch) (n+1) none b := by
  apply Bool.and_eq_true_iff.mpr; refine ⟨decide_eq_true hx,List.all_eq_true.mpr ?_⟩
  intro i _; specialize branch i; dsimp only at branch
  by_cases ok : ((expand 0 0 b) i).1 ≤ 2*x ∧ 2*x ≤ ((expand 0 0 b) i).2
  · simpa only [ite_eq_left ok,checked] using branch
  · simp only [ite_eq_right ok]

set_option maxHeartbeats 0 in
private theorem piece0 : checked node0 7 none ![(1,15),(0,7),(1,8),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node26 7 none ![(1,8),(0,7),(9,16),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node45 6 (some (0,![(7,15),(0,9),(7,16),(0,11)])) ![(7,15),(0,0),(5,16),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node49 5 (some (0,![(5,15),(0,13),(3,16),(0,3)])) ![(10,10),(0,15),(1,16),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node76 5 (some (0,![(5,15),(0,13),(3,16),(0,3)])) ![(5,15),(10,10),(1,16),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node11 5 (some (0,![(5,15),(0,13),(3,16),(0,3)])) ![(5,15),(0,15),(10,10),(0,5)] := by decide

private theorem piece6 : checked node77 6 none ![(7,15),(0,11),(5,16),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece4 (by decide) (by decide)
  · exact transfer piece5 (by decide) (by decide)
  · trivial

private theorem piece7 : checked node78 6 (some (0,![(7,15),(0,9),(7,16),(0,11)])) ![(7,15),(0,11),(5,16),(0,0)] := endPiece (transfer piece6 (by decide) (by decide))

private theorem piece8 : checked node79 7 none ![(9,15),(0,7),(9,16),(0,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece2 (by decide) (by decide)
  · trivial
  · exact transfer piece7 (by decide) (by decide)

private theorem piece9 : checked node80 7 none ![(1,15),(0,7),(9,16),(0,8)] := splitPiece (transfer piece1 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

private theorem piece10 : checked node81 7 none ![(1,15),(0,7),(1,16),(0,8)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece11 : checked node84 6 (some (0,![(1,15),(7,15),(1,16),(0,11)])) ![(10,10),(5,15),(1,16),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece12 : checked node105 6 (some (0,![(1,15),(7,15),(1,16),(0,11)])) ![(1,15),(10,10),(1,16),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece13 : checked node107 6 (some (0,![(1,15),(7,15),(1,16),(0,11)])) ![(1,15),(5,15),(10,10),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node4 6 (some (0,![(1,15),(7,15),(1,16),(0,11)])) ![(1,15),(5,15),(1,16),(10,10)] := by decide

private theorem piece15 : checked node108 7 none ![(1,15),(8,15),(1,16),(0,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece11 (by decide) (by decide)
  · exact transfer piece12 (by decide) (by decide)
  · exact transfer piece13 (by decide) (by decide)
  · exact transfer piece14 (by decide) (by decide)

private theorem piece16 : checked node109 7 none ![(1,15),(0,15),(1,16),(0,8)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node117 6 (some (0,![(1,15),(0,9),(1,9),(5,16)])) ![(6,6),(0,11),(1,11),(3,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node120 6 (some (0,![(1,15),(0,9),(1,9),(5,16)])) ![(1,15),(6,6),(1,11),(3,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node0 5 none ![(10,10),(0,15),(3,9),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece20 : checked node135 5 none ![(10,10),(0,3),(3,9),(9,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece21 : checked node143 5 none ![(10,10),(0,3),(3,9),(13,16)] := by decide

private theorem piece22 : checked node144 5 none ![(10,10),(0,3),(3,9),(9,16)] := splitPiece (transfer piece20 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node1 5 none ![(10,10),(4,7),(3,9),(9,16)] := by decide

private theorem piece24 : checked node145 5 none ![(10,10),(0,7),(3,9),(9,16)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece23 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece25 : checked node1 5 none ![(10,10),(8,15),(3,9),(9,16)] := by decide

private theorem piece26 : checked node146 5 none ![(10,10),(0,15),(3,9),(9,16)] := splitPiece (transfer piece24 (by decide) (by decide)) (transfer piece25 (by decide) (by decide))

private theorem piece27 : checked node147 5 none ![(10,10),(0,15),(3,9),(0,16)] := splitPiece (transfer piece19 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

private theorem piece28 : checked node148 5 (some (0,![(1,15),(0,13),(5,7),(0,16)])) ![(10,10),(0,15),(3,9),(0,16)] := endPiece (transfer piece27 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece29 : checked node3 5 (some (0,![(1,15),(0,13),(5,7),(0,16)])) ![(1,15),(10,10),(3,9),(0,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece30 : checked node11 5 (some (0,![(1,15),(0,13),(5,7),(0,16)])) ![(1,15),(0,15),(3,9),(10,10)] := by decide

private theorem piece31 : checked node149 6 none ![(1,15),(0,11),(6,6),(3,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece28 (by decide) (by decide)
  · exact transfer piece29 (by decide) (by decide)
  · trivial
  · exact transfer piece30 (by decide) (by decide)

private theorem piece32 : checked node150 6 (some (0,![(1,15),(0,9),(1,9),(5,16)])) ![(1,15),(0,11),(6,6),(3,16)] := endPiece (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node11 6 (some (0,![(1,15),(0,9),(1,9),(5,16)])) ![(1,15),(0,11),(1,11),(6,6)] := by decide

private theorem piece34 : checked node151 7 none ![(1,15),(0,7),(1,8),(9,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece17 (by decide) (by decide)
  · exact transfer piece18 (by decide) (by decide)
  · exact transfer piece32 (by decide) (by decide)
  · exact transfer piece33 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece35 : checked node152 4 (some (0,![(1,13),(0,15),(7,16),(13,16)])) ![(6,6),(0,15),(5,16),(11,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node4 4 (some (0,![(1,13),(0,15),(7,16),(13,16)])) ![(1,13),(6,6),(5,16),(11,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node157 3 none ![(10,10),(0,7),(3,9),(5,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece38 : checked node158 3 none ![(10,10),(8,15),(3,9),(5,16)] := by decide

private theorem piece39 : checked node159 3 none ![(10,10),(0,15),(3,9),(5,16)] := splitPiece (transfer piece37 (by decide) (by decide)) (transfer piece38 (by decide) (by decide))

private theorem piece40 : checked node160 3 (some (0,![(1,15),(0,15),(5,7),(7,16)])) ![(10,10),(0,15),(3,9),(5,16)] := endPiece (transfer piece39 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece41 : checked node162 3 (some (0,![(1,15),(0,15),(5,7),(7,16)])) ![(1,15),(10,10),(3,9),(5,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece42 : checked node11 3 (some (0,![(1,15),(0,15),(5,7),(7,16)])) ![(1,15),(0,15),(3,9),(10,10)] := by decide

private theorem piece43 : checked node163 4 none ![(1,13),(0,15),(6,6),(11,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece40 (by decide) (by decide)
  · exact transfer piece41 (by decide) (by decide)
  · trivial
  · exact transfer piece42 (by decide) (by decide)

private theorem piece44 : checked node164 4 (some (0,![(1,13),(0,15),(7,16),(13,16)])) ![(1,13),(0,15),(6,6),(11,16)] := endPiece (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node165 5 none ![(1,11),(0,15),(9,15),(16,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece35 (by decide) (by decide)
  · exact transfer piece36 (by decide) (by decide)
  · exact transfer piece44 (by decide) (by decide)
  · trivial

private theorem piece46 : checked node166 5 (some (0,![(1,11),(0,13),(11,13),(0,16)])) ![(1,11),(0,15),(9,15),(16,16)] := endPiece (transfer piece45 (by decide) (by decide))

private theorem piece47 : checked node167 6 none ![(1,9),(0,11),(12,12),(3,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece46 (by decide) (by decide)

private theorem piece48 : checked node168 6 (some (0,![(1,9),(0,9),(7,16),(5,16)])) ![(1,9),(0,11),(12,12),(3,16)] := endPiece (transfer piece47 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece49 : checked node172 5 (some (0,![(1,11),(0,13),(3,16),(9,15)])) ![(6,6),(0,15),(1,16),(7,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece50 : checked node4 5 (some (0,![(1,11),(0,13),(3,16),(9,15)])) ![(1,11),(6,6),(1,16),(7,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece51 : checked node110 4 none ![(10,10),(0,7),(3,9),(1,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece52 : checked node135 4 none ![(10,10),(0,3),(3,9),(9,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece53 : checked node143 4 none ![(10,10),(0,3),(3,9),(13,16)] := by decide

private theorem piece54 : checked node144 4 none ![(10,10),(0,3),(3,9),(9,16)] := splitPiece (transfer piece52 (by decide) (by decide)) (transfer piece53 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece55 : checked node1 4 none ![(10,10),(4,7),(3,9),(9,16)] := by decide

private theorem piece56 : checked node145 4 none ![(10,10),(0,7),(3,9),(9,16)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

private theorem piece57 : checked node173 4 none ![(10,10),(0,7),(3,9),(1,16)] := splitPiece (transfer piece51 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node2 4 none ![(10,10),(8,15),(3,9),(1,16)] := by decide

private theorem piece59 : checked node174 4 none ![(10,10),(0,15),(3,9),(1,16)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

private theorem piece60 : checked node175 4 (some (0,![(1,13),(0,15),(5,7),(3,16)])) ![(10,10),(0,15),(3,9),(1,16)] := endPiece (transfer piece59 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece61 : checked node3 4 (some (0,![(1,13),(0,15),(5,7),(3,16)])) ![(1,13),(10,10),(3,9),(1,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece62 : checked node11 4 (some (0,![(1,13),(0,15),(5,7),(3,16)])) ![(1,13),(0,15),(3,9),(10,10)] := by decide

private theorem piece63 : checked node176 5 none ![(1,11),(0,15),(6,6),(7,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece60 (by decide) (by decide)
  · exact transfer piece61 (by decide) (by decide)
  · trivial
  · exact transfer piece62 (by decide) (by decide)

private theorem piece64 : checked node177 5 (some (0,![(1,11),(0,13),(3,16),(9,15)])) ![(1,11),(0,15),(6,6),(7,16)] := endPiece (transfer piece63 (by decide) (by decide))

private theorem piece65 : checked node178 6 none ![(1,9),(0,11),(5,16),(12,12)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece49 (by decide) (by decide)
  · exact transfer piece50 (by decide) (by decide)
  · exact transfer piece64 (by decide) (by decide)
  · trivial

private theorem piece66 : checked node179 6 (some (0,![(1,9),(0,9),(7,16),(5,16)])) ![(1,9),(0,11),(5,16),(12,12)] := endPiece (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node180 7 none ![(1,8),(0,7),(9,16),(9,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece48 (by decide) (by decide)
  · exact transfer piece66 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece68 : checked node181 7 none ![(9,15),(0,7),(9,16),(9,16)] := by decide

private theorem piece69 : checked node182 7 none ![(1,15),(0,7),(9,16),(9,16)] := splitPiece (transfer piece67 (by decide) (by decide)) (transfer piece68 (by decide) (by decide))

private theorem piece70 : checked node183 7 none ![(1,15),(0,7),(1,16),(9,16)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece69 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece71 : checked node1 7 none ![(1,15),(8,15),(1,16),(9,16)] := by decide

private theorem piece72 : checked node184 7 none ![(1,15),(0,15),(1,16),(9,16)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node185 7 none ![(1,15),(0,15),(1,16),(0,16)] := splitPiece (transfer piece16 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

private theorem dead : checked node185 7 none (cap) := transfer piece73 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![2,4,4,6] : Fin 4 → ℝ) i) : 2*L ≤ 16*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<8) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node185 7 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(4/1:ℝ)*a ∨ U<(2/1:ℝ)*c ∨ U<(4/3:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/16) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric8

end Patrolling
