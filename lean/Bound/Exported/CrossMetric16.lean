import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace CrossMetric16

private def cap : CenteredBox 4 := ![(0,31),(1,31),(1,32),(0,32)]

def pos (i : Fin 1) (j : Fin 17) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,6,10,14]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32,32,32,32,32],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32,32,32,32,32,32,32,32,32],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32,32,32,32,32,32,32,32,32,32,32,32,32]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[1,3,5,7]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32,32,32],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32,32,32,32,32],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,32,32,32,32,32,32,32,32]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 16 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 16 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 16 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 7 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 10 ![.empty, node6, node3, node4]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, .empty]

private def node10 : MidTree 4 := .split 0 2 node9 node1

private def node11 : MidTree 4 := .split 3 18 node0 node10

private def node12 : MidTree 4 := .split 1 16 node11 node11

private def node13 : MidTree 4 := .split 3 26 node10 node10

private def node14 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node15 : MidTree 4 := .split 1 16 node13 node14

private def node16 : MidTree 4 := .split 3 22 node12 node15

private def node17 : MidTree 4 := .split 3 14 node0 node16

private def node18 : MidTree 4 := .endState node17

private def node19 : MidTree 4 := .midState node1

private def node20 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node21]

private def node23 : MidTree 4 := .split 3 16 node20 node1

private def node24 : MidTree 4 := .endState node23

private def node25 : MidTree 4 := .endState node0

private def node26 : MidTree 4 := .ask 1 ![node3, .empty, .empty, node25]

private def node27 : MidTree 4 := .endState node26

private def node28 : MidTree 4 := .ask 6 ![node3, .empty, node27, node25]

private def node29 : MidTree 4 := .endState node28

private def node30 : MidTree 4 := .ask 9 ![.empty, node29, .empty, node25]

private def node31 : MidTree 4 := .endState node30

private def node32 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node33 : MidTree 4 := .endState node32

private def node34 : MidTree 4 := .ask 1 ![node24, .empty, node31, node33]

private def node35 : MidTree 4 := .split 1 10 node22 node34

private def node36 : MidTree 4 := .ask 1 ![node3, .empty, node31, node25]

private def node37 : MidTree 4 := .split 1 16 node35 node36

private def node38 : MidTree 4 := .split 3 13 node32 node1

private def node39 : MidTree 4 := .split 2 7 node38 node38

private def node40 : MidTree 4 := .split 1 13 node39 node39

private def node41 : MidTree 4 := .split 3 19 node40 node1

private def node42 : MidTree 4 := .endState node41

private def node43 : MidTree 4 := .ask 1 ![node42, .empty, node31, .empty]

private def node44 : MidTree 4 := .split 1 10 node22 node43

private def node45 : MidTree 4 := .split 3 13 node0 node1

private def node46 : MidTree 4 := .split 2 7 node45 node45

private def node47 : MidTree 4 := .split 1 21 node39 node46

private def node48 : MidTree 4 := .split 3 19 node47 node1

private def node49 : MidTree 4 := .endState node48

private def node50 : MidTree 4 := .ask 1 ![node49, .empty, node31, .empty]

private def node51 : MidTree 4 := .split 1 16 node44 node50

private def node52 : MidTree 4 := .split 3 20 node37 node51

private def node53 : MidTree 4 := .endState node52

private def node54 : MidTree 4 := .ask 2 ![node19, .empty, node53, .empty]

private def node55 : MidTree 4 := .endState node54

private def node56 : MidTree 4 := .ask 11 ![.empty, .empty, node18, node55]

private def node57 : MidTree 4 := .endState node56

private def node58 : MidTree 4 := .ask 8 ![.empty, node57, node25, .empty]

private def node59 : MidTree 4 := .endState node58

private def node60 : MidTree 4 := .ask 1 ![.empty, .empty, .empty, node59]

private def node61 : MidTree 4 := .endState node60

private def node62 : MidTree 4 := .ask 10 ![.empty, .empty, node24, node4]

private def node63 : MidTree 4 := .endState node62

private def node64 : MidTree 4 := .endState node45

private def node65 : MidTree 4 := .ask 7 ![.empty, node63, node64, node4]

private def node66 : MidTree 4 := .endState node65

private def node67 : MidTree 4 := .split 0 1 node9 node1

private def node68 : MidTree 4 := .split 1 13 node67 node67

private def node69 : MidTree 4 := .split 3 17 node0 node68

private def node70 : MidTree 4 := .split 0 3 node69 node1

private def node71 : MidTree 4 := .split 1 19 node67 node67

private def node72 : MidTree 4 := .split 3 17 node0 node71

private def node73 : MidTree 4 := .split 0 3 node72 node1

private def node74 : MidTree 4 := .split 1 16 node70 node73

private def node75 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node76 : MidTree 4 := .split 1 13 node67 node75

private def node77 : MidTree 4 := .split 3 24 node76 node76

private def node78 : MidTree 4 := .split 0 3 node77 node1

private def node79 : MidTree 4 := .split 0 3 node75 node1

private def node80 : MidTree 4 := .split 1 16 node78 node79

private def node81 : MidTree 4 := .split 3 20 node74 node80

private def node82 : MidTree 4 := .split 0 7 node81 node1

private def node83 : MidTree 4 := .split 3 13 node0 node82

private def node84 : MidTree 4 := .split 0 15 node83 node45

private def node85 : MidTree 4 := .endState node84

private def node86 : MidTree 4 := .split 3 14 node32 node1

private def node87 : MidTree 4 := .split 1 10 node86 node86

private def node88 : MidTree 4 := .split 0 7 node35 node87

private def node89 : MidTree 4 := .ask 9 ![node3, node29, .empty, node25]

private def node90 : MidTree 4 := .endState node89

private def node91 : MidTree 4 := .ask 1 ![node3, .empty, node90, node25]

private def node92 : MidTree 4 := .split 1 16 node88 node91

private def node93 : MidTree 4 := .split 0 7 node44 node1

private def node94 : MidTree 4 := .ask 1 ![node49, .empty, node90, .empty]

private def node95 : MidTree 4 := .split 1 16 node93 node94

private def node96 : MidTree 4 := .split 3 20 node92 node95

private def node97 : MidTree 4 := .split 3 14 node0 node1

private def node98 : MidTree 4 := .split 1 10 node97 node97

private def node99 : MidTree 4 := .split 0 23 node87 node98

private def node100 : MidTree 4 := .split 0 23 node97 node97

private def node101 : MidTree 4 := .split 1 16 node99 node100

private def node102 : MidTree 4 := .split 3 20 node101 node1

private def node103 : MidTree 4 := .split 0 15 node96 node102

private def node104 : MidTree 4 := .endState node103

private def node105 : MidTree 4 := .ask 2 ![node19, .empty, node104, .empty]

private def node106 : MidTree 4 := .endState node105

private def node107 : MidTree 4 := .ask 11 ![node8, .empty, node85, node106]

private def node108 : MidTree 4 := .endState node107

private def node109 : MidTree 4 := .ask 8 ![node66, node108, node25, .empty]

private def node110 : MidTree 4 := .endState node109

private def node111 : MidTree 4 := .ask 0 ![node61, .empty, .empty, node110]

private def node112 : MidTree 4 := .endState node111

private def node113 : MidTree 4 := .split 3 13 node0 node81

private def node114 : MidTree 4 := .endState node113

private def node115 : MidTree 4 := .ask 11 ![.empty, .empty, node114, node55]

private def node116 : MidTree 4 := .endState node115

private def node117 : MidTree 4 := .ask 8 ![.empty, node116, node25, .empty]

private def node118 : MidTree 4 := .endState node117

private def node119 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node118]

private def node120 : MidTree 4 := .endState node119

private def node121 : MidTree 4 := .endState node97

private def node122 : MidTree 4 := .ask 11 ![.empty, node6, node121, node4]

private def node123 : MidTree 4 := .endState node122

private def node124 : MidTree 4 := .ask 10 ![node123, .empty, node25, .empty]

private def node125 : MidTree 4 := .endState node124

private def node126 : MidTree 4 := .ask 1 ![node120, .empty, .empty, node125]

private def node127 : MidTree 4 := .endState node126

private def node128 : MidTree 4 := .ask 4 ![node19, node127, .empty, .empty]

private def node129 : MidTree 4 := .endState node128

private def node130 : MidTree 4 := .ask 11 ![node8, node112, .empty, node129]

private def node131 : MidTree 4 := .endState node130

private def node132 : MidTree 4 := .ask 9 ![node24, .empty, .empty, node25]

private def node133 : MidTree 4 := .midState node132

private def node134 : MidTree 4 := .ask 1 ![node120, .empty, node133, .empty]

private def node135 : MidTree 4 := .endState node134

private def node136 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, node25]

private def node137 : MidTree 4 := .split 3 18 node0 node1

private def node138 : MidTree 4 := .endState node137

private def node139 : MidTree 4 := .ask 1 ![node138, .empty, node31, .empty]

private def node140 : MidTree 4 := .split 1 8 node136 node139

private def node141 : MidTree 4 := .split 0 7 node140 node1

private def node142 : MidTree 4 := .ask 1 ![node138, .empty, node90, .empty]

private def node143 : MidTree 4 := .split 1 16 node141 node142

private def node144 : MidTree 4 := .split 0 15 node143 node1

private def node145 : MidTree 4 := .endState node144

private def node146 : MidTree 4 := .ask 4 ![node4, node135, node145, .empty]

private def node147 : MidTree 4 := .endState node146

private def node148 : MidTree 4 := .ask 16 ![.empty, .empty, node131, node147]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 16 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 16)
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
private theorem piece0 : checked node8 11 (some (0,![(0,31),(1,31),(27,32),(0,32)])) ![(22,22),(1,31),(23,32),(0,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node18 7 (some (0,![(0,5),(13,19),(1,32),(0,23)])) ![(0,5),(11,21),(22,22),(0,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node19 6 (some (0,![(0,7),(7,25),(1,32),(15,29)])) ![(4,4),(5,27),(1,32),(9,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node37 6 none ![(0,7),(5,27),(4,4),(9,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node51 6 none ![(0,7),(5,27),(4,4),(21,32)] := by decide

private theorem piece5 : checked node52 6 none ![(0,7),(5,27),(4,4),(9,32)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece4 (by decide) (by decide))

private theorem piece6 : checked node53 6 (some (0,![(0,7),(7,25),(1,32),(15,29)])) ![(0,7),(5,27),(4,4),(9,32)] := endPiece (transfer piece5 (by decide) (by decide))

private theorem piece7 : checked node54 7 none ![(0,5),(11,21),(1,32),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece2 (by decide) (by decide)
  · trivial
  · exact transfer piece6 (by decide) (by decide)
  · trivial

private theorem piece8 : checked node55 7 (some (0,![(0,5),(13,19),(1,32),(0,23)])) ![(0,5),(11,21),(1,32),(22,22)] := endPiece (transfer piece7 (by decide) (by decide))

private theorem piece9 : checked node56 8 none ![(0,3),(16,16),(1,32),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece8 (by decide) (by decide)

private theorem piece10 : checked node57 8 (some (0,![(0,3),(7,31),(1,32),(0,9)])) ![(0,3),(16,16),(1,32),(0,15)] := endPiece (transfer piece9 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece11 : checked node25 8 (some (0,![(0,3),(7,31),(1,32),(0,9)])) ![(0,3),(5,31),(16,16),(0,15)] := by decide

private theorem piece12 : checked node58 9 none ![(0,1),(11,31),(3,32),(2,2)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece10 (by decide) (by decide)
  · exact transfer piece11 (by decide) (by decide)
  · trivial

private theorem piece13 : checked node59 9 (some (0,![(0,1),(13,31),(7,32),(0,32)])) ![(0,1),(11,31),(3,32),(2,2)] := endPiece (transfer piece12 (by decide) (by decide))

private theorem piece14 : checked node60 10 none ![(0,0),(17,27),(13,32),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece13 (by decide) (by decide)

private theorem piece15 : checked node61 10 (some (0,![(0,31),(19,25),(17,32),(0,32)])) ![(0,0),(17,27),(13,32),(0,32)] := endPiece (transfer piece14 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece16 : checked node66 9 (some (0,![(0,31),(13,31),(7,32),(0,7)])) ![(16,16),(11,31),(3,32),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece17 : checked node8 8 (some (0,![(0,31),(13,19),(1,32),(0,21)])) ![(22,22),(11,21),(1,32),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node85 8 (some (0,![(0,31),(13,19),(1,32),(0,21)])) ![(0,31),(11,21),(22,22),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node19 7 (some (0,![(0,31),(7,25),(1,32),(15,29)])) ![(4,4),(5,27),(1,32),(9,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece20 : checked node92 7 none ![(0,15),(5,27),(4,4),(9,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece21 : checked node95 7 none ![(0,15),(5,27),(4,4),(21,32)] := by decide

private theorem piece22 : checked node96 7 none ![(0,15),(5,27),(4,4),(9,32)] := splitPiece (transfer piece20 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node102 7 none ![(16,31),(5,27),(4,4),(9,32)] := by decide

private theorem piece24 : checked node103 7 none ![(0,31),(5,27),(4,4),(9,32)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece23 (by decide) (by decide))

private theorem piece25 : checked node104 7 (some (0,![(0,31),(7,25),(1,32),(15,29)])) ![(0,31),(5,27),(4,4),(9,32)] := endPiece (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node105 8 none ![(0,31),(11,21),(1,32),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece19 (by decide) (by decide)
  · trivial
  · exact transfer piece25 (by decide) (by decide)
  · trivial

private theorem piece27 : checked node106 8 (some (0,![(0,31),(13,19),(1,32),(0,21)])) ![(0,31),(11,21),(1,32),(22,22)] := endPiece (transfer piece26 (by decide) (by decide))

private theorem piece28 : checked node107 9 none ![(0,31),(16,16),(3,32),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece17 (by decide) (by decide)
  · trivial
  · exact transfer piece18 (by decide) (by decide)
  · exact transfer piece27 (by decide) (by decide)

private theorem piece29 : checked node108 9 (some (0,![(0,31),(13,31),(7,32),(0,7)])) ![(0,31),(16,16),(3,32),(0,13)] := endPiece (transfer piece28 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece30 : checked node25 9 (some (0,![(0,31),(13,31),(7,32),(0,7)])) ![(0,31),(11,31),(16,16),(0,13)] := by decide

private theorem piece31 : checked node109 10 none ![(0,31),(17,27),(13,32),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece16 (by decide) (by decide)
  · exact transfer piece29 (by decide) (by decide)
  · exact transfer piece30 (by decide) (by decide)
  · trivial

private theorem piece32 : checked node110 10 (some (0,![(0,31),(19,25),(17,32),(0,32)])) ![(0,31),(17,27),(13,32),(0,0)] := endPiece (transfer piece31 (by decide) (by decide))

private theorem piece33 : checked node111 11 none ![(0,31),(22,22),(23,32),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece15 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece32 (by decide) (by decide)

private theorem piece34 : checked node112 11 (some (0,![(0,31),(1,31),(27,32),(0,32)])) ![(0,31),(22,22),(23,32),(0,32)] := endPiece (transfer piece33 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece35 : checked node19 10 (some (0,![(0,31),(1,31),(17,32),(15,29)])) ![(8,8),(1,31),(13,32),(9,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node114 6 (some (0,![(0,7),(13,19),(1,32),(0,21)])) ![(0,7),(11,21),(22,22),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node19 5 (some (0,![(0,9),(7,25),(1,32),(15,29)])) ![(4,4),(5,27),(1,32),(9,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece38 : checked node37 5 none ![(0,9),(5,27),(4,4),(9,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece39 : checked node51 5 none ![(0,9),(5,27),(4,4),(21,32)] := by decide

private theorem piece40 : checked node52 5 none ![(0,9),(5,27),(4,4),(9,32)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

private theorem piece41 : checked node53 5 (some (0,![(0,9),(7,25),(1,32),(15,29)])) ![(0,9),(5,27),(4,4),(9,32)] := endPiece (transfer piece40 (by decide) (by decide))

private theorem piece42 : checked node54 6 none ![(0,7),(11,21),(1,32),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece37 (by decide) (by decide)
  · trivial
  · exact transfer piece41 (by decide) (by decide)
  · trivial

private theorem piece43 : checked node55 6 (some (0,![(0,7),(13,19),(1,32),(0,21)])) ![(0,7),(11,21),(1,32),(22,22)] := endPiece (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node115 7 none ![(0,5),(16,16),(1,32),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece36 (by decide) (by decide)
  · exact transfer piece43 (by decide) (by decide)

private theorem piece45 : checked node116 7 (some (0,![(0,5),(1,23),(1,32),(0,7)])) ![(0,5),(16,16),(1,32),(0,13)] := endPiece (transfer piece44 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece46 : checked node25 7 (some (0,![(0,5),(1,23),(1,32),(0,7)])) ![(0,5),(1,25),(16,16),(0,13)] := by decide

private theorem piece47 : checked node117 8 none ![(1,3),(1,19),(1,32),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece45 (by decide) (by decide)
  · exact transfer piece46 (by decide) (by decide)
  · trivial

private theorem piece48 : checked node118 8 (some (0,![(1,3),(1,17),(1,32),(0,32)])) ![(1,3),(1,19),(1,32),(0,0)] := endPiece (transfer piece47 (by decide) (by decide))

private theorem piece49 : checked node119 9 none ![(2,2),(3,13),(3,32),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece48 (by decide) (by decide)

private theorem piece50 : checked node120 9 (some (0,![(0,31),(5,11),(7,32),(1,32)])) ![(2,2),(3,13),(3,32),(0,32)] := endPiece (transfer piece49 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece51 : checked node125 9 (some (0,![(0,31),(5,11),(7,32),(1,32)])) ![(0,31),(3,13),(3,32),(2,2)] := by decide

private theorem piece52 : checked node126 10 none ![(0,31),(8,8),(13,32),(9,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece50 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece51 (by decide) (by decide)

private theorem piece53 : checked node127 10 (some (0,![(0,31),(1,31),(17,32),(15,29)])) ![(0,31),(8,8),(13,32),(9,32)] := endPiece (transfer piece52 (by decide) (by decide))

private theorem piece54 : checked node128 11 none ![(0,31),(1,31),(23,32),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece35 (by decide) (by decide)
  · exact transfer piece53 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece55 : checked node129 11 (some (0,![(0,31),(1,31),(27,32),(0,32)])) ![(0,31),(1,31),(23,32),(22,22)] := endPiece (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node130 12 none ![(0,31),(1,31),(32,32),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece34 (by decide) (by decide)
  · trivial
  · exact transfer piece55 (by decide) (by decide)

private theorem piece57 : checked node131 12 (some (0,![(0,31),(1,31),(1,32),(0,32)])) ![(0,31),(1,31),(32,32),(0,32)] := endPiece (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node4 11 (some (0,![(0,31),(1,31),(1,32),(25,32)])) ![(8,8),(1,31),(1,32),(19,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece59 : checked node114 7 (some (0,![(0,7),(13,19),(1,32),(0,21)])) ![(0,7),(11,21),(22,22),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece60 : checked node19 6 (some (0,![(0,9),(7,25),(1,32),(15,29)])) ![(4,4),(5,27),(1,32),(9,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece61 : checked node37 6 none ![(0,9),(5,27),(4,4),(9,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece62 : checked node51 6 none ![(0,9),(5,27),(4,4),(21,32)] := by decide

private theorem piece63 : checked node52 6 none ![(0,9),(5,27),(4,4),(9,32)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece62 (by decide) (by decide))

private theorem piece64 : checked node53 6 (some (0,![(0,9),(7,25),(1,32),(15,29)])) ![(0,9),(5,27),(4,4),(9,32)] := endPiece (transfer piece63 (by decide) (by decide))

private theorem piece65 : checked node54 7 none ![(0,7),(11,21),(1,32),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece60 (by decide) (by decide)
  · trivial
  · exact transfer piece64 (by decide) (by decide)
  · trivial

private theorem piece66 : checked node55 7 (some (0,![(0,7),(13,19),(1,32),(0,21)])) ![(0,7),(11,21),(1,32),(22,22)] := endPiece (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node115 8 none ![(0,5),(16,16),(1,32),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece59 (by decide) (by decide)
  · exact transfer piece66 (by decide) (by decide)

private theorem piece68 : checked node116 8 (some (0,![(0,5),(1,23),(1,32),(0,7)])) ![(0,5),(16,16),(1,32),(0,13)] := endPiece (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece69 : checked node25 8 (some (0,![(0,5),(1,23),(1,32),(0,7)])) ![(0,5),(1,25),(16,16),(0,13)] := by decide

private theorem piece70 : checked node117 9 none ![(1,3),(1,19),(1,32),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece68 (by decide) (by decide)
  · exact transfer piece69 (by decide) (by decide)
  · trivial

private theorem piece71 : checked node118 9 (some (0,![(1,3),(1,17),(1,32),(0,32)])) ![(1,3),(1,19),(1,32),(0,0)] := endPiece (transfer piece70 (by decide) (by decide))

private theorem piece72 : checked node119 10 none ![(2,2),(3,13),(1,32),(5,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece71 (by decide) (by decide)

private theorem piece73 : checked node120 10 (some (0,![(0,31),(5,11),(1,32),(11,32)])) ![(2,2),(3,13),(1,32),(5,32)] := endPiece (transfer piece72 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece74 : checked node133 10 (some (0,![(0,31),(5,11),(1,32),(11,32)])) ![(0,31),(3,13),(2,2),(5,32)] := by decide

private theorem piece75 : checked node134 11 none ![(0,31),(8,8),(1,32),(19,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece73 (by decide) (by decide)
  · trivial
  · exact transfer piece74 (by decide) (by decide)
  · trivial

private theorem piece76 : checked node135 11 (some (0,![(0,31),(1,31),(1,32),(25,32)])) ![(0,31),(8,8),(1,32),(19,32)] := endPiece (transfer piece75 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece77 : checked node145 11 (some (0,![(0,31),(1,31),(1,32),(25,32)])) ![(0,31),(1,31),(8,8),(19,32)] := by decide

private theorem piece78 : checked node146 12 none ![(0,31),(1,31),(1,32),(32,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece58 (by decide) (by decide)
  · exact transfer piece76 (by decide) (by decide)
  · exact transfer piece77 (by decide) (by decide)
  · trivial

private theorem piece79 : checked node147 12 (some (0,![(0,31),(1,31),(1,32),(0,32)])) ![(0,31),(1,31),(1,32),(32,32)] := endPiece (transfer piece78 (by decide) (by decide))

private theorem piece80 : checked node148 13 none ![(0,31),(1,31),(1,32),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece57 (by decide) (by decide)
  · exact transfer piece79 (by decide) (by decide)

private theorem dead : checked node148 13 none (cap) := transfer piece80 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![2,6,10,14] : Fin 4 → ℝ) i) : 2*L ≤ 32*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<16) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node148 13 dead T (h.shift n0)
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

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 0 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(8/1:ℝ)*a ∨ U<(8/3:ℝ)*b ∨ U<(8/5:ℝ)*c ∨ U<(8/7:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/32) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossMetric16

end Patrolling
