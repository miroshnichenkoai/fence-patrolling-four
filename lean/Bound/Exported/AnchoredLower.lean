import Bound.AnchoredMetric

namespace Patrolling

namespace AnchoredLower

def pos (i : Fin 2) (j : Fin 17) : ℕ :=
  (#[#[0,24,30,36,36,42,48,48,54,60,60,66,72,72,78,84,108],
    #[0,24,32,36,40,44,48,52,56,60,64,68,72,76,80,88,112]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[24,24,24,36],
    #[24,24,24,40]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[0,0,1,1,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,31],
    #[0,0,1,1,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,31],
    #[0,0,1,1,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,31],
    #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,13,13,25]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[1,11,11,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,31,31,32,32],
    #[1,11,11,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,31,31,32,32],
    #[1,11,11,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,31,31,32,32],
    #[7,19,19,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,31,31,31,31,32,32,32,32,32,32,32,32]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[18,18,18,27],
    #[18,18,18,30]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,31],
    #[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,31],
    #[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,31],
    #[0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,17,17,29]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[1,9,9,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,32,32],
    #[1,9,9,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,32,32],
    #[1,9,9,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,32,32],
    #[3,15,15,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,31,31,31,31,32,32,32,32]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[12,12,12,18],
    #[12,12,12,20]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[0,0,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,27,27,31],
    #[0,0,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,27,27,31],
    #[0,0,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,27,27,31],
    #[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,31]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[1,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,32,32],
    #[1,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,32,32],
    #[1,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,32,32],
    #[1,9,9,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,31,31,31,31,32,32]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[6,6,6,9],
    #[6,6,6,10]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,29,29,31],
    #[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,29,29,31],
    #[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,29,29,31],
    #[0,0,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,27,27,31]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 33) : ℕ :=
  (#[#[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,32,32],
    #[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,32,32],
    #[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,32,32],
    #[1,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,31,31,31,31,32,32]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 3 → Fin 3 → Fin 2 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2],![cost0,cost3,cost1]]

private def lo : Fin 3 → Fin 3 → Fin 4 → MetricCell 16 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2],![lo0,lo3,lo1]]

private def hi : Fin 3 → Fin 3 → Fin 4 → MetricCell 16 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2],![hi0,hi3,hi1]]

private def angle (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 3 → ℝ := ![3/4,1/2,1/4]

private def node0 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 15 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 15 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node0

private def node7 : MidTree 4 := .ask 15 ![.empty, .empty, node6, .empty]

private def node8 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node4]

private def node9 : MidTree 4 := .split 1 20 node7 node8

private def node10 : MidTree 4 := .split 3 13 node0 node1

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 15 ![.empty, .empty, node11, .empty]

private def node13 : MidTree 4 := .split 1 20 node12 node8

private def node14 : MidTree 4 := .split 3 4 node9 node13

private def node15 : MidTree 4 := .split 1 24 node14 node8

private def node16 : MidTree 4 := .split 2 24 node0 node15

private def node17 : MidTree 4 := .split 3 8 node16 node1

private def node18 : MidTree 4 := .split 1 16 node5 node17

private def node19 : MidTree 4 := .split 2 16 node0 node18

private def node20 : MidTree 4 := .split 3 16 node19 node1

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .midState node1

private def node23 : MidTree 4 := .split 3 23 node6 node22

private def node24 : MidTree 4 := .split 1 19 node23 node23

private def node25 : MidTree 4 := .split 0 15 node24 node4

private def node26 : MidTree 4 := .split 3 15 node6 node25

private def node27 : MidTree 4 := .askAt 1 15 ![.empty, .empty, node26, node22]

private def node28 : MidTree 4 := .split 0 20 node7 node8

private def node29 : MidTree 4 := .split 2 30 node0 node28

private def node30 : MidTree 4 := .split 3 2 node29 node29

private def node31 : MidTree 4 := .split 0 21 node30 node8

private def node32 : MidTree 4 := .split 2 28 node0 node31

private def node33 : MidTree 4 := .split 3 12 node0 node1

private def node34 : MidTree 4 := .endState node33

private def node35 : MidTree 4 := .ask 15 ![.empty, .empty, node34, .empty]

private def node36 : MidTree 4 := .split 0 20 node35 node8

private def node37 : MidTree 4 := .split 0 20 node12 node8

private def node38 : MidTree 4 := .split 3 6 node36 node37

private def node39 : MidTree 4 := .split 2 30 node0 node38

private def node40 : MidTree 4 := .split 0 21 node39 node8

private def node41 : MidTree 4 := .split 2 28 node0 node40

private def node42 : MidTree 4 := .split 3 4 node32 node41

private def node43 : MidTree 4 := .split 0 24 node42 node8

private def node44 : MidTree 4 := .split 2 24 node0 node43

private def node45 : MidTree 4 := .split 3 8 node44 node1

private def node46 : MidTree 4 := .split 0 18 node27 node45

private def node47 : MidTree 4 := .split 2 16 node0 node46

private def node48 : MidTree 4 := .split 3 16 node47 node1

private def node49 : MidTree 4 := .endState node48

private def node50 : MidTree 4 := .split 3 16 node0 node1

private def node51 : MidTree 4 := .endState node50

private def node52 : MidTree 4 := .ask 10 ![node21, node49, node51, node4]

private def node53 : MidTree 4 := .endState node52

private def node54 : MidTree 4 := .split 1 18 node23 node23

private def node55 : MidTree 4 := .split 0 14 node54 node4

private def node56 : MidTree 4 := .split 3 15 node6 node55

private def node57 : MidTree 4 := .askAt 2 15 ![.empty, .empty, node56, node22]

private def node58 : MidTree 4 := .split 3 14 node0 node1

private def node59 : MidTree 4 := .endState node58

private def node60 : MidTree 4 := .ask 15 ![.empty, .empty, node59, .empty]

private def node61 : MidTree 4 := .split 2 30 node0 node9

private def node62 : MidTree 4 := .split 1 20 node35 node8

private def node63 : MidTree 4 := .split 2 30 node0 node62

private def node64 : MidTree 4 := .split 3 2 node61 node63

private def node65 : MidTree 4 := .split 1 21 node64 node8

private def node66 : MidTree 4 := .split 2 28 node0 node65

private def node67 : MidTree 4 := .split 1 24 node66 node8

private def node68 : MidTree 4 := .split 2 30 node0 node13

private def node69 : MidTree 4 := .split 3 8 node68 node1

private def node70 : MidTree 4 := .split 1 21 node69 node8

private def node71 : MidTree 4 := .split 2 28 node0 node70

private def node72 : MidTree 4 := .split 1 24 node71 node8

private def node73 : MidTree 4 := .split 3 5 node67 node72

private def node74 : MidTree 4 := .split 2 24 node0 node73

private def node75 : MidTree 4 := .split 1 18 node60 node74

private def node76 : MidTree 4 := .split 3 11 node75 node1

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .split 3 22 node6 node22

private def node79 : MidTree 4 := .split 0 8 node78 node4

private def node80 : MidTree 4 := .split 1 19 node79 node79

private def node81 : MidTree 4 := .split 0 15 node80 node4

private def node82 : MidTree 4 := .split 3 14 node6 node81

private def node83 : MidTree 4 := .askAt 1 15 ![.empty, .empty, node82, .empty]

private def node84 : MidTree 4 := .ask 4 ![.empty, .empty, node59, node4]

private def node85 : MidTree 4 := .split 0 20 node83 node84

private def node86 : MidTree 4 := .split 3 11 node85 node1

private def node87 : MidTree 4 := .endState node86

private def node88 : MidTree 4 := .ask 10 ![node77, node87, node6, node4]

private def node89 : MidTree 4 := .split 0 19 node7 node88

private def node90 : MidTree 4 := .split 3 1 node9 node9

private def node91 : MidTree 4 := .split 2 30 node0 node90

private def node92 : MidTree 4 := .split 1 21 node91 node8

private def node93 : MidTree 4 := .split 1 21 node63 node8

private def node94 : MidTree 4 := .split 3 3 node92 node93

private def node95 : MidTree 4 := .split 2 28 node0 node94

private def node96 : MidTree 4 := .split 1 24 node95 node8

private def node97 : MidTree 4 := .split 1 20 node60 node8

private def node98 : MidTree 4 := .split 2 30 node0 node97

private def node99 : MidTree 4 := .split 3 9 node98 node1

private def node100 : MidTree 4 := .split 1 21 node99 node8

private def node101 : MidTree 4 := .split 2 28 node0 node100

private def node102 : MidTree 4 := .split 1 24 node101 node8

private def node103 : MidTree 4 := .split 3 6 node96 node102

private def node104 : MidTree 4 := .split 2 24 node0 node103

private def node105 : MidTree 4 := .split 1 18 node60 node104

private def node106 : MidTree 4 := .split 3 12 node105 node1

private def node107 : MidTree 4 := .endState node106

private def node108 : MidTree 4 := .split 3 12 node85 node1

private def node109 : MidTree 4 := .endState node108

private def node110 : MidTree 4 := .ask 10 ![node107, node109, node34, node4]

private def node111 : MidTree 4 := .split 0 19 node35 node110

private def node112 : MidTree 4 := .split 3 3 node89 node111

private def node113 : MidTree 4 := .split 2 28 node0 node112

private def node114 : MidTree 4 := .split 2 27 node0 node94

private def node115 : MidTree 4 := .split 1 24 node114 node8

private def node116 : MidTree 4 := .split 2 27 node0 node100

private def node117 : MidTree 4 := .split 1 24 node116 node8

private def node118 : MidTree 4 := .split 3 6 node115 node117

private def node119 : MidTree 4 := .split 2 22 node0 node118

private def node120 : MidTree 4 := .split 1 18 node60 node119

private def node121 : MidTree 4 := .split 3 12 node120 node1

private def node122 : MidTree 4 := .endState node121

private def node123 : MidTree 4 := .split 3 19 node6 node22

private def node124 : MidTree 4 := .split 0 7 node123 node4

private def node125 : MidTree 4 := .split 1 19 node124 node124

private def node126 : MidTree 4 := .split 3 12 node6 node125

private def node127 : MidTree 4 := .split 0 14 node126 node34

private def node128 : MidTree 4 := .ask 15 ![.empty, .empty, node127, .empty]

private def node129 : MidTree 4 := .split 0 19 node7 node8

private def node130 : MidTree 4 := .split 0 19 node35 node8

private def node131 : MidTree 4 := .split 3 3 node129 node130

private def node132 : MidTree 4 := .split 2 27 node0 node131

private def node133 : MidTree 4 := .split 0 16 node128 node132

private def node134 : MidTree 4 := .split 3 14 node6 node22

private def node135 : MidTree 4 := .ask 15 ![.empty, .empty, node134, .empty]

private def node136 : MidTree 4 := .split 0 19 node60 node8

private def node137 : MidTree 4 := .split 3 9 node136 node1

private def node138 : MidTree 4 := .split 2 27 node0 node137

private def node139 : MidTree 4 := .split 0 16 node135 node138

private def node140 : MidTree 4 := .split 3 6 node133 node139

private def node141 : MidTree 4 := .split 2 22 node0 node140

private def node142 : MidTree 4 := .split 0 21 node141 node84

private def node143 : MidTree 4 := .split 3 12 node142 node1

private def node144 : MidTree 4 := .endState node143

private def node145 : MidTree 4 := .ask 10 ![node122, node144, node34, node4]

private def node146 : MidTree 4 := .split 0 22 node113 node145

private def node147 : MidTree 4 := .split 3 5 node62 node13

private def node148 : MidTree 4 := .split 2 30 node0 node147

private def node149 : MidTree 4 := .split 1 21 node148 node8

private def node150 : MidTree 4 := .split 3 3 node92 node149

private def node151 : MidTree 4 := .split 2 28 node0 node150

private def node152 : MidTree 4 := .split 1 24 node151 node8

private def node153 : MidTree 4 := .split 3 7 node152 node1

private def node154 : MidTree 4 := .split 2 24 node0 node153

private def node155 : MidTree 4 := .split 1 18 node5 node154

private def node156 : MidTree 4 := .split 3 14 node155 node1

private def node157 : MidTree 4 := .endState node156

private def node158 : MidTree 4 := .ask 4 ![.empty, .empty, node3, node4]

private def node159 : MidTree 4 := .split 0 20 node27 node158

private def node160 : MidTree 4 := .split 3 14 node159 node1

private def node161 : MidTree 4 := .endState node160

private def node162 : MidTree 4 := .ask 10 ![node157, node161, node59, node4]

private def node163 : MidTree 4 := .split 0 19 node60 node162

private def node164 : MidTree 4 := .split 3 10 node163 node1

private def node165 : MidTree 4 := .split 2 28 node0 node164

private def node166 : MidTree 4 := .split 2 27 node0 node150

private def node167 : MidTree 4 := .split 1 24 node166 node8

private def node168 : MidTree 4 := .split 3 7 node167 node1

private def node169 : MidTree 4 := .split 2 22 node0 node168

private def node170 : MidTree 4 := .split 1 18 node5 node169

private def node171 : MidTree 4 := .split 3 15 node170 node1

private def node172 : MidTree 4 := .endState node171

private def node173 : MidTree 4 := .split 3 13 node6 node22

private def node174 : MidTree 4 := .ask 15 ![.empty, .empty, node173, .empty]

private def node175 : MidTree 4 := .split 0 19 node12 node8

private def node176 : MidTree 4 := .split 3 3 node129 node175

private def node177 : MidTree 4 := .split 2 27 node0 node176

private def node178 : MidTree 4 := .split 0 16 node174 node177

private def node179 : MidTree 4 := .split 3 7 node178 node1

private def node180 : MidTree 4 := .split 2 22 node0 node179

private def node181 : MidTree 4 := .split 0 21 node180 node158

private def node182 : MidTree 4 := .split 3 15 node181 node1

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .ask 10 ![node172, node183, node3, node4]

private def node185 : MidTree 4 := .split 0 22 node165 node184

private def node186 : MidTree 4 := .split 3 6 node146 node185

private def node187 : MidTree 4 := .split 2 24 node0 node186

private def node188 : MidTree 4 := .split 0 16 node57 node187

private def node189 : MidTree 4 := .split 3 13 node188 node1

private def node190 : MidTree 4 := .split 2 16 node10 node189

private def node191 : MidTree 4 := .endState node190

private def node192 : MidTree 4 := .split 1 16 node10 node10

private def node193 : MidTree 4 := .endState node192

private def node194 : MidTree 4 := .ask 9 ![node53, node191, node193, node4]

private def node195 : MidTree 4 := .endState node194

private def node196 : MidTree 4 := .split 2 27 node0 node62

private def node197 : MidTree 4 := .split 2 27 node0 node97

private def node198 : MidTree 4 := .split 3 5 node196 node197

private def node199 : MidTree 4 := .split 1 23 node198 node8

private def node200 : MidTree 4 := .split 2 22 node0 node199

private def node201 : MidTree 4 := .split 3 11 node200 node1

private def node202 : MidTree 4 := .split 1 16 node5 node201

private def node203 : MidTree 4 := .endState node202

private def node204 : MidTree 4 := .ask 10 ![node203, node87, node6, node4]

private def node205 : MidTree 4 := .split 0 20 node7 node204

private def node206 : MidTree 4 := .split 0 16 node33 node33

private def node207 : MidTree 4 := .endState node206

private def node208 : MidTree 4 := .ask 15 ![.empty, .empty, node207, .empty]

private def node209 : MidTree 4 := .split 3 2 node28 node36

private def node210 : MidTree 4 := .split 2 27 node0 node209

private def node211 : MidTree 4 := .split 0 17 node208 node210

private def node212 : MidTree 4 := .split 3 8 node37 node1

private def node213 : MidTree 4 := .split 2 27 node0 node212

private def node214 : MidTree 4 := .split 0 17 node60 node213

private def node215 : MidTree 4 := .split 3 5 node211 node214

private def node216 : MidTree 4 := .split 0 22 node215 node8

private def node217 : MidTree 4 := .split 2 22 node0 node216

private def node218 : MidTree 4 := .split 3 11 node217 node1

private def node219 : MidTree 4 := .endState node218

private def node220 : MidTree 4 := .ask 10 ![node203, node219, node6, node4]

private def node221 : MidTree 4 := .split 0 24 node205 node220

private def node222 : MidTree 4 := .split 2 24 node0 node221

private def node223 : MidTree 4 := .split 0 16 node7 node222

private def node224 : MidTree 4 := .split 2 16 node0 node223

private def node225 : MidTree 4 := .midState node224

private def node226 : MidTree 4 := .ask 8 ![node195, node225, node6, .empty]

private def node227 : MidTree 4 := .endState node226

private def node228 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node227]

private def node229 : MidTree 4 := .endState node228

private def node230 : MidTree 4 := .split 1 18 node35 node64

private def node231 : MidTree 4 := .split 2 28 node0 node230

private def node232 : MidTree 4 := .split 1 18 node60 node69

private def node233 : MidTree 4 := .split 2 28 node0 node232

private def node234 : MidTree 4 := .split 3 5 node231 node233

private def node235 : MidTree 4 := .split 1 21 node234 node8

private def node236 : MidTree 4 := .split 2 24 node0 node235

private def node237 : MidTree 4 := .split 3 11 node236 node1

private def node238 : MidTree 4 := .split 1 15 node5 node237

private def node239 : MidTree 4 := .endState node238

private def node240 : MidTree 4 := .midState node60

private def node241 : MidTree 4 := .split 1 19 node123 node123

private def node242 : MidTree 4 := .split 0 12 node241 node4

private def node243 : MidTree 4 := .split 3 12 node6 node242

private def node244 : MidTree 4 := .askAt 1 15 ![.empty, .empty, node243, .empty]

private def node245 : MidTree 4 := .endState node244

private def node246 : MidTree 4 := .split 0 8 node240 node245

private def node247 : MidTree 4 := .split 2 28 node6 node246

private def node248 : MidTree 4 := .split 1 19 node78 node78

private def node249 : MidTree 4 := .split 0 12 node248 node4

private def node250 : MidTree 4 := .split 3 14 node6 node249

private def node251 : MidTree 4 := .askAt 1 15 ![.empty, .empty, node250, .empty]

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .split 0 8 node240 node252

private def node254 : MidTree 4 := .split 2 28 node6 node253

private def node255 : MidTree 4 := .split 3 5 node247 node254

private def node256 : MidTree 4 := .endState node60

private def node257 : MidTree 4 := .split 0 11 node255 node256

private def node258 : MidTree 4 := .split 2 24 node6 node257

private def node259 : MidTree 4 := .split 3 11 node258 node4

private def node260 : MidTree 4 := .split 0 22 node209 node8

private def node261 : MidTree 4 := .split 2 28 node0 node260

private def node262 : MidTree 4 := .split 0 22 node212 node8

private def node263 : MidTree 4 := .split 2 28 node0 node262

private def node264 : MidTree 4 := .split 3 5 node261 node263

private def node265 : MidTree 4 := .split 0 25 node264 node8

private def node266 : MidTree 4 := .split 2 24 node0 node265

private def node267 : MidTree 4 := .split 3 11 node266 node1

private def node268 : MidTree 4 := .endState node267

private def node269 : MidTree 4 := .split 0 18 node259 node268

private def node270 : MidTree 4 := .askAt 2 10 ![node239, node269, node6, node4]

private def node271 : MidTree 4 := .split 2 28 node0 node62

private def node272 : MidTree 4 := .split 2 28 node0 node97

private def node273 : MidTree 4 := .split 3 5 node271 node272

private def node274 : MidTree 4 := .split 1 23 node273 node8

private def node275 : MidTree 4 := .split 2 24 node0 node274

private def node276 : MidTree 4 := .split 3 11 node275 node1

private def node277 : MidTree 4 := .split 1 17 node5 node276

private def node278 : MidTree 4 := .endState node277

private def node279 : MidTree 4 := .ask 10 ![node278, node87, node6, node4]

private def node280 : MidTree 4 := .split 0 19 node7 node279

private def node281 : MidTree 4 := .split 1 16 node270 node280

private def node282 : MidTree 4 := .split 2 28 node0 node281

private def node283 : MidTree 4 := .split 0 16 node7 node282

private def node284 : MidTree 4 := .split 2 24 node0 node283

private def node285 : MidTree 4 := .split 0 10 node7 node284

private def node286 : MidTree 4 := .split 2 16 node0 node285

private def node287 : MidTree 4 := .midState node286

private def node288 : MidTree 4 := .ask 8 ![node195, node287, node6, .empty]

private def node289 : MidTree 4 := .endState node288

private def node290 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node289]

private def node291 : MidTree 4 := .endState node290

private def node292 : MidTree 4 := .ask 12 ![node51, .empty, .empty, node6]

private def node293 : MidTree 4 := .endState node292

private def node294 : MidTree 4 := .ask 6 ![node51, node293, .empty, node6]

private def node295 : MidTree 4 := .endState node294

private def node296 : MidTree 4 := .ask 4 ![.empty, .empty, node51, node4]

private def node297 : MidTree 4 := .endState node296

private def node298 : MidTree 4 := .ask 10 ![.empty, node297, node51, node4]

private def node299 : MidTree 4 := .endState node298

private def node300 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, node6]

private def node301 : MidTree 4 := .split 3 18 node0 node1

private def node302 : MidTree 4 := .endState node301

private def node303 : MidTree 4 := .ask 1 ![node302, .empty, .empty, .empty]

private def node304 : MidTree 4 := .split 2 12 node300 node303

private def node305 : MidTree 4 := .split 0 1 node304 node1

private def node306 : MidTree 4 := .split 3 23 node0 node305

private def node307 : MidTree 4 := .split 2 10 node300 node306

private def node308 : MidTree 4 := .split 0 3 node307 node1

private def node309 : MidTree 4 := .split 3 19 node0 node1

private def node310 : MidTree 4 := .endState node309

private def node311 : MidTree 4 := .ask 1 ![node310, .empty, .empty, .empty]

private def node312 : MidTree 4 := .split 2 12 node300 node311

private def node313 : MidTree 4 := .split 0 1 node312 node1

private def node314 : MidTree 4 := .ask 1 ![node4, .empty, .empty, .empty]

private def node315 : MidTree 4 := .split 2 12 node300 node314

private def node316 : MidTree 4 := .split 0 1 node315 node1

private def node317 : MidTree 4 := .split 3 29 node313 node316

private def node318 : MidTree 4 := .split 2 10 node300 node317

private def node319 : MidTree 4 := .split 0 3 node318 node1

private def node320 : MidTree 4 := .split 3 26 node308 node319

private def node321 : MidTree 4 := .split 2 7 node300 node320

private def node322 : MidTree 4 := .split 0 7 node321 node1

private def node323 : MidTree 4 := .split 3 20 node0 node322

private def node324 : MidTree 4 := .midState node0

private def node325 : MidTree 4 := .split 3 8 node324 node4

private def node326 : MidTree 4 := .split 1 13 node325 node325

private def node327 : MidTree 4 := .split 2 17 node6 node326

private def node328 : MidTree 4 := .split 3 16 node327 node4

private def node329 : MidTree 4 := .askAt 1 1 ![node328, .empty, .empty, node324]

private def node330 : MidTree 4 := .split 2 13 node323 node329

private def node331 : MidTree 4 := .endState node330

private def node332 : MidTree 4 := .split 3 17 node0 node1

private def node333 : MidTree 4 := .endState node332

private def node334 : MidTree 4 := .ask 1 ![node333, .empty, .empty, .empty]

private def node335 : MidTree 4 := .split 1 12 node300 node334

private def node336 : MidTree 4 := .split 0 3 node335 node1

private def node337 : MidTree 4 := .split 1 12 node300 node311

private def node338 : MidTree 4 := .split 0 3 node337 node1

private def node339 : MidTree 4 := .split 3 26 node336 node338

private def node340 : MidTree 4 := .split 1 9 node300 node339

private def node341 : MidTree 4 := .split 0 7 node340 node1

private def node342 : MidTree 4 := .split 3 20 node0 node341

private def node343 : MidTree 4 := .ask 1 ![node51, .empty, .empty, node6]

private def node344 : MidTree 4 := .split 1 15 node342 node343

private def node345 : MidTree 4 := .endState node344

private def node346 : MidTree 4 := .ask 6 ![node4, node331, node345, node6]

private def node347 : MidTree 4 := .split 2 13 node346 node314

private def node348 : MidTree 4 := .split 2 11 node300 node334

private def node349 : MidTree 4 := .split 0 3 node348 node1

private def node350 : MidTree 4 := .split 2 11 node300 node311

private def node351 : MidTree 4 := .split 0 3 node350 node1

private def node352 : MidTree 4 := .split 3 26 node349 node351

private def node353 : MidTree 4 := .split 2 7 node300 node352

private def node354 : MidTree 4 := .split 0 7 node353 node1

private def node355 : MidTree 4 := .split 3 20 node0 node354

private def node356 : MidTree 4 := .endState node355

private def node357 : MidTree 4 := .split 3 17 node324 node4

private def node358 : MidTree 4 := .ask 1 ![node357, .empty, .empty, .empty]

private def node359 : MidTree 4 := .endState node358

private def node360 : MidTree 4 := .midState node334

private def node361 : MidTree 4 := .split 2 21 node359 node360

private def node362 : MidTree 4 := .split 0 7 node361 node4

private def node363 : MidTree 4 := .split 3 20 node6 node362

private def node364 : MidTree 4 := .split 2 14 node356 node363

private def node365 : MidTree 4 := .split 1 11 node300 node334

private def node366 : MidTree 4 := .split 0 7 node365 node1

private def node367 : MidTree 4 := .split 3 20 node0 node366

private def node368 : MidTree 4 := .split 1 17 node367 node343

private def node369 : MidTree 4 := .endState node368

private def node370 : MidTree 4 := .askAt 2 6 ![node4, node364, node369, node6]

private def node371 : MidTree 4 := .split 1 16 node347 node370

private def node372 : MidTree 4 := .split 0 3 node371 node1

private def node373 : MidTree 4 := .split 2 16 node372 node314

private def node374 : MidTree 4 := .split 0 7 node373 node1

private def node375 : MidTree 4 := .split 2 21 node374 node314

private def node376 : MidTree 4 := .split 0 15 node375 node1

private def node377 : MidTree 4 := .midState node376

private def node378 : MidTree 4 := .split 1 16 node301 node301

private def node379 : MidTree 4 := .endState node378

private def node380 : MidTree 4 := .split 3 16 node324 node4

private def node381 : MidTree 4 := .ask 1 ![node380, .empty, .empty, node324]

private def node382 : MidTree 4 := .split 2 11 node292 node381

private def node383 : MidTree 4 := .split 3 16 node0 node382

private def node384 : MidTree 4 := .endState node383

private def node385 : MidTree 4 := .split 1 11 node300 node303

private def node386 : MidTree 4 := .split 1 11 node300 node314

private def node387 : MidTree 4 := .split 3 28 node385 node386

private def node388 : MidTree 4 := .split 0 4 node387 node1

private def node389 : MidTree 4 := .split 1 8 node300 node388

private def node390 : MidTree 4 := .split 3 24 node0 node389

private def node391 : MidTree 4 := .split 0 9 node390 node1

private def node392 : MidTree 4 := .split 1 14 node391 node343

private def node393 : MidTree 4 := .split 3 16 node0 node392

private def node394 : MidTree 4 := .endState node393

private def node395 : MidTree 4 := .ask 6 ![node51, node384, node394, node6]

private def node396 : MidTree 4 := .split 3 23 node0 node304

private def node397 : MidTree 4 := .split 0 1 node396 node1

private def node398 : MidTree 4 := .split 2 10 node300 node397

private def node399 : MidTree 4 := .split 3 21 node0 node398

private def node400 : MidTree 4 := .split 0 3 node399 node1

private def node401 : MidTree 4 := .split 2 7 node300 node400

private def node402 : MidTree 4 := .split 3 27 node312 node315

private def node403 : MidTree 4 := .split 0 1 node402 node1

private def node404 : MidTree 4 := .split 2 10 node300 node403

private def node405 : MidTree 4 := .split 2 10 node300 node316

private def node406 : MidTree 4 := .split 3 29 node404 node405

private def node407 : MidTree 4 := .split 0 3 node406 node1

private def node408 : MidTree 4 := .split 2 7 node300 node407

private def node409 : MidTree 4 := .split 3 25 node401 node408

private def node410 : MidTree 4 := .split 0 7 node409 node1

private def node411 : MidTree 4 := .split 2 13 node410 node329

private def node412 : MidTree 4 := .split 3 17 node0 node411

private def node413 : MidTree 4 := .endState node412

private def node414 : MidTree 4 := .split 3 21 node0 node365

private def node415 : MidTree 4 := .split 0 3 node414 node1

private def node416 : MidTree 4 := .split 1 8 node300 node415

private def node417 : MidTree 4 := .split 1 11 node300 node311

private def node418 : MidTree 4 := .split 3 29 node417 node386

private def node419 : MidTree 4 := .split 0 3 node418 node1

private def node420 : MidTree 4 := .split 1 8 node300 node419

private def node421 : MidTree 4 := .split 3 25 node416 node420

private def node422 : MidTree 4 := .split 0 7 node421 node1

private def node423 : MidTree 4 := .split 1 14 node422 node343

private def node424 : MidTree 4 := .split 3 17 node0 node423

private def node425 : MidTree 4 := .endState node424

private def node426 : MidTree 4 := .ask 6 ![node333, node413, node425, node6]

private def node427 : MidTree 4 := .split 2 13 node426 node334

private def node428 : MidTree 4 := .split 3 22 node0 node427

private def node429 : MidTree 4 := .split 0 3 node428 node1

private def node430 : MidTree 4 := .split 2 10 node395 node429

private def node431 : MidTree 4 := .ask 12 ![node333, .empty, .empty, node6]

private def node432 : MidTree 4 := .split 2 11 node431 node358

private def node433 : MidTree 4 := .split 3 19 node0 node432

private def node434 : MidTree 4 := .endState node433

private def node435 : MidTree 4 := .split 3 23 node0 node385

private def node436 : MidTree 4 := .split 0 4 node435 node1

private def node437 : MidTree 4 := .split 1 8 node300 node436

private def node438 : MidTree 4 := .split 0 4 node417 node1

private def node439 : MidTree 4 := .split 1 8 node300 node438

private def node440 : MidTree 4 := .split 3 26 node437 node439

private def node441 : MidTree 4 := .split 0 9 node440 node1

private def node442 : MidTree 4 := .split 1 14 node441 node334

private def node443 : MidTree 4 := .split 3 19 node0 node442

private def node444 : MidTree 4 := .endState node443

private def node445 : MidTree 4 := .ask 6 ![node310, node434, node444, node6]

private def node446 : MidTree 4 := .split 2 10 node300 node305

private def node447 : MidTree 4 := .split 3 23 node0 node446

private def node448 : MidTree 4 := .split 0 3 node447 node1

private def node449 : MidTree 4 := .split 3 26 node448 node319

private def node450 : MidTree 4 := .split 2 7 node300 node449

private def node451 : MidTree 4 := .split 0 7 node450 node1

private def node452 : MidTree 4 := .split 3 10 node324 node4

private def node453 : MidTree 4 := .split 1 13 node452 node452

private def node454 : MidTree 4 := .split 2 17 node6 node453

private def node455 : MidTree 4 := .split 3 17 node454 node4

private def node456 : MidTree 4 := .askAt 1 1 ![node455, .empty, .empty, .empty]

private def node457 : MidTree 4 := .split 2 13 node451 node456

private def node458 : MidTree 4 := .split 3 19 node0 node457

private def node459 : MidTree 4 := .endState node458

private def node460 : MidTree 4 := .split 0 3 node435 node1

private def node461 : MidTree 4 := .split 1 8 node300 node460

private def node462 : MidTree 4 := .split 0 3 node417 node1

private def node463 : MidTree 4 := .split 1 8 node300 node462

private def node464 : MidTree 4 := .split 3 26 node461 node463

private def node465 : MidTree 4 := .split 0 7 node464 node1

private def node466 : MidTree 4 := .split 1 14 node465 node334

private def node467 : MidTree 4 := .split 3 19 node0 node466

private def node468 : MidTree 4 := .endState node467

private def node469 : MidTree 4 := .ask 6 ![node310, node459, node468, node6]

private def node470 : MidTree 4 := .split 2 13 node469 node311

private def node471 : MidTree 4 := .split 2 12 node300 node334

private def node472 : MidTree 4 := .split 0 1 node471 node1

private def node473 : MidTree 4 := .split 3 25 node472 node313

private def node474 : MidTree 4 := .split 2 10 node300 node473

private def node475 : MidTree 4 := .split 0 3 node474 node1

private def node476 : MidTree 4 := .split 3 30 node316 node316

private def node477 : MidTree 4 := .split 2 10 node300 node476

private def node478 : MidTree 4 := .split 0 3 node477 node1

private def node479 : MidTree 4 := .split 3 27 node475 node478

private def node480 : MidTree 4 := .split 2 7 node300 node479

private def node481 : MidTree 4 := .split 0 7 node480 node1

private def node482 : MidTree 4 := .split 3 22 node0 node481

private def node483 : MidTree 4 := .split 2 13 node482 node329

private def node484 : MidTree 4 := .endState node483

private def node485 : MidTree 4 := .split 0 3 node365 node1

private def node486 : MidTree 4 := .split 0 3 node386 node1

private def node487 : MidTree 4 := .split 3 27 node485 node486

private def node488 : MidTree 4 := .split 1 8 node300 node487

private def node489 : MidTree 4 := .split 0 7 node488 node1

private def node490 : MidTree 4 := .split 3 22 node0 node489

private def node491 : MidTree 4 := .split 1 14 node490 node343

private def node492 : MidTree 4 := .endState node491

private def node493 : MidTree 4 := .ask 6 ![node4, node484, node492, .empty]

private def node494 : MidTree 4 := .split 2 13 node493 node314

private def node495 : MidTree 4 := .split 3 29 node470 node494

private def node496 : MidTree 4 := .split 0 3 node495 node1

private def node497 : MidTree 4 := .split 2 10 node445 node496

private def node498 : MidTree 4 := .split 3 25 node430 node497

private def node499 : MidTree 4 := .split 0 7 node498 node1

private def node500 : MidTree 4 := .split 1 14 node325 node325

private def node501 : MidTree 4 := .split 2 18 node6 node500

private def node502 : MidTree 4 := .split 3 16 node501 node4

private def node503 : MidTree 4 := .askAt 2 1 ![node502, .empty, .empty, node324]

private def node504 : MidTree 4 := .split 2 16 node499 node503

private def node505 : MidTree 4 := .split 3 18 node0 node504

private def node506 : MidTree 4 := .split 0 15 node505 node301

private def node507 : MidTree 4 := .endState node506

private def node508 : MidTree 4 := .split 2 11 node300 node303

private def node509 : MidTree 4 := .split 2 11 node300 node314

private def node510 : MidTree 4 := .split 3 28 node508 node509

private def node511 : MidTree 4 := .split 0 3 node510 node1

private def node512 : MidTree 4 := .split 2 8 node300 node511

private def node513 : MidTree 4 := .split 3 24 node0 node512

private def node514 : MidTree 4 := .split 0 7 node513 node1

private def node515 : MidTree 4 := .split 2 14 node514 node329

private def node516 : MidTree 4 := .split 0 15 node515 node1

private def node517 : MidTree 4 := .split 3 16 node0 node516

private def node518 : MidTree 4 := .endState node517

private def node519 : MidTree 4 := .split 1 12 node300 node303

private def node520 : MidTree 4 := .split 0 3 node519 node1

private def node521 : MidTree 4 := .split 3 24 node0 node520

private def node522 : MidTree 4 := .split 1 8 node300 node521

private def node523 : MidTree 4 := .split 0 7 node522 node1

private def node524 : MidTree 4 := .split 1 16 node523 node343

private def node525 : MidTree 4 := .split 0 15 node524 node1

private def node526 : MidTree 4 := .split 3 16 node0 node525

private def node527 : MidTree 4 := .endState node526

private def node528 : MidTree 4 := .ask 6 ![node51, node518, node527, node6]

private def node529 : MidTree 4 := .endState node528

private def node530 : MidTree 4 := .ask 7 ![node379, node507, node529, node6]

private def node531 : MidTree 4 := .endState node530

private def node532 : MidTree 4 := .ask 8 ![node4, node377, node531, .empty]

private def node533 : MidTree 4 := .endState node532

private def node534 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, node533]

private def node535 : MidTree 4 := .endState node534

private def node536 : MidTree 4 := .ask 15 ![node299, .empty, node535, .empty]

private def node537 : MidTree 4 := .midState node536

private def node538 : MidTree 4 := .askAt 1 1 ![node291, .empty, node295, node537]

private def node539 : MidTree 4 := .endState node538

private def node540 : MidTree 4 := .endState node343

private def node541 : MidTree 4 := .ask 1 ![node291, .empty, node295, .empty]

private def node542 : MidTree 4 := .endState node541

private def node543 : MidTree 4 := .ask 10 ![node297, .empty, node540, node542]

private def node544 : MidTree 4 := .endState node543

private def node545 : MidTree 4 := .ask 15 ![node299, node544, node535, .empty]

private def node546 : MidTree 4 := .endState node545

private def node547 : MidTree 4 := .ask 6 ![node229, node539, node527, node546]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (equalGuardCells 16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node547.checkMoves 16 (expand 0 0) (fun n => expand n 1)
    (fun n => expand n 2) 10 none (equalGuardCells 16) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (low : 3*b ≤ 2*d) (high : 3*d ≤ 5*b)
    (vs : S.v = ![b,b,b,d]) (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) : 2*S.L ≤ 3*b+d := by
  let α (r : Fin 2) : ℝ := (![(5*b-3*d)/3,d-(3/2)*b] : Fin 2 → ℝ) r / (4/1)
  have nn (r) : 0≤α r := by fin_cases r <;> norm_num [α] <;> linarith
  have posV (i) : 0<S.v i := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := anchored_metric_bound (by decide : 0<16) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) node547 10 dead S h α nn posV ?_ left right
  · simp only [Fin.sum_univ_two] at bound; norm_num [pos,α] at bound; linarith
  · intro g j i; rw [vs,Fin.sum_univ_two]; fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,α,cost,cost0,cost1,cost2,cost3] <;> linarith

end AnchoredLower

end Patrolling
