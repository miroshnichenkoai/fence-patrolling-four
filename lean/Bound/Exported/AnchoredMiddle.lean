import Bound.AnchoredMetric

namespace Patrolling

namespace AnchoredMiddle

def pos (i : Fin 2) (j : Fin 12) : ℕ :=
  (#[#[0,16,24,28,32,36,40,44,48,52,60,76],
    #[0,16,24,32,32,40,40,48,48,56,64,80]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[16,16,16,28],
    #[16,16,16,32]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,15,15,21],
    #[0,0,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,15,15,21],
    #[0,0,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,15,15,21],
    #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,9,9,17]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,7,7,11,11,13,13,15,15,17,17,19,19,19,19,21,21,21,21,21,21,22,22],
    #[1,7,7,11,11,13,13,15,15,17,17,19,19,19,19,21,21,21,21,21,21,22,22],
    #[1,7,7,11,11,13,13,15,15,17,17,19,19,19,19,21,21,21,21,21,21,22,22],
    #[5,13,13,17,17,19,19,19,19,21,21,21,21,21,21,21,21,22,22,22,22,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[12,12,12,21],
    #[12,12,12,24]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,1,1,3,3,3,3,5,5,5,5,9,9,9,9,13,13,17,17,21],
    #[0,0,1,1,1,1,3,3,3,3,5,5,5,5,9,9,9,9,13,13,17,17,21],
    #[0,0,1,1,1,1,3,3,3,3,5,5,5,5,9,9,9,9,13,13,17,17,21],
    #[0,0,0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,7,7,11,11,19]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,5,5,9,9,13,13,13,13,17,17,17,17,19,19,19,19,21,21,21,21,22,22],
    #[1,5,5,9,9,13,13,13,13,17,17,17,17,19,19,19,19,21,21,21,21,22,22],
    #[1,5,5,9,9,13,13,13,13,17,17,17,17,19,19,19,19,21,21,21,21,22,22],
    #[3,11,11,15,15,17,17,19,19,19,19,21,21,21,21,21,21,21,21,22,22,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[8,8,8,14],
    #[8,8,8,16]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,19,19,21],
    #[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,19,19,21],
    #[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,19,19,21],
    #[0,0,1,1,1,1,1,1,3,3,3,3,5,5,7,7,9,9,11,11,15,15,21]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,19,19,21,21,22,22],
    #[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,19,19,21,21,22,22],
    #[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,19,19,21,21,22,22],
    #[1,7,7,11,11,13,13,15,15,17,17,19,19,19,19,21,21,21,21,21,21,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[4,4,4,7],
    #[4,4,4,8]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,5,5,9,9,9,9,13,13,13,13,17,17,19,19,21],
    #[0,0,1,1,3,3,5,5,5,5,9,9,9,9,13,13,13,13,17,17,19,19,21],
    #[0,0,1,1,3,3,5,5,5,5,9,9,9,9,13,13,13,13,17,17,19,19,21],
    #[0,0,1,1,3,3,3,3,5,5,7,7,9,9,11,11,13,13,15,15,19,19,21]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,3,3,5,5,9,9,9,9,13,13,13,13,17,17,17,17,19,19,21,21,22,22],
    #[1,3,3,5,5,9,9,9,9,13,13,13,13,17,17,17,17,19,19,21,21,22,22],
    #[1,3,3,5,5,9,9,9,9,13,13,13,13,17,17,17,17,19,19,21,21,22,22],
    #[1,3,3,7,7,9,9,11,11,13,13,15,15,17,17,19,19,19,19,21,21,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 2 → Fin 3 → Fin 2 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2]]

private def lo : Fin 2 → Fin 3 → Fin 4 → MetricCell 11 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2]]

private def hi : Fin 2 → Fin 3 → Fin 4 → MetricCell 11 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2]]

private def angle (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 2 → ℝ := ![3/4,1/2]

private def node0 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 10 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 10 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node0

private def node7 : MidTree 4 := .ask 10 ![.empty, .empty, node6, .empty]

private def node8 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, node4]

private def node9 : MidTree 4 := .split 1 14 node7 node8

private def node10 : MidTree 4 := .split 3 9 node0 node1

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 10 ![.empty, .empty, node11, .empty]

private def node13 : MidTree 4 := .split 1 14 node12 node8

private def node14 : MidTree 4 := .split 3 2 node9 node13

private def node15 : MidTree 4 := .split 1 16 node14 node8

private def node16 : MidTree 4 := .split 2 17 node0 node15

private def node17 : MidTree 4 := .split 3 5 node16 node1

private def node18 : MidTree 4 := .split 1 11 node5 node17

private def node19 : MidTree 4 := .split 2 11 node0 node18

private def node20 : MidTree 4 := .split 3 11 node19 node1

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .midState node1

private def node23 : MidTree 4 := .split 3 16 node6 node22

private def node24 : MidTree 4 := .split 1 13 node23 node23

private def node25 : MidTree 4 := .split 0 10 node24 node4

private def node26 : MidTree 4 := .split 3 10 node6 node25

private def node27 : MidTree 4 := .askAt 1 10 ![.empty, .empty, node26, node22]

private def node28 : MidTree 4 := .split 0 14 node7 node8

private def node29 : MidTree 4 := .split 2 20 node0 node28

private def node30 : MidTree 4 := .split 0 14 node12 node8

private def node31 : MidTree 4 := .split 2 20 node0 node30

private def node32 : MidTree 4 := .split 3 2 node29 node31

private def node33 : MidTree 4 := .split 0 16 node32 node8

private def node34 : MidTree 4 := .split 2 17 node0 node33

private def node35 : MidTree 4 := .split 3 5 node34 node1

private def node36 : MidTree 4 := .split 0 12 node27 node35

private def node37 : MidTree 4 := .split 2 11 node0 node36

private def node38 : MidTree 4 := .split 3 11 node37 node1

private def node39 : MidTree 4 := .endState node38

private def node40 : MidTree 4 := .split 3 11 node0 node1

private def node41 : MidTree 4 := .endState node40

private def node42 : MidTree 4 := .ask 7 ![node21, node39, node41, node4]

private def node43 : MidTree 4 := .endState node42

private def node44 : MidTree 4 := .split 1 11 node23 node23

private def node45 : MidTree 4 := .split 0 10 node44 node4

private def node46 : MidTree 4 := .split 3 10 node6 node45

private def node47 : MidTree 4 := .askAt 1 10 ![.empty, .empty, node46, node22]

private def node48 : MidTree 4 := .split 1 13 node7 node8

private def node49 : MidTree 4 := .split 1 13 node12 node8

private def node50 : MidTree 4 := .split 3 2 node48 node49

private def node51 : MidTree 4 := .split 1 15 node50 node8

private def node52 : MidTree 4 := .split 2 18 node0 node51

private def node53 : MidTree 4 := .split 3 5 node52 node1

private def node54 : MidTree 4 := .split 1 11 node5 node53

private def node55 : MidTree 4 := .split 2 13 node0 node54

private def node56 : MidTree 4 := .split 3 10 node55 node1

private def node57 : MidTree 4 := .endState node56

private def node58 : MidTree 4 := .split 0 13 node27 node8

private def node59 : MidTree 4 := .split 2 13 node0 node58

private def node60 : MidTree 4 := .split 3 10 node59 node1

private def node61 : MidTree 4 := .endState node60

private def node62 : MidTree 4 := .ask 7 ![node57, node61, node3, node4]

private def node63 : MidTree 4 := .split 0 11 node47 node62

private def node64 : MidTree 4 := .split 2 11 node0 node63

private def node65 : MidTree 4 := .split 3 11 node64 node1

private def node66 : MidTree 4 := .midState node65

private def node67 : MidTree 4 := .ask 6 ![node43, node66, node41, node4]

private def node68 : MidTree 4 := .endState node67

private def node69 : MidTree 4 := .split 3 14 node6 node22

private def node70 : MidTree 4 := .split 1 5 node69 node69

private def node71 : MidTree 4 := .split 0 5 node70 node4

private def node72 : MidTree 4 := .split 3 17 node71 node22

private def node73 : MidTree 4 := .split 1 15 node69 node69

private def node74 : MidTree 4 := .split 0 5 node73 node4

private def node75 : MidTree 4 := .split 3 17 node74 node22

private def node76 : MidTree 4 := .split 1 10 node72 node75

private def node77 : MidTree 4 := .split 0 10 node76 node4

private def node78 : MidTree 4 := .split 3 11 node6 node77

private def node79 : MidTree 4 := .askAt 1 10 ![.empty, .empty, node78, node22]

private def node80 : MidTree 4 := .midState node79

private def node81 : MidTree 4 := .askAt 1 5 ![node68, node80, node41, node4]

private def node82 : MidTree 4 := .endState node81

private def node83 : MidTree 4 := .split 3 8 node0 node1

private def node84 : MidTree 4 := .split 0 5 node69 node4

private def node85 : MidTree 4 := .split 1 11 node84 node84

private def node86 : MidTree 4 := .split 0 10 node85 node4

private def node87 : MidTree 4 := .split 3 9 node6 node86

private def node88 : MidTree 4 := .askAt 1 10 ![.empty, .empty, node87, .empty]

private def node89 : MidTree 4 := .endState node83

private def node90 : MidTree 4 := .ask 10 ![.empty, .empty, node89, .empty]

private def node91 : MidTree 4 := .split 1 13 node90 node8

private def node92 : MidTree 4 := .split 3 2 node48 node91

private def node93 : MidTree 4 := .split 1 15 node92 node8

private def node94 : MidTree 4 := .split 2 18 node0 node93

private def node95 : MidTree 4 := .split 3 7 node49 node1

private def node96 : MidTree 4 := .split 1 15 node95 node8

private def node97 : MidTree 4 := .split 2 18 node0 node96

private def node98 : MidTree 4 := .split 3 4 node94 node97

private def node99 : MidTree 4 := .split 1 11 node5 node98

private def node100 : MidTree 4 := .split 2 13 node0 node99

private def node101 : MidTree 4 := .split 3 9 node100 node1

private def node102 : MidTree 4 := .endState node101

private def node103 : MidTree 4 := .split 3 9 node59 node1

private def node104 : MidTree 4 := .endState node103

private def node105 : MidTree 4 := .ask 7 ![node102, node104, node11, node4]

private def node106 : MidTree 4 := .split 0 11 node88 node105

private def node107 : MidTree 4 := .split 3 8 node106 node1

private def node108 : MidTree 4 := .split 2 11 node83 node107

private def node109 : MidTree 4 := .midState node108

private def node110 : MidTree 4 := .split 1 11 node10 node10

private def node111 : MidTree 4 := .endState node110

private def node112 : MidTree 4 := .ask 6 ![node43, node109, node111, node4]

private def node113 : MidTree 4 := .endState node112

private def node114 : MidTree 4 := .midState node7

private def node115 : MidTree 4 := .askAt 1 5 ![node113, node114, node6, .empty]

private def node116 : MidTree 4 := .endState node115

private def node117 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node116]

private def node118 : MidTree 4 := .endState node117

private def node119 : MidTree 4 := .ask 8 ![node41, .empty, .empty, node6]

private def node120 : MidTree 4 := .endState node119

private def node121 : MidTree 4 := .ask 4 ![node41, node120, .empty, node6]

private def node122 : MidTree 4 := .endState node121

private def node123 : MidTree 4 := .ask 3 ![.empty, .empty, node41, node4]

private def node124 : MidTree 4 := .endState node123

private def node125 : MidTree 4 := .ask 7 ![.empty, node124, node41, node4]

private def node126 : MidTree 4 := .endState node125

private def node127 : MidTree 4 := .ask 1 ![node4, .empty, .empty, .empty]

private def node128 : MidTree 4 := .midState node127

private def node129 : MidTree 4 := .split 3 12 node0 node1

private def node130 : MidTree 4 := .split 1 11 node129 node129

private def node131 : MidTree 4 := .endState node130

private def node132 : MidTree 4 := .endState node129

private def node133 : MidTree 4 := .midState node0

private def node134 : MidTree 4 := .split 3 11 node133 node4

private def node135 : MidTree 4 := .ask 1 ![node134, .empty, .empty, node133]

private def node136 : MidTree 4 := .split 2 8 node119 node135

private def node137 : MidTree 4 := .split 3 12 node0 node136

private def node138 : MidTree 4 := .endState node137

private def node139 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node6]

private def node140 : MidTree 4 := .ask 1 ![node41, .empty, .empty, node6]

private def node141 : MidTree 4 := .split 1 7 node139 node140

private def node142 : MidTree 4 := .split 3 13 node0 node1

private def node143 : MidTree 4 := .endState node142

private def node144 : MidTree 4 := .ask 1 ![node143, .empty, .empty, .empty]

private def node145 : MidTree 4 := .split 1 7 node139 node144

private def node146 : MidTree 4 := .split 3 17 node141 node145

private def node147 : MidTree 4 := .split 0 6 node146 node1

private def node148 : MidTree 4 := .split 1 11 node147 node140

private def node149 : MidTree 4 := .split 3 12 node0 node148

private def node150 : MidTree 4 := .endState node149

private def node151 : MidTree 4 := .ask 4 ![node132, node138, node150, node6]

private def node152 : MidTree 4 := .ask 1 ![node132, .empty, .empty, .empty]

private def node153 : MidTree 4 := .split 2 8 node151 node152

private def node154 : MidTree 4 := .ask 8 ![node132, .empty, .empty, node6]

private def node155 : MidTree 4 := .split 3 12 node133 node4

private def node156 : MidTree 4 := .ask 1 ![node155, .empty, .empty, .empty]

private def node157 : MidTree 4 := .split 2 8 node154 node156

private def node158 : MidTree 4 := .split 3 13 node0 node157

private def node159 : MidTree 4 := .endState node158

private def node160 : MidTree 4 := .split 1 7 node139 node152

private def node161 : MidTree 4 := .split 0 6 node160 node1

private def node162 : MidTree 4 := .split 1 11 node161 node152

private def node163 : MidTree 4 := .split 3 13 node0 node162

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .ask 4 ![node143, node159, node164, node6]

private def node166 : MidTree 4 := .split 2 8 node165 node144

private def node167 : MidTree 4 := .split 3 18 node153 node166

private def node168 : MidTree 4 := .split 0 5 node167 node1

private def node169 : MidTree 4 := .split 3 7 node133 node4

private def node170 : MidTree 4 := .split 2 13 node6 node169

private def node171 : MidTree 4 := .split 1 11 node170 node170

private def node172 : MidTree 4 := .split 3 12 node171 node4

private def node173 : MidTree 4 := .askAt 1 1 ![node172, .empty, .empty, .empty]

private def node174 : MidTree 4 := .split 2 11 node168 node173

private def node175 : MidTree 4 := .split 3 13 node0 node174

private def node176 : MidTree 4 := .split 0 10 node175 node142

private def node177 : MidTree 4 := .midState node176

private def node178 : MidTree 4 := .split 2 8 node139 node152

private def node179 : MidTree 4 := .split 3 14 node0 node178

private def node180 : MidTree 4 := .split 0 2 node179 node1

private def node181 : MidTree 4 := .split 2 6 node139 node180

private def node182 : MidTree 4 := .split 2 8 node139 node144

private def node183 : MidTree 4 := .split 2 8 node139 node127

private def node184 : MidTree 4 := .split 3 20 node182 node183

private def node185 : MidTree 4 := .split 0 2 node184 node1

private def node186 : MidTree 4 := .split 2 6 node139 node185

private def node187 : MidTree 4 := .split 3 17 node181 node186

private def node188 : MidTree 4 := .split 0 5 node187 node1

private def node189 : MidTree 4 := .split 3 6 node133 node4

private def node190 : MidTree 4 := .split 1 9 node189 node189

private def node191 : MidTree 4 := .split 2 12 node6 node190

private def node192 : MidTree 4 := .split 3 11 node191 node4

private def node193 : MidTree 4 := .askAt 1 1 ![node192, .empty, .empty, node133]

private def node194 : MidTree 4 := .split 2 10 node188 node193

private def node195 : MidTree 4 := .split 0 10 node194 node1

private def node196 : MidTree 4 := .split 3 11 node0 node195

private def node197 : MidTree 4 := .endState node196

private def node198 : MidTree 4 := .split 1 8 node139 node152

private def node199 : MidTree 4 := .split 0 1 node198 node1

private def node200 : MidTree 4 := .split 1 9 node199 node152

private def node201 : MidTree 4 := .split 3 14 node0 node200

private def node202 : MidTree 4 := .split 0 2 node201 node1

private def node203 : MidTree 4 := .split 1 8 node139 node144

private def node204 : MidTree 4 := .split 0 1 node203 node1

private def node205 : MidTree 4 := .split 1 8 node139 node127

private def node206 : MidTree 4 := .split 0 1 node205 node1

private def node207 : MidTree 4 := .split 3 20 node204 node206

private def node208 : MidTree 4 := .split 1 9 node207 node144

private def node209 : MidTree 4 := .split 0 2 node208 node1

private def node210 : MidTree 4 := .split 3 17 node202 node209

private def node211 : MidTree 4 := .split 1 6 node139 node210

private def node212 : MidTree 4 := .split 0 5 node211 node1

private def node213 : MidTree 4 := .split 1 11 node212 node140

private def node214 : MidTree 4 := .split 0 10 node213 node1

private def node215 : MidTree 4 := .split 3 11 node0 node214

private def node216 : MidTree 4 := .endState node215

private def node217 : MidTree 4 := .ask 4 ![node41, node197, node216, node6]

private def node218 : MidTree 4 := .endState node217

private def node219 : MidTree 4 := .ask 5 ![node131, node177, node218, node6]

private def node220 : MidTree 4 := .endState node219

private def node221 : MidTree 4 := .askAt 1 6 ![node4, node128, node220, .empty]

private def node222 : MidTree 4 := .endState node221

private def node223 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node222]

private def node224 : MidTree 4 := .endState node223

private def node225 : MidTree 4 := .ask 10 ![node126, .empty, node224, .empty]

private def node226 : MidTree 4 := .midState node225

private def node227 : MidTree 4 := .ask 1 ![node118, .empty, node122, node226]

private def node228 : MidTree 4 := .endState node227

private def node229 : MidTree 4 := .endState node140

private def node230 : MidTree 4 := .ask 1 ![node118, .empty, node122, .empty]

private def node231 : MidTree 4 := .endState node230

private def node232 : MidTree 4 := .ask 7 ![node124, .empty, node229, node231]

private def node233 : MidTree 4 := .endState node232

private def node234 : MidTree 4 := .ask 10 ![node126, node233, node224, .empty]

private def node235 : MidTree 4 := .endState node234

private def node236 : MidTree 4 := .ask 4 ![node82, node228, node216, node235]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (equalGuardCells 11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node236.checkMoves 11 (expand 0 0) (fun n => expand n 1)
    (fun n => expand n 2) 10 none (equalGuardCells 11) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (low : 7*b ≤ 4*d) (high : 1*d ≤ 2*b)
    (vs : S.v = ![b,b,b,d]) (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) : 2*S.L ≤ 3*b+d := by
  let α (r : Fin 2) : ℝ := (![(2*b-1*d)/1,d-(7/4)*b] : Fin 2 → ℝ) r / (4/1)
  have nn (r) : 0≤α r := by fin_cases r <;> norm_num [α] <;> linarith
  have posV (i) : 0<S.v i := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := anchored_metric_bound (by decide : 0<11) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) node236 10 dead S h α nn posV ?_ left right
  · simp only [Fin.sum_univ_two] at bound; norm_num [pos,α] at bound; linarith
  · intro g j i; rw [vs,Fin.sum_univ_two]; fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,α,cost,cost0,cost1,cost2,cost3] <;> linarith

end AnchoredMiddle

end Patrolling
