import Bound.AnchoredMetric

namespace Patrolling

namespace AnchoredTwo

def pos (i : Fin 2) (j : Fin 16) : ℕ :=
  (#[#[0,18,24,24,30,36,36,42,48,54,54,60,66,66,72,90],
    #[0,18,24,27,30,36,39,42,51,54,57,63,66,69,75,93]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[18,18,18,36],
    #[18,18,18,39]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,9,9,11,11,13,13,15,15,15,15,17,17,21,21,29],
    #[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,9,9,11,11,13,13,15,15,15,15,17,17,21,21,29],
    #[0,0,1,1,1,1,1,1,1,1,3,3,3,3,5,5,9,9,11,11,13,13,15,15,15,15,17,17,21,21,29],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,3,3,5,5,7,7,9,9,11,11,19]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[1,9,9,13,13,15,15,15,15,17,17,19,19,21,21,25,25,27,27,27,27,29,29,29,29,29,29,29,29,30,30],
    #[1,9,9,13,13,15,15,15,15,17,17,19,19,21,21,25,25,27,27,27,27,29,29,29,29,29,29,29,29,30,30],
    #[1,9,9,13,13,15,15,15,15,17,17,19,19,21,21,25,25,27,27,27,27,29,29,29,29,29,29,29,29,30,30],
    #[11,19,19,21,21,23,23,25,25,27,27,29,29,29,29,29,29,29,29,30,30,30,30,30,30,30,30,30,30,30,30]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[12,12,12,24],
    #[12,12,12,26]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[0,0,1,1,1,1,1,1,3,3,5,5,7,7,9,9,13,13,15,15,15,15,17,17,19,19,21,21,23,23,29],
    #[0,0,1,1,1,1,1,1,3,3,5,5,7,7,9,9,13,13,15,15,15,15,17,17,19,19,21,21,23,23,29],
    #[0,0,1,1,1,1,1,1,3,3,5,5,7,7,9,9,13,13,15,15,15,15,17,17,19,19,21,21,23,23,29],
    #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,5,5,7,7,9,9,11,11,13,13,15,15,15,15,25]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[1,7,7,9,9,11,11,13,13,15,15,15,15,17,17,21,21,23,23,25,25,27,27,29,29,29,29,29,29,30,30],
    #[1,7,7,9,9,11,11,13,13,15,15,15,15,17,17,21,21,23,23,25,25,27,27,29,29,29,29,29,29,30,30],
    #[1,7,7,9,9,11,11,13,13,15,15,15,15,17,17,21,21,23,23,25,25,27,27,29,29,29,29,29,29,30,30],
    #[5,15,15,15,15,17,17,19,19,21,21,23,23,25,25,29,29,29,29,29,29,29,29,29,29,30,30,30,30,30,30]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[6,6,6,12],
    #[6,6,6,13]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[0,0,1,1,3,3,3,3,5,5,9,9,9,9,11,11,15,15,15,15,17,17,21,21,21,21,23,23,27,27,29],
    #[0,0,1,1,3,3,3,3,5,5,9,9,9,9,11,11,15,15,15,15,17,17,21,21,21,21,23,23,27,27,29],
    #[0,0,1,1,3,3,3,3,5,5,9,9,9,9,11,11,15,15,15,15,17,17,21,21,21,21,23,23,27,27,29],
    #[0,0,1,1,1,1,1,1,1,1,3,3,5,5,7,7,11,11,13,13,15,15,15,15,17,17,19,19,21,21,29]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[1,3,3,7,7,9,9,9,9,13,13,15,15,15,15,19,19,21,21,21,21,25,25,27,27,27,27,29,29,30,30],
    #[1,3,3,7,7,9,9,9,9,13,13,15,15,15,15,19,19,21,21,21,21,25,25,27,27,27,27,29,29,30,30],
    #[1,3,3,7,7,9,9,9,9,13,13,15,15,15,15,19,19,21,21,21,21,25,25,27,27,27,27,29,29,30,30],
    #[1,9,9,11,11,13,13,15,15,15,15,17,17,19,19,23,23,25,25,27,27,29,29,29,29,29,29,29,29,30,30]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 2 → Fin 4 → ℕ := ![![cost0,cost1,cost2]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 15 → ℕ := ![![lo0,lo1,lo2]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 15 → ℕ := ![![hi0,hi1,hi2]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![2/3]

private def node0 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 14 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 14 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .split 3 16 node0 node1

private def node7 : MidTree 4 := .split 0 20 node6 node6

private def node8 : MidTree 4 := .split 1 18 node7 node7

private def node9 : MidTree 4 := .split 3 10 node0 node8

private def node10 : MidTree 4 := .endState node9

private def node11 : MidTree 4 := .ask 14 ![.empty, .empty, node10, .empty]

private def node12 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, node4]

private def node13 : MidTree 4 := .split 1 19 node11 node12

private def node14 : MidTree 4 := .split 3 12 node0 node1

private def node15 : MidTree 4 := .endState node14

private def node16 : MidTree 4 := .ask 14 ![.empty, .empty, node15, .empty]

private def node17 : MidTree 4 := .split 1 19 node16 node12

private def node18 : MidTree 4 := .split 3 3 node13 node17

private def node19 : MidTree 4 := .split 1 22 node18 node12

private def node20 : MidTree 4 := .split 2 23 node0 node19

private def node21 : MidTree 4 := .split 1 19 node5 node12

private def node22 : MidTree 4 := .split 3 11 node21 node1

private def node23 : MidTree 4 := .split 1 22 node22 node12

private def node24 : MidTree 4 := .split 2 23 node0 node23

private def node25 : MidTree 4 := .split 3 7 node20 node24

private def node26 : MidTree 4 := .split 1 15 node5 node25

private def node27 : MidTree 4 := .split 2 15 node0 node26

private def node28 : MidTree 4 := .split 3 15 node27 node1

private def node29 : MidTree 4 := .endState node28

private def node30 : MidTree 4 := .endState node0

private def node31 : MidTree 4 := .midState node1

private def node32 : MidTree 4 := .split 3 18 node30 node31

private def node33 : MidTree 4 := .split 1 16 node32 node32

private def node34 : MidTree 4 := .split 0 7 node33 node4

private def node35 : MidTree 4 := .split 3 22 node34 node31

private def node36 : MidTree 4 := .split 0 7 node32 node4

private def node37 : MidTree 4 := .split 3 22 node36 node31

private def node38 : MidTree 4 := .split 1 20 node35 node37

private def node39 : MidTree 4 := .split 0 14 node38 node4

private def node40 : MidTree 4 := .split 3 14 node30 node39

private def node41 : MidTree 4 := .ask 14 ![.empty, .empty, node40, node31]

private def node42 : MidTree 4 := .split 1 20 node6 node6

private def node43 : MidTree 4 := .split 0 19 node42 node42

private def node44 : MidTree 4 := .split 3 10 node0 node43

private def node45 : MidTree 4 := .endState node44

private def node46 : MidTree 4 := .ask 14 ![.empty, .empty, node45, .empty]

private def node47 : MidTree 4 := .split 0 19 node46 node12

private def node48 : MidTree 4 := .split 2 27 node0 node47

private def node49 : MidTree 4 := .split 0 19 node16 node12

private def node50 : MidTree 4 := .split 2 27 node0 node49

private def node51 : MidTree 4 := .split 3 3 node48 node50

private def node52 : MidTree 4 := .split 0 21 node51 node12

private def node53 : MidTree 4 := .split 2 23 node0 node52

private def node54 : MidTree 4 := .split 0 19 node5 node12

private def node55 : MidTree 4 := .split 2 27 node0 node54

private def node56 : MidTree 4 := .split 3 11 node55 node1

private def node57 : MidTree 4 := .split 0 21 node56 node12

private def node58 : MidTree 4 := .split 2 23 node0 node57

private def node59 : MidTree 4 := .split 3 7 node53 node58

private def node60 : MidTree 4 := .split 0 17 node41 node59

private def node61 : MidTree 4 := .split 2 15 node0 node60

private def node62 : MidTree 4 := .split 3 15 node61 node1

private def node63 : MidTree 4 := .endState node62

private def node64 : MidTree 4 := .split 3 15 node0 node1

private def node65 : MidTree 4 := .endState node64

private def node66 : MidTree 4 := .ask 10 ![node29, node63, node65, node4]

private def node67 : MidTree 4 := .endState node66

private def node68 : MidTree 4 := .split 3 17 node30 node31

private def node69 : MidTree 4 := .split 0 2 node68 node4

private def node70 : MidTree 4 := .split 1 7 node69 node69

private def node71 : MidTree 4 := .split 0 4 node70 node4

private def node72 : MidTree 4 := .split 3 19 node71 node31

private def node73 : MidTree 4 := .split 1 13 node69 node69

private def node74 : MidTree 4 := .split 0 4 node73 node4

private def node75 : MidTree 4 := .split 3 19 node74 node31

private def node76 : MidTree 4 := .split 1 10 node72 node75

private def node77 : MidTree 4 := .split 0 7 node76 node4

private def node78 : MidTree 4 := .split 3 23 node77 node31

private def node79 : MidTree 4 := .split 1 19 node69 node69

private def node80 : MidTree 4 := .split 0 4 node79 node4

private def node81 : MidTree 4 := .split 3 19 node80 node31

private def node82 : MidTree 4 := .split 1 25 node69 node69

private def node83 : MidTree 4 := .split 0 4 node82 node4

private def node84 : MidTree 4 := .split 3 19 node83 node31

private def node85 : MidTree 4 := .split 1 22 node81 node84

private def node86 : MidTree 4 := .split 0 7 node85 node4

private def node87 : MidTree 4 := .split 3 23 node86 node31

private def node88 : MidTree 4 := .split 1 16 node78 node87

private def node89 : MidTree 4 := .split 0 14 node88 node4

private def node90 : MidTree 4 := .split 3 15 node30 node89

private def node91 : MidTree 4 := .ask 14 ![.empty, .empty, node90, node31]

private def node92 : MidTree 4 := .midState node91

private def node93 : MidTree 4 := .ask 8 ![node67, node92, node3, node4]

private def node94 : MidTree 4 := .endState node93

private def node95 : MidTree 4 := .midState node0

private def node96 : MidTree 4 := .ask 13 ![.empty, .empty, node95, .empty]

private def node97 : MidTree 4 := .split 3 11 node0 node1

private def node98 : MidTree 4 := .split 0 15 node97 node97

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .ask 14 ![.empty, .empty, node99, .empty]

private def node101 : MidTree 4 := .endState node97

private def node102 : MidTree 4 := .ask 14 ![.empty, .empty, node101, .empty]

private def node103 : MidTree 4 := .split 1 20 node102 node12

private def node104 : MidTree 4 := .split 1 20 node5 node12

private def node105 : MidTree 4 := .split 3 5 node103 node104

private def node106 : MidTree 4 := .split 2 22 node0 node105

private def node107 : MidTree 4 := .split 1 14 node5 node106

private def node108 : MidTree 4 := .split 3 11 node107 node1

private def node109 : MidTree 4 := .endState node108

private def node110 : MidTree 4 := .ask 6 ![.empty, .empty, node3, node4]

private def node111 : MidTree 4 := .split 0 20 node5 node110

private def node112 : MidTree 4 := .split 3 11 node111 node1

private def node113 : MidTree 4 := .endState node112

private def node114 : MidTree 4 := .ask 10 ![node109, node113, node101, node4]

private def node115 : MidTree 4 := .split 0 18 node100 node114

private def node116 : MidTree 4 := .split 2 23 node0 node115

private def node117 : MidTree 4 := .split 0 12 node96 node116

private def node118 : MidTree 4 := .split 2 15 node0 node117

private def node119 : MidTree 4 := .midState node118

private def node120 : MidTree 4 := .ask 7 ![node94, node119, node30, .empty]

private def node121 : MidTree 4 := .endState node120

private def node122 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node121]

private def node123 : MidTree 4 := .endState node122

private def node124 : MidTree 4 := .midState node96

private def node125 : MidTree 4 := .ask 7 ![node94, node124, node30, .empty]

private def node126 : MidTree 4 := .endState node125

private def node127 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node126]

private def node128 : MidTree 4 := .endState node127

private def node129 : MidTree 4 := .ask 9 ![node65, .empty, .empty, node30]

private def node130 : MidTree 4 := .endState node129

private def node131 : MidTree 4 := .ask 5 ![node65, node130, .empty, node30]

private def node132 : MidTree 4 := .endState node131

private def node133 : MidTree 4 := .ask 6 ![.empty, .empty, node65, node4]

private def node134 : MidTree 4 := .endState node133

private def node135 : MidTree 4 := .ask 10 ![.empty, node134, node65, node4]

private def node136 : MidTree 4 := .endState node135

private def node137 : MidTree 4 := .ask 2 ![node31, .empty, .empty, .empty]

private def node138 : MidTree 4 := .midState node137

private def node139 : MidTree 4 := .split 3 11 node95 node4

private def node140 : MidTree 4 := .split 1 8 node139 node139

private def node141 : MidTree 4 := .split 2 23 node30 node140

private def node142 : MidTree 4 := .split 3 7 node95 node141

private def node143 : MidTree 4 := .split 1 20 node139 node139

private def node144 : MidTree 4 := .split 2 23 node30 node143

private def node145 : MidTree 4 := .split 3 7 node95 node144

private def node146 : MidTree 4 := .split 1 14 node142 node145

private def node147 : MidTree 4 := .split 2 16 node30 node146

private def node148 : MidTree 4 := .split 3 15 node147 node4

private def node149 : MidTree 4 := .ask 1 ![node148, .empty, .empty, node95]

private def node150 : MidTree 4 := .midState node149

private def node151 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, node30]

private def node152 : MidTree 4 := .ask 1 ![node65, .empty, .empty, node30]

private def node153 : MidTree 4 := .split 2 9 node151 node152

private def node154 : MidTree 4 := .split 3 18 node0 node1

private def node155 : MidTree 4 := .endState node154

private def node156 : MidTree 4 := .ask 1 ![node155, .empty, .empty, .empty]

private def node157 : MidTree 4 := .split 2 9 node151 node156

private def node158 : MidTree 4 := .split 3 23 node153 node157

private def node159 : MidTree 4 := .split 0 7 node158 node1

private def node160 : MidTree 4 := .split 3 12 node95 node4

private def node161 : MidTree 4 := .split 1 6 node160 node160

private def node162 : MidTree 4 := .split 2 23 node30 node161

private def node163 : MidTree 4 := .split 3 8 node95 node162

private def node164 : MidTree 4 := .split 1 14 node160 node160

private def node165 : MidTree 4 := .split 2 23 node30 node164

private def node166 : MidTree 4 := .split 3 8 node95 node165

private def node167 : MidTree 4 := .split 1 10 node163 node166

private def node168 : MidTree 4 := .split 2 17 node30 node167

private def node169 : MidTree 4 := .split 3 15 node168 node4

private def node170 : MidTree 4 := .ask 1 ![node169, .empty, .empty, node95]

private def node171 : MidTree 4 := .split 2 13 node159 node170

private def node172 : MidTree 4 := .split 0 14 node171 node1

private def node173 : MidTree 4 := .split 3 15 node0 node172

private def node174 : MidTree 4 := .endState node173

private def node175 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node176 : MidTree 4 := .endState node175

private def node177 : MidTree 4 := .ask 1 ![node65, .empty, .empty, node176]

private def node178 : MidTree 4 := .split 1 10 node151 node177

private def node179 : MidTree 4 := .split 0 1 node178 node1

private def node180 : MidTree 4 := .split 1 12 node179 node152

private def node181 : MidTree 4 := .endState node6

private def node182 : MidTree 4 := .ask 1 ![node181, .empty, .empty, .empty]

private def node183 : MidTree 4 := .split 1 10 node151 node182

private def node184 : MidTree 4 := .split 0 1 node183 node1

private def node185 : MidTree 4 := .split 1 12 node184 node182

private def node186 : MidTree 4 := .split 3 19 node180 node185

private def node187 : MidTree 4 := .split 0 3 node186 node1

private def node188 : MidTree 4 := .split 1 10 node151 node156

private def node189 : MidTree 4 := .split 0 1 node188 node1

private def node190 : MidTree 4 := .split 2 10 node64 node64

private def node191 : MidTree 4 := .split 1 11 node190 node190

private def node192 : MidTree 4 := .split 3 20 node191 node1

private def node193 : MidTree 4 := .endState node192

private def node194 : MidTree 4 := .ask 1 ![node193, .empty, .empty, .empty]

private def node195 : MidTree 4 := .split 1 10 node151 node194

private def node196 : MidTree 4 := .split 0 1 node195 node1

private def node197 : MidTree 4 := .split 3 27 node189 node196

private def node198 : MidTree 4 := .split 1 12 node197 node156

private def node199 : MidTree 4 := .split 0 3 node198 node1

private def node200 : MidTree 4 := .split 3 23 node187 node199

private def node201 : MidTree 4 := .split 1 8 node151 node200

private def node202 : MidTree 4 := .split 0 7 node201 node1

private def node203 : MidTree 4 := .split 1 15 node202 node152

private def node204 : MidTree 4 := .split 0 14 node203 node1

private def node205 : MidTree 4 := .split 3 15 node0 node204

private def node206 : MidTree 4 := .endState node205

private def node207 : MidTree 4 := .ask 5 ![node65, node174, node206, node30]

private def node208 : MidTree 4 := .endState node207

private def node209 : MidTree 4 := .ask 7 ![node65, node150, node208, node30]

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .ask 8 ![node4, node138, node210, .empty]

private def node212 : MidTree 4 := .endState node211

private def node213 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, node212]

private def node214 : MidTree 4 := .endState node213

private def node215 : MidTree 4 := .ask 14 ![node136, .empty, node214, .empty]

private def node216 : MidTree 4 := .endState node215

private def node217 : MidTree 4 := .ask 1 ![node128, .empty, node132, node216]

private def node218 : MidTree 4 := .endState node217

private def node219 : MidTree 4 := .endState node152

private def node220 : MidTree 4 := .ask 1 ![node128, .empty, node132, .empty]

private def node221 : MidTree 4 := .endState node220

private def node222 : MidTree 4 := .ask 10 ![node134, .empty, node219, node221]

private def node223 : MidTree 4 := .endState node222

private def node224 : MidTree 4 := .ask 14 ![node136, node223, node214, .empty]

private def node225 : MidTree 4 := .endState node224

private def node226 : MidTree 4 := .ask 5 ![node123, node218, node206, node225]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (equalGuardCells 15)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node226.checkMoves 15 (expand 0 0) (fun n => expand n 1)
    (fun n => expand n 2) 10 none (equalGuardCells 15) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (low : 2*b ≤ 1*d) (high : 6*d ≤ 13*b)
    (vs : S.v = ![b,b,b,d]) (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) : 2*S.L ≤ 3*b+d := by
  let α (r : Fin 2) : ℝ := (![(13*b-6*d)/6,d-(2/1)*b] : Fin 2 → ℝ) r / (3/1)
  have nn (r) : 0≤α r := by fin_cases r <;> norm_num [α] <;> linarith
  have posV (i) : 0<S.v i := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := anchored_metric_bound (by decide : 0<15) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) node226 10 dead S h α nn posV ?_ left right
  · simp only [Fin.sum_univ_two] at bound; norm_num [pos,α] at bound; linarith
  · intro g j i; rw [vs,Fin.sum_univ_two]; fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,α,cost,cost0,cost1,cost2] <;> linarith

end AnchoredTwo

end Patrolling
