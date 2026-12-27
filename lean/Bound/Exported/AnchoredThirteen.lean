import Bound.AnchoredMetric

namespace Patrolling

namespace AnchoredThirteen

def pos (i : Fin 2) (j : Fin 18) : ℕ :=
  (#[#[0,12,26,36,48,60,72,78,84,102,108,114,126,138,150,160,174,186],
    #[0,12,27,36,48,60,72,81,84,105,108,117,129,141,153,162,177,189]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[36,36,36,78],
    #[36,36,36,81]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,0,0,0,0,1,1,3,3,3,3,7,7,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,23,23,27,27,29],
    #[0,0,0,0,0,0,1,1,3,3,3,3,7,7,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,23,23,27,27,29],
    #[0,0,0,0,0,0,1,1,3,3,3,3,7,7,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,23,23,27,27,29],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[5,7,7,11,11,11,11,15,15,17,17,19,19,21,21,23,23,25,25,27,27,27,27,31,31,31,31,33,33,34,34,34,34,34,34],
    #[5,7,7,11,11,11,11,15,15,17,17,19,19,21,21,23,23,25,25,27,27,27,27,31,31,31,31,33,33,34,34,34,34,34,34],
    #[5,7,7,11,11,11,11,15,15,17,17,19,19,21,21,23,23,25,25,27,27,27,27,31,31,31,31,33,33,34,34,34,34,34,34],
    #[13,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,33,33,34,34,34,34,34,34,34,34,34,34,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[24,24,24,52],
    #[24,24,24,54]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,3,3,7,7,9,9,9,9,11,11,15,15,17,17,17,17,19,19,23,23,25,25,25,25,29,29,31],
    #[0,0,0,0,1,1,3,3,3,3,7,7,9,9,9,9,11,11,15,15,17,17,17,17,19,19,23,23,25,25,25,25,29,29,31],
    #[0,0,0,0,1,1,3,3,3,3,7,7,9,9,9,9,11,11,15,15,17,17,17,17,19,19,23,23,25,25,25,25,29,29,31],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,5,5,9,9,9,9,11,11,13,13,17,17,17,17,21,21,23,23,25]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[3,5,5,9,9,9,9,11,11,15,15,17,17,17,17,19,19,23,23,25,25,25,25,27,27,31,31,31,31,33,33,34,34,34,34],
    #[3,5,5,9,9,9,9,11,11,15,15,17,17,17,17,19,19,23,23,25,25,25,25,27,27,31,31,31,31,33,33,34,34,34,34],
    #[3,5,5,9,9,9,9,11,11,15,15,17,17,17,17,19,19,23,23,25,25,25,25,27,27,31,31,31,31,33,33,34,34,34,34],
    #[9,11,11,13,13,17,17,17,17,21,21,23,23,25,25,25,25,29,29,29,29,31,31,33,33,34,34,34,34,34,34,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[12,12,12,26],
    #[12,12,12,27]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,1,1,3,3,3,3,7,7,9,9,11,11,11,11,13,13,17,17,17,17,19,19,23,23,25,25,27,27,27,27,31,31,33],
    #[0,0,1,1,3,3,3,3,7,7,9,9,11,11,11,11,13,13,17,17,17,17,19,19,23,23,25,25,27,27,27,27,31,31,33],
    #[0,0,1,1,3,3,3,3,7,7,9,9,11,11,11,11,13,13,17,17,17,17,19,19,23,23,25,25,27,27,27,27,31,31,33],
    #[0,0,0,0,1,1,1,1,3,3,5,5,7,7,9,9,9,9,13,13,15,15,17,17,17,17,21,21,23,23,25,25,27,27,31]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[1,3,3,7,7,7,7,9,9,11,11,15,15,17,17,17,17,21,21,23,23,23,23,25,25,27,27,31,31,31,31,33,33,34,34],
    #[1,3,3,7,7,7,7,9,9,11,11,15,15,17,17,17,17,21,21,23,23,23,23,25,25,27,27,31,31,31,31,33,33,34,34],
    #[1,3,3,7,7,7,7,9,9,11,11,15,15,17,17,17,17,21,21,23,23,23,23,25,25,27,27,31,31,31,31,33,33,34,34],
    #[3,7,7,9,9,11,11,13,13,17,17,17,17,19,19,21,21,25,25,25,25,27,27,29,29,31,31,33,33,33,33,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 2 → Fin 4 → ℕ := ![![cost0,cost1,cost2]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 17 → ℕ := ![![lo0,lo1,lo2]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 17 → ℕ := ![![hi0,hi1,hi2]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![2/3]

private def node0 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 16 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 14 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node0

private def node7 : MidTree 4 := .ask 14 ![.empty, .empty, node6, .empty]

private def node8 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, node4]

private def node9 : MidTree 4 := .split 1 21 node7 node8

private def node10 : MidTree 4 := .split 3 17 node0 node1

private def node11 : MidTree 4 := .split 0 21 node10 node10

private def node12 : MidTree 4 := .split 1 19 node11 node11

private def node13 : MidTree 4 := .split 3 11 node0 node12

private def node14 : MidTree 4 := .endState node13

private def node15 : MidTree 4 := .ask 14 ![.empty, .empty, node14, .empty]

private def node16 : MidTree 4 := .split 1 21 node15 node8

private def node17 : MidTree 4 := .split 3 4 node9 node16

private def node18 : MidTree 4 := .split 1 25 node17 node8

private def node19 : MidTree 4 := .split 2 26 node0 node18

private def node20 : MidTree 4 := .split 3 14 node0 node1

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .ask 14 ![.empty, .empty, node21, node4]

private def node23 : MidTree 4 := .split 1 21 node22 node8

private def node24 : MidTree 4 := .split 3 13 node23 node1

private def node25 : MidTree 4 := .split 1 25 node24 node8

private def node26 : MidTree 4 := .split 2 26 node0 node25

private def node27 : MidTree 4 := .split 3 8 node19 node26

private def node28 : MidTree 4 := .split 1 17 node5 node27

private def node29 : MidTree 4 := .split 2 17 node0 node28

private def node30 : MidTree 4 := .split 3 17 node29 node1

private def node31 : MidTree 4 := .endState node30

private def node32 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node33 : MidTree 4 := .midState node1

private def node34 : MidTree 4 := .split 3 20 node6 node33

private def node35 : MidTree 4 := .split 0 5 node34 node4

private def node36 : MidTree 4 := .split 1 18 node35 node35

private def node37 : MidTree 4 := .split 3 17 node6 node36

private def node38 : MidTree 4 := .endState node10

private def node39 : MidTree 4 := .split 0 8 node37 node38

private def node40 : MidTree 4 := .split 1 24 node34 node34

private def node41 : MidTree 4 := .split 0 5 node40 node4

private def node42 : MidTree 4 := .split 3 17 node6 node41

private def node43 : MidTree 4 := .split 0 8 node42 node38

private def node44 : MidTree 4 := .split 1 21 node39 node43

private def node45 : MidTree 4 := .split 1 21 node10 node10

private def node46 : MidTree 4 := .endState node45

private def node47 : MidTree 4 := .split 0 14 node44 node46

private def node48 : MidTree 4 := .split 3 11 node6 node47

private def node49 : MidTree 4 := .ask 14 ![.empty, .empty, node48, .empty]

private def node50 : MidTree 4 := .split 0 22 node7 node8

private def node51 : MidTree 4 := .split 2 30 node50 node50

private def node52 : MidTree 4 := .split 0 19 node45 node45

private def node53 : MidTree 4 := .split 3 11 node0 node52

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 14 ![.empty, .empty, node54, .empty]

private def node56 : MidTree 4 := .split 0 22 node55 node8

private def node57 : MidTree 4 := .split 2 30 node56 node56

private def node58 : MidTree 4 := .split 3 4 node51 node57

private def node59 : MidTree 4 := .split 0 18 node49 node58

private def node60 : MidTree 4 := .split 2 26 node32 node59

private def node61 : MidTree 4 := .split 3 19 node6 node33

private def node62 : MidTree 4 := .split 0 5 node61 node4

private def node63 : MidTree 4 := .split 1 18 node62 node62

private def node64 : MidTree 4 := .split 3 21 node63 node33

private def node65 : MidTree 4 := .split 0 8 node64 node4

private def node66 : MidTree 4 := .split 1 24 node61 node61

private def node67 : MidTree 4 := .split 0 5 node66 node4

private def node68 : MidTree 4 := .split 3 21 node67 node33

private def node69 : MidTree 4 := .split 0 8 node68 node4

private def node70 : MidTree 4 := .split 1 21 node65 node69

private def node71 : MidTree 4 := .split 3 25 node70 node33

private def node72 : MidTree 4 := .split 0 14 node71 node4

private def node73 : MidTree 4 := .split 3 16 node6 node72

private def node74 : MidTree 4 := .ask 14 ![.empty, .empty, node73, node33]

private def node75 : MidTree 4 := .split 0 22 node22 node8

private def node76 : MidTree 4 := .split 2 30 node75 node75

private def node77 : MidTree 4 := .split 3 13 node76 node1

private def node78 : MidTree 4 := .split 0 18 node74 node77

private def node79 : MidTree 4 := .split 2 26 node0 node78

private def node80 : MidTree 4 := .split 3 8 node60 node79

private def node81 : MidTree 4 := .split 2 17 node0 node80

private def node82 : MidTree 4 := .split 3 17 node81 node1

private def node83 : MidTree 4 := .endState node82

private def node84 : MidTree 4 := .ask 11 ![node31, node83, node38, node4]

private def node85 : MidTree 4 := .endState node84

private def node86 : MidTree 4 := .split 1 11 node34 node34

private def node87 : MidTree 4 := .split 0 6 node86 node4

private def node88 : MidTree 4 := .split 3 22 node87 node33

private def node89 : MidTree 4 := .split 1 16 node34 node34

private def node90 : MidTree 4 := .split 0 6 node89 node4

private def node91 : MidTree 4 := .split 3 22 node90 node33

private def node92 : MidTree 4 := .split 1 13 node88 node91

private def node93 : MidTree 4 := .split 0 9 node92 node4

private def node94 : MidTree 4 := .split 3 26 node93 node33

private def node95 : MidTree 4 := .split 1 21 node34 node34

private def node96 : MidTree 4 := .split 0 6 node95 node4

private def node97 : MidTree 4 := .split 3 22 node96 node33

private def node98 : MidTree 4 := .split 0 6 node34 node4

private def node99 : MidTree 4 := .split 3 22 node98 node33

private def node100 : MidTree 4 := .split 1 23 node97 node99

private def node101 : MidTree 4 := .split 0 9 node100 node4

private def node102 : MidTree 4 := .split 3 26 node101 node33

private def node103 : MidTree 4 := .split 1 18 node94 node102

private def node104 : MidTree 4 := .split 0 15 node103 node4

private def node105 : MidTree 4 := .split 3 17 node6 node104

private def node106 : MidTree 4 := .ask 14 ![.empty, .empty, node105, node33]

private def node107 : MidTree 4 := .midState node106

private def node108 : MidTree 4 := .ask 9 ![node85, node107, node38, node4]

private def node109 : MidTree 4 := .endState node108

private def node110 : MidTree 4 := .midState node0

private def node111 : MidTree 4 := .ask 12 ![.empty, .empty, node110, .empty]

private def node112 : MidTree 4 := .split 1 16 node10 node10

private def node113 : MidTree 4 := .split 0 17 node112 node112

private def node114 : MidTree 4 := .split 3 11 node0 node113

private def node115 : MidTree 4 := .endState node114

private def node116 : MidTree 4 := .ask 14 ![.empty, .empty, node115, .empty]

private def node117 : MidTree 4 := .split 0 13 node111 node116

private def node118 : MidTree 4 := .split 2 26 node32 node117

private def node119 : MidTree 4 := .midState node7

private def node120 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node119]

private def node121 : MidTree 4 := .split 0 13 node120 node5

private def node122 : MidTree 4 := .split 2 26 node0 node121

private def node123 : MidTree 4 := .split 3 8 node118 node122

private def node124 : MidTree 4 := .split 2 17 node0 node123

private def node125 : MidTree 4 := .split 3 17 node124 node1

private def node126 : MidTree 4 := .endState node125

private def node127 : MidTree 4 := .ask 8 ![node109, node126, node38, node4]

private def node128 : MidTree 4 := .endState node127

private def node129 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node130 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, .empty]

private def node131 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, .empty]

private def node132 : MidTree 4 := .split 2 28 node0 node131

private def node133 : MidTree 4 := .split 1 2 node132 node132

private def node134 : MidTree 4 := .split 0 9 node130 node133

private def node135 : MidTree 4 := .split 0 9 node130 node132

private def node136 : MidTree 4 := .split 1 4 node134 node135

private def node137 : MidTree 4 := .split 2 30 node136 node131

private def node138 : MidTree 4 := .split 0 6 node129 node137

private def node139 : MidTree 4 := .split 1 9 node130 node132

private def node140 : MidTree 4 := .split 0 3 node139 node139

private def node141 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, .empty]

private def node142 : MidTree 4 := .split 2 28 node0 node141

private def node143 : MidTree 4 := .split 0 3 node142 node142

private def node144 : MidTree 4 := .split 1 11 node140 node143

private def node145 : MidTree 4 := .split 2 30 node144 node141

private def node146 : MidTree 4 := .split 1 9 node132 node132

private def node147 : MidTree 4 := .split 0 9 node139 node146

private def node148 : MidTree 4 := .split 0 9 node142 node142

private def node149 : MidTree 4 := .split 1 11 node147 node148

private def node150 : MidTree 4 := .split 2 30 node149 node141

private def node151 : MidTree 4 := .split 0 6 node145 node150

private def node152 : MidTree 4 := .split 1 7 node138 node151

private def node153 : MidTree 4 := .split 2 26 node32 node152

private def node154 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node155 : MidTree 4 := .split 0 14 node120 node22

private def node156 : MidTree 4 := .split 2 22 node154 node155

private def node157 : MidTree 4 := .split 3 14 node156 node1

private def node158 : MidTree 4 := .endState node157

private def node159 : MidTree 4 := .ask 8 ![node109, node158, node21, node4]

private def node160 : MidTree 4 := .endState node159

private def node161 : MidTree 4 := .ask 7 ![node160, .empty, .empty, .empty]

private def node162 : MidTree 4 := .split 1 21 node7 node161

private def node163 : MidTree 4 := .split 2 26 node0 node162

private def node164 : MidTree 4 := .split 1 14 node153 node163

private def node165 : MidTree 4 := .split 2 17 node0 node164

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node166]

private def node168 : MidTree 4 := .endState node167

private def node169 : MidTree 4 := .ask 10 ![node38, .empty, .empty, node6]

private def node170 : MidTree 4 := .endState node169

private def node171 : MidTree 4 := .ask 6 ![node38, node170, .empty, node6]

private def node172 : MidTree 4 := .endState node171

private def node173 : MidTree 4 := .ask 7 ![.empty, .empty, node38, node4]

private def node174 : MidTree 4 := .endState node173

private def node175 : MidTree 4 := .ask 11 ![.empty, node174, node38, node4]

private def node176 : MidTree 4 := .endState node175

private def node177 : MidTree 4 := .split 3 19 node0 node1

private def node178 : MidTree 4 := .endState node177

private def node179 : MidTree 4 := .split 3 13 node110 node4

private def node180 : MidTree 4 := .split 1 11 node179 node179

private def node181 : MidTree 4 := .split 2 25 node6 node180

private def node182 : MidTree 4 := .split 3 8 node110 node181

private def node183 : MidTree 4 := .split 1 21 node179 node179

private def node184 : MidTree 4 := .split 2 25 node6 node183

private def node185 : MidTree 4 := .split 3 8 node110 node184

private def node186 : MidTree 4 := .split 1 16 node182 node185

private def node187 : MidTree 4 := .split 2 19 node6 node186

private def node188 : MidTree 4 := .split 3 17 node187 node4

private def node189 : MidTree 4 := .ask 3 ![node188, .empty, .empty, node110]

private def node190 : MidTree 4 := .midState node189

private def node191 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, node6]

private def node192 : MidTree 4 := .split 3 18 node0 node1

private def node193 : MidTree 4 := .endState node192

private def node194 : MidTree 4 := .endState node32

private def node195 : MidTree 4 := .ask 3 ![node193, .empty, .empty, node194]

private def node196 : MidTree 4 := .split 2 12 node191 node195

private def node197 : MidTree 4 := .split 0 3 node196 node196

private def node198 : MidTree 4 := .split 3 20 node0 node1

private def node199 : MidTree 4 := .endState node198

private def node200 : MidTree 4 := .ask 3 ![node199, .empty, .empty, .empty]

private def node201 : MidTree 4 := .split 2 12 node191 node200

private def node202 : MidTree 4 := .split 0 3 node201 node201

private def node203 : MidTree 4 := .split 3 22 node197 node202

private def node204 : MidTree 4 := .split 3 14 node110 node4

private def node205 : MidTree 4 := .split 2 26 node6 node204

private def node206 : MidTree 4 := .split 1 13 node205 node205

private def node207 : MidTree 4 := .split 3 10 node110 node206

private def node208 : MidTree 4 := .split 2 20 node6 node207

private def node209 : MidTree 4 := .split 3 18 node208 node4

private def node210 : MidTree 4 := .ask 3 ![node209, .empty, .empty, node110]

private def node211 : MidTree 4 := .split 2 16 node203 node210

private def node212 : MidTree 4 := .split 0 7 node211 node1

private def node213 : MidTree 4 := .split 3 16 node32 node1

private def node214 : MidTree 4 := .split 1 13 node213 node213

private def node215 : MidTree 4 := .split 2 15 node214 node214

private def node216 : MidTree 4 := .split 3 22 node215 node1

private def node217 : MidTree 4 := .endState node216

private def node218 : MidTree 4 := .ask 3 ![node217, .empty, .empty, .empty]

private def node219 : MidTree 4 := .split 2 12 node191 node218

private def node220 : MidTree 4 := .split 0 3 node219 node219

private def node221 : MidTree 4 := .split 2 14 node213 node213

private def node222 : MidTree 4 := .split 1 13 node221 node221

private def node223 : MidTree 4 := .endState node222

private def node224 : MidTree 4 := .split 1 10 node179 node179

private def node225 : MidTree 4 := .split 2 26 node194 node224

private def node226 : MidTree 4 := .split 3 16 node225 node4

private def node227 : MidTree 4 := .split 1 16 node179 node179

private def node228 : MidTree 4 := .split 2 26 node194 node227

private def node229 : MidTree 4 := .split 3 16 node228 node4

private def node230 : MidTree 4 := .split 1 13 node226 node229

private def node231 : MidTree 4 := .split 2 20 node223 node230

private def node232 : MidTree 4 := .split 3 22 node231 node4

private def node233 : MidTree 4 := .ask 3 ![node232, .empty, .empty, .empty]

private def node234 : MidTree 4 := .split 2 16 node220 node233

private def node235 : MidTree 4 := .split 0 7 node234 node1

private def node236 : MidTree 4 := .split 3 26 node212 node235

private def node237 : MidTree 4 := .split 0 15 node236 node1

private def node238 : MidTree 4 := .split 3 17 node0 node237

private def node239 : MidTree 4 := .endState node238

private def node240 : MidTree 4 := .split 1 12 node191 node195

private def node241 : MidTree 4 := .split 0 3 node240 node240

private def node242 : MidTree 4 := .split 1 12 node191 node200

private def node243 : MidTree 4 := .split 0 3 node242 node242

private def node244 : MidTree 4 := .split 3 22 node241 node243

private def node245 : MidTree 4 := .split 1 8 node191 node244

private def node246 : MidTree 4 := .split 0 7 node245 node1

private def node247 : MidTree 4 := .split 2 13 node213 node213

private def node248 : MidTree 4 := .split 1 15 node247 node247

private def node249 : MidTree 4 := .split 3 22 node248 node1

private def node250 : MidTree 4 := .endState node249

private def node251 : MidTree 4 := .ask 3 ![node250, .empty, .empty, .empty]

private def node252 : MidTree 4 := .split 1 12 node191 node251

private def node253 : MidTree 4 := .split 0 3 node252 node252

private def node254 : MidTree 4 := .split 1 8 node191 node253

private def node255 : MidTree 4 := .split 0 7 node254 node1

private def node256 : MidTree 4 := .split 3 26 node246 node255

private def node257 : MidTree 4 := .ask 3 ![node193, .empty, .empty, node6]

private def node258 : MidTree 4 := .split 1 16 node256 node257

private def node259 : MidTree 4 := .split 0 15 node258 node1

private def node260 : MidTree 4 := .split 3 17 node0 node259

private def node261 : MidTree 4 := .endState node260

private def node262 : MidTree 4 := .ask 6 ![node38, node239, node261, node6]

private def node263 : MidTree 4 := .endState node262

private def node264 : MidTree 4 := .ask 8 ![node178, node190, node263, node194]

private def node265 : MidTree 4 := .endState node264

private def node266 : MidTree 4 := .ask 9 ![.empty, .empty, node265, .empty]

private def node267 : MidTree 4 := .ask 3 ![node178, .empty, .empty, node6]

private def node268 : MidTree 4 := .ask 3 ![node4, .empty, .empty, .empty]

private def node269 : MidTree 4 := .midState node268

private def node270 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node269]

private def node271 : MidTree 4 := .split 2 20 node267 node270

private def node272 : MidTree 4 := .split 0 7 node271 node1

private def node273 : MidTree 4 := .split 3 19 node0 node272

private def node274 : MidTree 4 := .endState node273

private def node275 : MidTree 4 := .ask 10 ![node193, .empty, .empty, node6]

private def node276 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node277 : MidTree 4 := .endState node276

private def node278 : MidTree 4 := .ask 3 ![node178, .empty, .empty, node277]

private def node279 : MidTree 4 := .split 1 11 node191 node278

private def node280 : MidTree 4 := .split 0 1 node279 node279

private def node281 : MidTree 4 := .split 3 20 node0 node280

private def node282 : MidTree 4 := .split 1 13 node281 node195

private def node283 : MidTree 4 := .split 0 5 node279 node1

private def node284 : MidTree 4 := .split 3 20 node0 node283

private def node285 : MidTree 4 := .split 1 13 node284 node195

private def node286 : MidTree 4 := .split 0 3 node282 node285

private def node287 : MidTree 4 := .split 1 11 node191 node200

private def node288 : MidTree 4 := .split 0 1 node287 node287

private def node289 : MidTree 4 := .split 1 13 node288 node200

private def node290 : MidTree 4 := .split 0 5 node287 node1

private def node291 : MidTree 4 := .split 1 13 node290 node200

private def node292 : MidTree 4 := .split 0 3 node289 node291

private def node293 : MidTree 4 := .split 3 22 node286 node292

private def node294 : MidTree 4 := .split 0 7 node293 node1

private def node295 : MidTree 4 := .split 1 14 node247 node247

private def node296 : MidTree 4 := .split 3 22 node295 node1

private def node297 : MidTree 4 := .endState node296

private def node298 : MidTree 4 := .ask 3 ![node297, .empty, .empty, .empty]

private def node299 : MidTree 4 := .split 1 11 node191 node298

private def node300 : MidTree 4 := .split 0 1 node299 node299

private def node301 : MidTree 4 := .split 1 11 node191 node268

private def node302 : MidTree 4 := .split 0 1 node301 node301

private def node303 : MidTree 4 := .split 3 30 node300 node302

private def node304 : MidTree 4 := .split 1 16 node247 node247

private def node305 : MidTree 4 := .split 3 22 node304 node1

private def node306 : MidTree 4 := .endState node305

private def node307 : MidTree 4 := .ask 3 ![node306, .empty, .empty, .empty]

private def node308 : MidTree 4 := .split 1 13 node303 node307

private def node309 : MidTree 4 := .split 0 5 node299 node1

private def node310 : MidTree 4 := .split 0 5 node301 node1

private def node311 : MidTree 4 := .split 3 30 node309 node310

private def node312 : MidTree 4 := .split 1 13 node311 node307

private def node313 : MidTree 4 := .split 0 3 node308 node312

private def node314 : MidTree 4 := .split 0 7 node313 node1

private def node315 : MidTree 4 := .split 3 26 node294 node314

private def node316 : MidTree 4 := .split 1 9 node275 node315

private def node317 : MidTree 4 := .split 0 15 node316 node1

private def node318 : MidTree 4 := .split 1 17 node317 node257

private def node319 : MidTree 4 := .split 3 17 node0 node318

private def node320 : MidTree 4 := .endState node319

private def node321 : MidTree 4 := .ask 6 ![node38, node239, node320, node6]

private def node322 : MidTree 4 := .endState node321

private def node323 : MidTree 4 := .ask 8 ![node38, node190, node322, node6]

private def node324 : MidTree 4 := .endState node323

private def node325 : MidTree 4 := .ask 9 ![.empty, node274, node324, node6]

private def node326 : MidTree 4 := .endState node325

private def node327 : MidTree 4 := .ask 10 ![.empty, .empty, node326, .empty]

private def node328 : MidTree 4 := .split 1 11 node327 node268

private def node329 : MidTree 4 := .split 0 9 node271 node1

private def node330 : MidTree 4 := .split 3 19 node0 node329

private def node331 : MidTree 4 := .endState node330

private def node332 : MidTree 4 := .split 3 22 node196 node201

private def node333 : MidTree 4 := .split 0 4 node332 node332

private def node334 : MidTree 4 := .split 2 16 node333 node210

private def node335 : MidTree 4 := .split 0 4 node219 node219

private def node336 : MidTree 4 := .split 2 16 node335 node233

private def node337 : MidTree 4 := .split 3 26 node334 node336

private def node338 : MidTree 4 := .split 0 8 node337 node1

private def node339 : MidTree 4 := .split 0 16 node338 node1

private def node340 : MidTree 4 := .split 3 17 node0 node339

private def node341 : MidTree 4 := .endState node340

private def node342 : MidTree 4 := .split 3 20 node0 node279

private def node343 : MidTree 4 := .split 0 2 node342 node342

private def node344 : MidTree 4 := .split 1 13 node343 node195

private def node345 : MidTree 4 := .split 0 2 node287 node287

private def node346 : MidTree 4 := .split 1 13 node345 node200

private def node347 : MidTree 4 := .split 3 22 node344 node346

private def node348 : MidTree 4 := .split 0 6 node279 node1

private def node349 : MidTree 4 := .split 3 20 node0 node348

private def node350 : MidTree 4 := .split 1 13 node349 node195

private def node351 : MidTree 4 := .split 0 6 node287 node1

private def node352 : MidTree 4 := .split 1 13 node351 node200

private def node353 : MidTree 4 := .split 3 22 node350 node352

private def node354 : MidTree 4 := .split 0 4 node347 node353

private def node355 : MidTree 4 := .split 0 2 node299 node299

private def node356 : MidTree 4 := .split 0 2 node301 node301

private def node357 : MidTree 4 := .split 3 30 node355 node356

private def node358 : MidTree 4 := .split 1 13 node357 node307

private def node359 : MidTree 4 := .split 0 6 node299 node1

private def node360 : MidTree 4 := .split 0 6 node301 node1

private def node361 : MidTree 4 := .split 3 30 node359 node360

private def node362 : MidTree 4 := .split 1 13 node361 node307

private def node363 : MidTree 4 := .split 0 4 node358 node362

private def node364 : MidTree 4 := .split 3 26 node354 node363

private def node365 : MidTree 4 := .split 1 9 node191 node364

private def node366 : MidTree 4 := .split 0 8 node365 node1

private def node367 : MidTree 4 := .split 1 17 node366 node257

private def node368 : MidTree 4 := .split 0 16 node367 node1

private def node369 : MidTree 4 := .split 3 17 node0 node368

private def node370 : MidTree 4 := .endState node369

private def node371 : MidTree 4 := .ask 6 ![node38, node341, node370, node6]

private def node372 : MidTree 4 := .endState node371

private def node373 : MidTree 4 := .ask 8 ![node38, node190, node372, node6]

private def node374 : MidTree 4 := .endState node373

private def node375 : MidTree 4 := .ask 9 ![node178, node331, node374, node6]

private def node376 : MidTree 4 := .endState node375

private def node377 : MidTree 4 := .ask 10 ![.empty, .empty, node376, .empty]

private def node378 : MidTree 4 := .split 1 11 node377 node268

private def node379 : MidTree 4 := .split 0 2 node328 node378

private def node380 : MidTree 4 := .split 2 25 node379 node379

private def node381 : MidTree 4 := .split 1 13 node380 node268

private def node382 : MidTree 4 := .split 0 6 node378 node1

private def node383 : MidTree 4 := .split 2 25 node382 node382

private def node384 : MidTree 4 := .split 1 13 node383 node268

private def node385 : MidTree 4 := .split 0 4 node381 node384

private def node386 : MidTree 4 := .split 1 11 node131 node268

private def node387 : MidTree 4 := .split 2 31 node386 node386

private def node388 : MidTree 4 := .split 0 2 node387 node387

private def node389 : MidTree 4 := .split 1 13 node388 node268

private def node390 : MidTree 4 := .split 0 6 node386 node1

private def node391 : MidTree 4 := .split 2 31 node390 node390

private def node392 : MidTree 4 := .split 1 13 node391 node268

private def node393 : MidTree 4 := .split 0 4 node389 node392

private def node394 : MidTree 4 := .split 2 28 node385 node393

private def node395 : MidTree 4 := .split 1 9 node266 node394

private def node396 : MidTree 4 := .split 0 8 node395 node1

private def node397 : MidTree 4 := .split 1 17 node396 node268

private def node398 : MidTree 4 := .split 0 16 node397 node1

private def node399 : MidTree 4 := .endState node398

private def node400 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node399]

private def node401 : MidTree 4 := .endState node400

private def node402 : MidTree 4 := .ask 14 ![node176, .empty, node401, .empty]

private def node403 : MidTree 4 := .endState node402

private def node404 : MidTree 4 := .ask 3 ![node168, .empty, node172, node403]

private def node405 : MidTree 4 := .endState node404

private def node406 : MidTree 4 := .ask 3 ![node38, .empty, .empty, node6]

private def node407 : MidTree 4 := .endState node406

private def node408 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, .empty]

private def node409 : MidTree 4 := .split 1 22 node7 node408

private def node410 : MidTree 4 := .split 0 3 node409 node409

private def node411 : MidTree 4 := .split 1 24 node410 node408

private def node412 : MidTree 4 := .split 2 30 node411 node411

private def node413 : MidTree 4 := .split 1 22 node7 node161

private def node414 : MidTree 4 := .split 0 9 node413 node413

private def node415 : MidTree 4 := .split 1 22 node7 node8

private def node416 : MidTree 4 := .split 1 22 node15 node8

private def node417 : MidTree 4 := .split 3 4 node415 node416

private def node418 : MidTree 4 := .split 1 26 node417 node8

private def node419 : MidTree 4 := .split 2 26 node0 node418

private def node420 : MidTree 4 := .split 1 22 node22 node8

private def node421 : MidTree 4 := .split 3 13 node420 node1

private def node422 : MidTree 4 := .split 1 26 node421 node8

private def node423 : MidTree 4 := .split 2 26 node0 node422

private def node424 : MidTree 4 := .split 3 8 node419 node423

private def node425 : MidTree 4 := .split 1 18 node5 node424

private def node426 : MidTree 4 := .split 2 18 node0 node425

private def node427 : MidTree 4 := .split 3 17 node426 node1

private def node428 : MidTree 4 := .endState node427

private def node429 : MidTree 4 := .split 2 18 node0 node80

private def node430 : MidTree 4 := .split 3 17 node429 node1

private def node431 : MidTree 4 := .endState node430

private def node432 : MidTree 4 := .ask 11 ![node428, node431, node38, node4]

private def node433 : MidTree 4 := .endState node432

private def node434 : MidTree 4 := .ask 9 ![node433, node107, node21, node4]

private def node435 : MidTree 4 := .endState node434

private def node436 : MidTree 4 := .ask 8 ![node435, .empty, .empty, .empty]

private def node437 : MidTree 4 := .split 1 24 node414 node436

private def node438 : MidTree 4 := .split 2 24 node32 node155

private def node439 : MidTree 4 := .split 3 14 node438 node1

private def node440 : MidTree 4 := .endState node439

private def node441 : MidTree 4 := .ask 8 ![node109, node440, node21, node4]

private def node442 : MidTree 4 := .endState node441

private def node443 : MidTree 4 := .ask 7 ![node442, .empty, .empty, .empty]

private def node444 : MidTree 4 := .split 1 22 node7 node443

private def node445 : MidTree 4 := .split 0 9 node444 node444

private def node446 : MidTree 4 := .split 2 27 node0 node417

private def node447 : MidTree 4 := .split 1 26 node11 node11

private def node448 : MidTree 4 := .split 3 11 node0 node447

private def node449 : MidTree 4 := .endState node448

private def node450 : MidTree 4 := .ask 7 ![.empty, .empty, node449, node4]

private def node451 : MidTree 4 := .split 1 26 node446 node450

private def node452 : MidTree 4 := .split 2 27 node0 node421

private def node453 : MidTree 4 := .ask 7 ![.empty, .empty, node3, node4]

private def node454 : MidTree 4 := .split 1 26 node452 node453

private def node455 : MidTree 4 := .split 3 8 node451 node454

private def node456 : MidTree 4 := .split 2 20 node0 node455

private def node457 : MidTree 4 := .split 1 18 node5 node456

private def node458 : MidTree 4 := .split 3 17 node457 node1

private def node459 : MidTree 4 := .endState node458

private def node460 : MidTree 4 := .split 3 4 node50 node56

private def node461 : MidTree 4 := .split 2 27 node0 node460

private def node462 : MidTree 4 := .split 0 18 node49 node461

private def node463 : MidTree 4 := .split 3 13 node75 node1

private def node464 : MidTree 4 := .split 2 27 node0 node463

private def node465 : MidTree 4 := .split 0 18 node74 node464

private def node466 : MidTree 4 := .split 3 8 node462 node465

private def node467 : MidTree 4 := .split 2 20 node0 node466

private def node468 : MidTree 4 := .split 3 17 node467 node1

private def node469 : MidTree 4 := .endState node468

private def node470 : MidTree 4 := .ask 11 ![node459, node469, node38, node4]

private def node471 : MidTree 4 := .endState node470

private def node472 : MidTree 4 := .ask 9 ![node471, node107, node21, node4]

private def node473 : MidTree 4 := .endState node472

private def node474 : MidTree 4 := .ask 8 ![node473, .empty, .empty, .empty]

private def node475 : MidTree 4 := .split 1 24 node445 node474

private def node476 : MidTree 4 := .split 2 30 node437 node475

private def node477 : MidTree 4 := .split 0 6 node412 node476

private def node478 : MidTree 4 := .split 1 30 node135 node135

private def node479 : MidTree 4 := .split 2 30 node478 node131

private def node480 : MidTree 4 := .split 0 6 node408 node479

private def node481 : MidTree 4 := .split 1 27 node477 node480

private def node482 : MidTree 4 := .split 2 26 node0 node481

private def node483 : MidTree 4 := .split 1 20 node7 node482

private def node484 : MidTree 4 := .split 2 17 node0 node483

private def node485 : MidTree 4 := .endState node484

private def node486 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node485]

private def node487 : MidTree 4 := .endState node486

private def node488 : MidTree 4 := .ask 3 ![node487, .empty, node172, .empty]

private def node489 : MidTree 4 := .endState node488

private def node490 : MidTree 4 := .ask 11 ![node174, .empty, node407, node489]

private def node491 : MidTree 4 := .endState node490

private def node492 : MidTree 4 := .ask 14 ![node176, node491, node401, .empty]

private def node493 : MidTree 4 := .endState node492

private def node494 : MidTree 4 := .ask 6 ![node128, node405, node370, node493]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (equalGuardCells 17)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node494.checkMoves 17 (expand 0 0) (fun n => expand n 1)
    (fun n => expand n 2) 11 none (equalGuardCells 17) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (low : 13*b ≤ 6*d) (high : 4*d ≤ 9*b)
    (vs : S.v = ![b,b,b,d]) (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) : 2*S.L ≤ 3*b+d := by
  let α (r : Fin 2) : ℝ := (![(9*b-4*d)/4,d-(13/6)*b] : Fin 2 → ℝ) r / (3/1)
  have nn (r) : 0≤α r := by fin_cases r <;> norm_num [α] <;> linarith
  have posV (i) : 0<S.v i := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := anchored_metric_bound (by decide : 0<17) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) node494 11 dead S h α nn posV ?_ left right
  · simp only [Fin.sum_univ_two] at bound; norm_num [pos,α] at bound; linarith
  · intro g j i; rw [vs,Fin.sum_univ_two]; fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,α,cost,cost0,cost1,cost2] <;> linarith

end AnchoredThirteen

end Patrolling
