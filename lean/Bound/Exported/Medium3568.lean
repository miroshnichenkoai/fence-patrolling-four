import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace Medium3568

private def cap : CenteredBox 4 := ![(1,43),(0,43),(1,44),(0,44)]

def pos (i : Fin 1) (j : Fin 23) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6,10,12,16]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 45) : ℕ :=
  (#[#[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 45) : ℕ :=
  (#[#[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44,44,44,44,44],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44,44,44,44,44,44,44],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[3,5,6,8]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 45) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 45) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,44,44,44,44,44,44,44,44]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 22 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 22 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 22 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 8 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, .empty]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .midState node0

private def node10 : MidTree 4 := .endState node0

private def node11 : MidTree 4 := .split 3 17 node9 node4

private def node12 : MidTree 4 := .split 2 32 node10 node11

private def node13 : MidTree 4 := .split 0 26 node12 node12

private def node14 : MidTree 4 := .split 3 11 node9 node13

private def node15 : MidTree 4 := .split 2 26 node8 node14

private def node16 : MidTree 4 := .split 0 38 node12 node12

private def node17 : MidTree 4 := .split 3 11 node9 node16

private def node18 : MidTree 4 := .split 2 26 node10 node17

private def node19 : MidTree 4 := .split 0 32 node15 node18

private def node20 : MidTree 4 := .split 3 22 node19 node4

private def node21 : MidTree 4 := .ask 5 ![.empty, node20, .empty, node9]

private def node22 : MidTree 4 := .endState node21

private def node23 : MidTree 4 := .split 3 19 node0 node1

private def node24 : MidTree 4 := .endState node23

private def node25 : MidTree 4 := .ask 8 ![.empty, .empty, node24, node4]

private def node26 : MidTree 4 := .midState node25

private def node27 : MidTree 4 := .ask 5 ![.empty, node4, .empty, .empty]

private def node28 : MidTree 4 := .midState node27

private def node29 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node28]

private def node30 : MidTree 4 := .endState node29

private def node31 : MidTree 4 := .ask 16 ![.empty, node26, node30, .empty]

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .split 3 15 node0 node1

private def node34 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, .empty]

private def node35 : MidTree 4 := .ask 16 ![.empty, .empty, node10, .empty]

private def node36 : MidTree 4 := .ask 16 ![.empty, .empty, node24, node4]

private def node37 : MidTree 4 := .endState node36

private def node38 : MidTree 4 := .ask 11 ![.empty, node37, node10, node4]

private def node39 : MidTree 4 := .split 1 21 node35 node38

private def node40 : MidTree 4 := .split 2 28 node34 node39

private def node41 : MidTree 4 := .midState node1

private def node42 : MidTree 4 := .split 3 23 node10 node41

private def node43 : MidTree 4 := .split 1 19 node42 node4

private def node44 : MidTree 4 := .split 3 15 node10 node43

private def node45 : MidTree 4 := .ask 16 ![.empty, .empty, node44, .empty]

private def node46 : MidTree 4 := .ask 16 ![.empty, .empty, node3, node4]

private def node47 : MidTree 4 := .endState node46

private def node48 : MidTree 4 := .endState node33

private def node49 : MidTree 4 := .ask 11 ![.empty, node47, node48, node4]

private def node50 : MidTree 4 := .split 1 21 node45 node49

private def node51 : MidTree 4 := .split 2 28 node34 node50

private def node52 : MidTree 4 := .split 3 7 node40 node51

private def node53 : MidTree 4 := .split 1 26 node52 node49

private def node54 : MidTree 4 := .ask 11 ![.empty, node37, .empty, node4]

private def node55 : MidTree 4 := .split 1 21 node35 node54

private def node56 : MidTree 4 := .split 2 39 node55 node55

private def node57 : MidTree 4 := .ask 11 ![.empty, node47, .empty, node4]

private def node58 : MidTree 4 := .split 1 21 node45 node57

private def node59 : MidTree 4 := .split 2 39 node58 node58

private def node60 : MidTree 4 := .split 3 7 node56 node59

private def node61 : MidTree 4 := .split 1 26 node60 node57

private def node62 : MidTree 4 := .split 2 33 node53 node61

private def node63 : MidTree 4 := .split 3 15 node62 node1

private def node64 : MidTree 4 := .split 2 22 node33 node63

private def node65 : MidTree 4 := .endState node64

private def node66 : MidTree 4 := .split 0 23 node33 node33

private def node67 : MidTree 4 := .endState node66

private def node68 : MidTree 4 := .ask 8 ![node65, .empty, node67, node4]

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .ask 13 ![node32, node69, node10, .empty]

private def node71 : MidTree 4 := .endState node70

private def node72 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node71]

private def node73 : MidTree 4 := .endState node72

private def node74 : MidTree 4 := .ask 5 ![.empty, node73, .empty, .empty]

private def node75 : MidTree 4 := .split 2 32 node0 node74

private def node76 : MidTree 4 := .split 1 21 node75 node1

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .ask 13 ![.empty, node6, node22, node77]

private def node79 : MidTree 4 := .endState node78

private def node80 : MidTree 4 := .ask 11 ![.empty, node47, node3, node4]

private def node81 : MidTree 4 := .endState node80

private def node82 : MidTree 4 := .ask 8 ![node81, .empty, .empty, node4]

private def node83 : MidTree 4 := .endState node82

private def node84 : MidTree 4 := .midState node35

private def node85 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node84]

private def node86 : MidTree 4 := .endState node85

private def node87 : MidTree 4 := .split 3 22 node7 node1

private def node88 : MidTree 4 := .endState node87

private def node89 : MidTree 4 := .ask 14 ![.empty, node88, .empty, node10]

private def node90 : MidTree 4 := .endState node89

private def node91 : MidTree 4 := .split 3 20 node0 node1

private def node92 : MidTree 4 := .split 3 18 node0 node1

private def node93 : MidTree 4 := .endState node92

private def node94 : MidTree 4 := .ask 16 ![.empty, .empty, node93, node4]

private def node95 : MidTree 4 := .endState node94

private def node96 : MidTree 4 := .ask 11 ![.empty, node95, node10, .empty]

private def node97 : MidTree 4 := .endState node91

private def node98 : MidTree 4 := .ask 16 ![.empty, .empty, node97, node4]

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .ask 11 ![.empty, node99, node10, node4]

private def node101 : MidTree 4 := .split 1 21 node35 node100

private def node102 : MidTree 4 := .split 1 23 node101 node100

private def node103 : MidTree 4 := .split 3 5 node96 node102

private def node104 : MidTree 4 := .split 2 28 node34 node103

private def node105 : MidTree 4 := .split 1 28 node104 node100

private def node106 : MidTree 4 := .split 1 20 node42 node4

private def node107 : MidTree 4 := .split 3 15 node10 node106

private def node108 : MidTree 4 := .ask 16 ![.empty, .empty, node107, .empty]

private def node109 : MidTree 4 := .split 1 21 node108 node49

private def node110 : MidTree 4 := .split 3 15 node109 node1

private def node111 : MidTree 4 := .split 3 17 node0 node1

private def node112 : MidTree 4 := .endState node111

private def node113 : MidTree 4 := .ask 11 ![.empty, node47, node112, node4]

private def node114 : MidTree 4 := .split 1 23 node110 node113

private def node115 : MidTree 4 := .split 2 28 node34 node114

private def node116 : MidTree 4 := .split 1 28 node115 node113

private def node117 : MidTree 4 := .split 3 10 node105 node116

private def node118 : MidTree 4 := .ask 11 ![.empty, node95, .empty, .empty]

private def node119 : MidTree 4 := .ask 11 ![.empty, node99, .empty, node4]

private def node120 : MidTree 4 := .split 1 21 node35 node119

private def node121 : MidTree 4 := .split 2 36 node120 node120

private def node122 : MidTree 4 := .split 1 23 node121 node119

private def node123 : MidTree 4 := .split 3 5 node118 node122

private def node124 : MidTree 4 := .split 1 23 node120 node119

private def node125 : MidTree 4 := .split 3 5 node118 node124

private def node126 : MidTree 4 := .split 2 39 node123 node125

private def node127 : MidTree 4 := .split 1 28 node126 node119

private def node128 : MidTree 4 := .split 1 21 node108 node57

private def node129 : MidTree 4 := .split 2 36 node128 node128

private def node130 : MidTree 4 := .split 3 15 node129 node1

private def node131 : MidTree 4 := .split 1 23 node130 node57

private def node132 : MidTree 4 := .split 3 15 node128 node1

private def node133 : MidTree 4 := .split 1 23 node132 node57

private def node134 : MidTree 4 := .split 2 39 node131 node133

private def node135 : MidTree 4 := .split 1 28 node134 node57

private def node136 : MidTree 4 := .split 3 10 node127 node135

private def node137 : MidTree 4 := .split 2 33 node117 node136

private def node138 : MidTree 4 := .split 3 20 node137 node1

private def node139 : MidTree 4 := .split 2 22 node91 node138

private def node140 : MidTree 4 := .endState node139

private def node141 : MidTree 4 := .ask 8 ![node140, .empty, node97, node4]

private def node142 : MidTree 4 := .endState node141

private def node143 : MidTree 4 := .ask 14 ![.empty, node142, node10, .empty]

private def node144 : MidTree 4 := .endState node143

private def node145 : MidTree 4 := .ask 5 ![.empty, node86, node90, node144]

private def node146 : MidTree 4 := .endState node145

private def node147 : MidTree 4 := .ask 8 ![node146, node4, .empty, .empty]

private def node148 : MidTree 4 := .endState node147

private def node149 : MidTree 4 := .ask 16 ![node79, node83, .empty, node148]

private def node150 : MidTree 4 := .endState node149

private def node151 : MidTree 4 := .ask 5 ![.empty, node86, node90, .empty]

private def node152 : MidTree 4 := .endState node151

private def node153 : MidTree 4 := .split 3 28 node0 node1

private def node154 : MidTree 4 := .endState node153

private def node155 : MidTree 4 := .ask 14 ![.empty, node154, .empty, node10]

private def node156 : MidTree 4 := .split 3 21 node0 node1

private def node157 : MidTree 4 := .endState node156

private def node158 : MidTree 4 := .ask 16 ![.empty, .empty, node157, node4]

private def node159 : MidTree 4 := .endState node158

private def node160 : MidTree 4 := .ask 11 ![.empty, node159, node10, node4]

private def node161 : MidTree 4 := .split 1 21 node35 node160

private def node162 : MidTree 4 := .split 3 8 node39 node161

private def node163 : MidTree 4 := .split 1 23 node162 node160

private def node164 : MidTree 4 := .split 2 28 node34 node163

private def node165 : MidTree 4 := .split 3 5 node96 node164

private def node166 : MidTree 4 := .split 1 28 node165 node160

private def node167 : MidTree 4 := .ask 11 ![.empty, node159, .empty, node4]

private def node168 : MidTree 4 := .split 1 21 node35 node167

private def node169 : MidTree 4 := .split 3 8 node55 node168

private def node170 : MidTree 4 := .split 2 36 node169 node169

private def node171 : MidTree 4 := .split 1 23 node170 node167

private def node172 : MidTree 4 := .split 1 23 node169 node167

private def node173 : MidTree 4 := .split 2 39 node171 node172

private def node174 : MidTree 4 := .split 3 5 node118 node173

private def node175 : MidTree 4 := .split 1 28 node174 node167

private def node176 : MidTree 4 := .split 2 33 node166 node175

private def node177 : MidTree 4 := .split 3 26 node10 node41

private def node178 : MidTree 4 := .split 0 16 node177 node177

private def node179 : MidTree 4 := .split 1 14 node178 node4

private def node180 : MidTree 4 := .split 3 22 node10 node179

private def node181 : MidTree 4 := .split 1 20 node180 node3

private def node182 : MidTree 4 := .split 3 14 node10 node181

private def node183 : MidTree 4 := .ask 16 ![.empty, .empty, node182, .empty]

private def node184 : MidTree 4 := .split 1 23 node87 node2

private def node185 : MidTree 4 := .split 3 14 node0 node184

private def node186 : MidTree 4 := .endState node185

private def node187 : MidTree 4 := .ask 11 ![.empty, node47, node186, node4]

private def node188 : MidTree 4 := .split 1 21 node183 node187

private def node189 : MidTree 4 := .split 3 25 node10 node41

private def node190 : MidTree 4 := .split 1 20 node189 node4

private def node191 : MidTree 4 := .split 3 16 node10 node190

private def node192 : MidTree 4 := .ask 16 ![.empty, .empty, node191, node41]

private def node193 : MidTree 4 := .split 3 16 node0 node1

private def node194 : MidTree 4 := .endState node193

private def node195 : MidTree 4 := .ask 11 ![.empty, node47, node194, node4]

private def node196 : MidTree 4 := .split 1 21 node192 node195

private def node197 : MidTree 4 := .split 3 14 node188 node196

private def node198 : MidTree 4 := .split 1 23 node197 node195

private def node199 : MidTree 4 := .split 3 17 node198 node1

private def node200 : MidTree 4 := .split 2 28 node34 node199

private def node201 : MidTree 4 := .ask 11 ![.empty, node47, node93, node4]

private def node202 : MidTree 4 := .split 1 28 node200 node201

private def node203 : MidTree 4 := .split 1 21 node183 node57

private def node204 : MidTree 4 := .split 1 21 node192 node57

private def node205 : MidTree 4 := .split 3 14 node203 node204

private def node206 : MidTree 4 := .split 2 36 node205 node205

private def node207 : MidTree 4 := .split 1 23 node206 node57

private def node208 : MidTree 4 := .split 3 17 node207 node1

private def node209 : MidTree 4 := .split 1 23 node205 node57

private def node210 : MidTree 4 := .split 3 17 node209 node1

private def node211 : MidTree 4 := .split 2 39 node208 node210

private def node212 : MidTree 4 := .split 1 28 node211 node57

private def node213 : MidTree 4 := .split 2 33 node202 node212

private def node214 : MidTree 4 := .split 3 11 node176 node213

private def node215 : MidTree 4 := .split 2 22 node0 node214

private def node216 : MidTree 4 := .split 3 22 node215 node1

private def node217 : MidTree 4 := .endState node216

private def node218 : MidTree 4 := .ask 8 ![node217, .empty, node3, node4]

private def node219 : MidTree 4 := .endState node218

private def node220 : MidTree 4 := .split 0 22 node33 node33

private def node221 : MidTree 4 := .endState node220

private def node222 : MidTree 4 := .ask 8 ![node65, .empty, node221, node4]

private def node223 : MidTree 4 := .endState node222

private def node224 : MidTree 4 := .ask 13 ![node32, node223, node10, .empty]

private def node225 : MidTree 4 := .endState node224

private def node226 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node225]

private def node227 : MidTree 4 := .endState node226

private def node228 : MidTree 4 := .ask 5 ![.empty, node227, .empty, .empty]

private def node229 : MidTree 4 := .split 3 28 node0 node228

private def node230 : MidTree 4 := .split 1 5 node229 node229

private def node231 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, node28]

private def node232 : MidTree 4 := .split 0 22 node230 node231

private def node233 : MidTree 4 := .split 1 10 node232 node1

private def node234 : MidTree 4 := .split 3 33 node233 node27

private def node235 : MidTree 4 := .split 1 20 node234 node1

private def node236 : MidTree 4 := .split 3 22 node0 node235

private def node237 : MidTree 4 := .endState node236

private def node238 : MidTree 4 := .split 2 30 node0 node228

private def node239 : MidTree 4 := .split 1 10 node238 node1

private def node240 : MidTree 4 := .split 2 20 node0 node239

private def node241 : MidTree 4 := .split 1 20 node240 node1

private def node242 : MidTree 4 := .endState node241

private def node243 : MidTree 4 := .ask 14 ![.empty, node219, node237, node242]

private def node244 : MidTree 4 := .endState node243

private def node245 : MidTree 4 := .ask 5 ![.empty, node227, .empty, node9]

private def node246 : MidTree 4 := .endState node245

private def node247 : MidTree 4 := .ask 11 ![node244, node154, node246, node10]

private def node248 : MidTree 4 := .split 0 22 node155 node247

private def node249 : MidTree 4 := .split 1 21 node248 node1

private def node250 : MidTree 4 := .endState node249

private def node251 : MidTree 4 := .ask 8 ![node152, node4, node250, .empty]

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .ask 22 ![.empty, .empty, node150, node252]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 22 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 22)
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
private theorem piece0 : checked node6 8 (some (0,![(29,35),(0,43),(27,44),(0,44)])) ![(27,37),(26,26),(21,44),(0,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node22 8 (some (0,![(29,35),(0,43),(27,44),(0,44)])) ![(27,37),(0,43),(26,26),(0,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node0 8 none ![(27,37),(0,21),(21,32),(26,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node32 5 (some (0,![(11,43),(0,25),(3,44),(0,7)])) ![(26,26),(0,29),(1,44),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node33 4 none ![(16,16),(17,35),(1,22),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node53 4 none ![(16,16),(17,35),(23,33),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node61 4 none ![(16,16),(17,35),(34,44),(0,15)] := by decide

private theorem piece7 : checked node62 4 none ![(16,16),(17,35),(23,44),(0,15)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece8 : checked node1 4 none ![(16,16),(17,35),(23,44),(16,31)] := by decide

private theorem piece9 : checked node63 4 none ![(16,16),(17,35),(23,44),(0,31)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

private theorem piece10 : checked node64 4 none ![(16,16),(17,35),(1,44),(0,31)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

private theorem piece11 : checked node65 4 (some (0,![(5,43),(21,31),(1,44),(0,23)])) ![(16,16),(17,35),(1,44),(0,31)] := endPiece (transfer piece10 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece12 : checked node67 4 (some (0,![(5,43),(21,31),(1,44),(0,23)])) ![(3,43),(17,35),(16,16),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece13 : checked node4 4 (some (0,![(5,43),(21,31),(1,44),(0,23)])) ![(3,43),(17,35),(1,44),(16,16)] := by decide

private theorem piece14 : checked node68 5 none ![(9,43),(26,26),(1,44),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece11 (by decide) (by decide)
  · trivial
  · exact transfer piece12 (by decide) (by decide)
  · exact transfer piece13 (by decide) (by decide)

private theorem piece15 : checked node69 5 (some (0,![(11,43),(0,25),(3,44),(0,7)])) ![(9,43),(26,26),(1,44),(0,15)] := endPiece (transfer piece14 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece16 : checked node10 5 (some (0,![(11,43),(0,25),(3,44),(0,7)])) ![(9,43),(0,29),(26,26),(0,15)] := by decide

private theorem piece17 : checked node70 6 none ![(15,43),(1,19),(9,44),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece15 (by decide) (by decide)
  · exact transfer piece16 (by decide) (by decide)
  · trivial

private theorem piece18 : checked node71 6 (some (0,![(17,43),(5,15),(15,44),(3,44)])) ![(15,43),(1,19),(9,44),(0,0)] := endPiece (transfer piece17 (by decide) (by decide))

private theorem piece19 : checked node72 7 none ![(21,43),(10,10),(21,44),(11,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece18 (by decide) (by decide)

private theorem piece20 : checked node73 7 (some (0,![(23,41),(0,27),(27,44),(19,33)])) ![(21,43),(10,10),(21,44),(11,41)] := endPiece (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node74 8 none ![(27,37),(0,21),(33,44),(26,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece20 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece22 : checked node75 8 none ![(27,37),(0,21),(21,44),(26,26)] := splitPiece (transfer piece2 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node1 8 none ![(27,37),(22,43),(21,44),(26,26)] := by decide

private theorem piece24 : checked node76 8 none ![(27,37),(0,43),(21,44),(26,26)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece23 (by decide) (by decide))

private theorem piece25 : checked node77 8 (some (0,![(29,35),(0,43),(27,44),(0,44)])) ![(27,37),(0,43),(21,44),(26,26)] := endPiece (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node78 9 none ![(32,32),(0,43),(33,44),(0,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece25 (by decide) (by decide)

private theorem piece27 : checked node79 9 (some (0,![(1,43),(0,43),(39,44),(0,44)])) ![(32,32),(0,43),(33,44),(0,44)] := endPiece (transfer piece26 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece28 : checked node83 9 (some (0,![(1,43),(0,43),(39,44),(0,44)])) ![(1,43),(32,32),(33,44),(0,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node86 7 (some (0,![(13,19),(0,43),(15,44),(9,44)])) ![(11,21),(10,10),(9,44),(1,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece30 : checked node90 7 (some (0,![(13,19),(0,43),(15,44),(9,44)])) ![(11,21),(0,43),(10,10),(1,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece31 : checked node91 5 none ![(16,16),(19,37),(1,22),(0,41)] := by decide

set_option maxHeartbeats 0 in
private theorem piece32 : checked node105 5 none ![(16,16),(19,37),(23,33),(0,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece33 : checked node116 5 none ![(16,16),(19,37),(23,33),(11,20)] := by decide

private theorem piece34 : checked node117 5 none ![(16,16),(19,37),(23,33),(0,20)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece35 : checked node126 5 none ![(16,16),(19,28),(34,44),(0,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node119 5 none ![(16,16),(29,37),(34,44),(0,10)] := by decide

private theorem piece37 : checked node127 5 none ![(16,16),(19,37),(34,44),(0,10)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece36 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece38 : checked node131 5 none ![(16,16),(19,28),(34,39),(11,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece39 : checked node133 5 none ![(16,16),(19,28),(40,44),(11,20)] := by decide

private theorem piece40 : checked node134 5 none ![(16,16),(19,28),(34,44),(11,20)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece41 : checked node57 5 none ![(16,16),(29,37),(34,44),(11,20)] := by decide

private theorem piece42 : checked node135 5 none ![(16,16),(19,37),(34,44),(11,20)] := splitPiece (transfer piece40 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

private theorem piece43 : checked node136 5 none ![(16,16),(19,37),(34,44),(0,20)] := splitPiece (transfer piece37 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node137 5 none ![(16,16),(19,37),(23,44),(0,20)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece45 : checked node1 5 none ![(16,16),(19,37),(23,44),(21,41)] := by decide

private theorem piece46 : checked node138 5 none ![(16,16),(19,37),(23,44),(0,41)] := splitPiece (transfer piece44 (by decide) (by decide)) (transfer piece45 (by decide) (by decide))

private theorem piece47 : checked node139 5 none ![(16,16),(19,37),(1,44),(0,41)] := splitPiece (transfer piece31 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

private theorem piece48 : checked node140 5 (some (0,![(1,31),(23,33),(1,44),(0,33)])) ![(16,16),(19,37),(1,44),(0,41)] := endPiece (transfer piece47 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece49 : checked node97 5 (some (0,![(1,31),(23,33),(1,44),(0,33)])) ![(1,33),(19,37),(16,16),(0,41)] := by decide

set_option maxHeartbeats 0 in
private theorem piece50 : checked node4 5 (some (0,![(1,31),(23,33),(1,44),(0,33)])) ![(1,33),(19,37),(1,44),(16,16)] := by decide

private theorem piece51 : checked node141 6 none ![(5,27),(28,28),(1,44),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece48 (by decide) (by decide)
  · trivial
  · exact transfer piece49 (by decide) (by decide)
  · exact transfer piece50 (by decide) (by decide)

private theorem piece52 : checked node142 6 (some (0,![(7,25),(0,43),(3,44),(3,17)])) ![(5,27),(28,28),(1,44),(0,25)] := endPiece (transfer piece51 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece53 : checked node10 6 (some (0,![(7,25),(0,43),(3,44),(3,17)])) ![(5,27),(0,43),(28,28),(0,25)] := by decide

private theorem piece54 : checked node143 7 none ![(11,21),(0,43),(9,44),(10,10)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece52 (by decide) (by decide)
  · exact transfer piece53 (by decide) (by decide)
  · trivial

private theorem piece55 : checked node144 7 (some (0,![(13,19),(0,43),(15,44),(9,44)])) ![(11,21),(0,43),(9,44),(10,10)] := endPiece (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node145 8 none ![(16,16),(0,43),(21,44),(17,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece29 (by decide) (by decide)
  · exact transfer piece30 (by decide) (by decide)
  · exact transfer piece55 (by decide) (by decide)

private theorem piece57 : checked node146 8 (some (0,![(1,43),(0,43),(27,44),(25,39)])) ![(16,16),(0,43),(21,44),(17,44)] := endPiece (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node4 8 (some (0,![(1,43),(0,43),(27,44),(25,39)])) ![(1,43),(16,16),(21,44),(17,44)] := by decide

private theorem piece59 : checked node147 9 none ![(1,43),(0,43),(33,44),(32,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece57 (by decide) (by decide)
  · exact transfer piece58 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece60 : checked node148 9 (some (0,![(1,43),(0,43),(39,44),(0,44)])) ![(1,43),(0,43),(33,44),(32,32)] := endPiece (transfer piece59 (by decide) (by decide))

private theorem piece61 : checked node149 10 none ![(1,43),(0,43),(44,44),(0,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece27 (by decide) (by decide)
  · exact transfer piece28 (by decide) (by decide)
  · trivial
  · exact transfer piece60 (by decide) (by decide)

private theorem piece62 : checked node150 10 (some (0,![(1,43),(0,43),(1,44),(0,44)])) ![(1,43),(0,43),(44,44),(0,44)] := endPiece (transfer piece61 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece63 : checked node152 9 (some (0,![(1,43),(0,43),(1,44),(37,44)])) ![(16,16),(0,43),(1,44),(29,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece64 : checked node4 9 (some (0,![(1,43),(0,43),(1,44),(37,44)])) ![(1,43),(16,16),(1,44),(29,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece65 : checked node155 9 none ![(1,22),(0,21),(16,16),(29,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece66 : checked node0 6 none ![(16,16),(19,37),(1,22),(0,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece67 : checked node166 6 none ![(16,16),(19,37),(23,33),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece68 : checked node118 6 none ![(16,16),(19,28),(34,44),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece69 : checked node171 6 none ![(16,16),(19,28),(34,39),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece70 : checked node172 6 none ![(16,16),(19,28),(40,44),(6,11)] := by decide

private theorem piece71 : checked node173 6 none ![(16,16),(19,28),(34,44),(6,11)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece70 (by decide) (by decide))

private theorem piece72 : checked node174 6 none ![(16,16),(19,28),(34,44),(0,11)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece73 : checked node167 6 none ![(16,16),(29,37),(34,44),(0,11)] := by decide

private theorem piece74 : checked node175 6 none ![(16,16),(19,37),(34,44),(0,11)] := splitPiece (transfer piece72 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

private theorem piece75 : checked node176 6 none ![(16,16),(19,37),(23,44),(0,11)] := splitPiece (transfer piece67 (by decide) (by decide)) (transfer piece74 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece76 : checked node200 6 none ![(16,16),(19,28),(23,33),(12,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece77 : checked node201 6 none ![(16,16),(29,37),(23,33),(12,22)] := by decide

private theorem piece78 : checked node202 6 none ![(16,16),(19,37),(23,33),(12,22)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece79 : checked node205 6 none ![(16,16),(19,23),(34,36),(12,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece80 : checked node205 6 none ![(16,16),(19,23),(37,39),(12,17)] := by decide

private theorem piece81 : checked node206 6 none ![(16,16),(19,23),(34,39),(12,17)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece82 : checked node57 6 none ![(16,16),(24,28),(34,39),(12,17)] := by decide

private theorem piece83 : checked node207 6 none ![(16,16),(19,28),(34,39),(12,17)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece84 : checked node1 6 none ![(16,16),(19,28),(34,39),(18,22)] := by decide

private theorem piece85 : checked node208 6 none ![(16,16),(19,28),(34,39),(12,22)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece86 : checked node210 6 none ![(16,16),(19,28),(40,44),(12,22)] := by decide

private theorem piece87 : checked node211 6 none ![(16,16),(19,28),(34,44),(12,22)] := splitPiece (transfer piece85 (by decide) (by decide)) (transfer piece86 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece88 : checked node57 6 none ![(16,16),(29,37),(34,44),(12,22)] := by decide

private theorem piece89 : checked node212 6 none ![(16,16),(19,37),(34,44),(12,22)] := splitPiece (transfer piece87 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

private theorem piece90 : checked node213 6 none ![(16,16),(19,37),(23,44),(12,22)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece89 (by decide) (by decide))

private theorem piece91 : checked node214 6 none ![(16,16),(19,37),(23,44),(0,22)] := splitPiece (transfer piece75 (by decide) (by decide)) (transfer piece90 (by decide) (by decide))

private theorem piece92 : checked node215 6 none ![(16,16),(19,37),(1,44),(0,22)] := splitPiece (transfer piece66 (by decide) (by decide)) (transfer piece91 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece93 : checked node1 6 none ![(16,16),(19,37),(1,44),(23,44)] := by decide

private theorem piece94 : checked node216 6 none ![(16,16),(19,37),(1,44),(0,44)] := splitPiece (transfer piece92 (by decide) (by decide)) (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node217 6 (some (0,![(13,31),(23,33),(1,44),(0,44)])) ![(16,16),(19,37),(1,44),(0,44)] := endPiece (transfer piece94 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece96 : checked node3 6 (some (0,![(13,31),(23,33),(1,44),(0,44)])) ![(11,33),(19,37),(16,16),(0,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece97 : checked node4 6 (some (0,![(13,31),(23,33),(1,44),(0,44)])) ![(11,33),(19,37),(1,44),(16,16)] := by decide

private theorem piece98 : checked node218 7 none ![(17,27),(28,28),(1,39),(0,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece95 (by decide) (by decide)
  · trivial
  · exact transfer piece96 (by decide) (by decide)
  · exact transfer piece97 (by decide) (by decide)

private theorem piece99 : checked node219 7 (some (0,![(19,25),(0,37),(1,33),(5,44)])) ![(17,27),(28,28),(1,39),(0,44)] := endPiece (transfer piece98 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece100 : checked node0 7 none ![(17,27),(0,41),(28,28),(0,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece101 : checked node0 7 none ![(17,22),(0,5),(28,28),(23,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece102 : checked node32 4 (some (0,![(1,37),(0,25),(1,44),(0,7)])) ![(26,26),(0,29),(1,44),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece103 : checked node33 3 none ![(16,16),(17,35),(1,22),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece104 : checked node53 3 none ![(16,16),(17,35),(23,33),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece105 : checked node61 3 none ![(16,16),(17,35),(34,44),(0,15)] := by decide

private theorem piece106 : checked node62 3 none ![(16,16),(17,35),(23,44),(0,15)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece105 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece107 : checked node1 3 none ![(16,16),(17,35),(23,44),(16,31)] := by decide

private theorem piece108 : checked node63 3 none ![(16,16),(17,35),(23,44),(0,31)] := splitPiece (transfer piece106 (by decide) (by decide)) (transfer piece107 (by decide) (by decide))

private theorem piece109 : checked node64 3 none ![(16,16),(17,35),(1,44),(0,31)] := splitPiece (transfer piece103 (by decide) (by decide)) (transfer piece108 (by decide) (by decide))

private theorem piece110 : checked node65 3 (some (0,![(1,43),(21,31),(1,44),(0,23)])) ![(16,16),(17,35),(1,44),(0,31)] := endPiece (transfer piece109 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece111 : checked node221 3 (some (0,![(1,43),(21,31),(1,44),(0,23)])) ![(1,43),(17,35),(16,16),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece112 : checked node4 3 (some (0,![(1,43),(21,31),(1,44),(0,23)])) ![(1,43),(17,35),(1,44),(16,16)] := by decide

private theorem piece113 : checked node222 4 none ![(1,39),(26,26),(1,44),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece110 (by decide) (by decide)
  · trivial
  · exact transfer piece111 (by decide) (by decide)
  · exact transfer piece112 (by decide) (by decide)

private theorem piece114 : checked node223 4 (some (0,![(1,37),(0,25),(1,44),(0,7)])) ![(1,39),(26,26),(1,44),(0,15)] := endPiece (transfer piece113 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece115 : checked node10 4 (some (0,![(1,37),(0,25),(1,44),(0,7)])) ![(1,39),(0,29),(26,26),(0,15)] := by decide

private theorem piece116 : checked node224 5 none ![(5,33),(1,19),(5,44),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece102 (by decide) (by decide)
  · exact transfer piece114 (by decide) (by decide)
  · exact transfer piece115 (by decide) (by decide)
  · trivial

private theorem piece117 : checked node225 5 (some (0,![(7,31),(5,15),(11,44),(5,44)])) ![(5,33),(1,19),(5,44),(0,0)] := endPiece (transfer piece116 (by decide) (by decide))

private theorem piece118 : checked node226 6 none ![(11,27),(10,10),(17,39),(13,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece117 (by decide) (by decide)

private theorem piece119 : checked node227 6 (some (0,![(13,25),(0,11),(23,33),(21,41)])) ![(11,27),(10,10),(17,39),(13,44)] := endPiece (transfer piece118 (by decide) (by decide))

private theorem piece120 : checked node228 7 none ![(17,22),(0,5),(28,28),(29,33)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece119 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece121 : checked node229 7 none ![(17,22),(0,5),(28,28),(23,33)] := splitPiece (transfer piece101 (by decide) (by decide)) (transfer piece120 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece122 : checked node0 7 none ![(17,22),(6,10),(28,28),(23,28)] := by decide

private theorem piece123 : checked node227 6 (some (0,![(13,25),(1,15),(23,33),(21,41)])) ![(11,27),(10,10),(17,39),(13,44)] := endPiece (transfer piece118 (by decide) (by decide))

private theorem piece124 : checked node228 7 none ![(17,22),(6,10),(28,28),(29,33)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece123 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece125 : checked node229 7 none ![(17,22),(6,10),(28,28),(23,33)] := splitPiece (transfer piece122 (by decide) (by decide)) (transfer piece124 (by decide) (by decide))

private theorem piece126 : checked node230 7 none ![(17,22),(0,10),(28,28),(23,33)] := splitPiece (transfer piece121 (by decide) (by decide)) (transfer piece125 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece127 : checked node231 7 none ![(23,27),(0,10),(28,28),(23,33)] := by decide

private theorem piece128 : checked node232 7 none ![(17,27),(0,10),(28,28),(23,33)] := splitPiece (transfer piece126 (by decide) (by decide)) (transfer piece127 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece129 : checked node1 7 none ![(17,27),(11,20),(28,28),(23,33)] := by decide

private theorem piece130 : checked node233 7 none ![(17,27),(0,20),(28,28),(23,33)] := splitPiece (transfer piece128 (by decide) (by decide)) (transfer piece129 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece131 : checked node27 7 none ![(17,27),(0,20),(28,28),(34,44)] := by decide

private theorem piece132 : checked node234 7 none ![(17,27),(0,20),(28,28),(23,44)] := splitPiece (transfer piece130 (by decide) (by decide)) (transfer piece131 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece133 : checked node1 7 none ![(17,27),(21,41),(28,28),(23,44)] := by decide

private theorem piece134 : checked node235 7 none ![(17,27),(0,41),(28,28),(23,44)] := splitPiece (transfer piece132 (by decide) (by decide)) (transfer piece133 (by decide) (by decide))

private theorem piece135 : checked node236 7 none ![(17,27),(0,41),(28,28),(0,44)] := splitPiece (transfer piece100 (by decide) (by decide)) (transfer piece134 (by decide) (by decide))

private theorem piece136 : checked node237 7 (some (0,![(19,25),(0,37),(1,33),(5,44)])) ![(17,27),(0,41),(28,28),(0,44)] := endPiece (transfer piece135 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece137 : checked node0 7 none ![(17,27),(0,20),(1,20),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece138 : checked node0 7 none ![(17,27),(0,10),(21,30),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece139 : checked node32 4 (some (0,![(1,43),(0,25),(1,44),(0,7)])) ![(26,26),(0,29),(1,44),(0,15)] := by decide

private theorem piece140 : checked node222 4 none ![(1,43),(26,26),(1,44),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece110 (by decide) (by decide)
  · trivial
  · exact transfer piece111 (by decide) (by decide)
  · exact transfer piece112 (by decide) (by decide)

private theorem piece141 : checked node223 4 (some (0,![(1,43),(0,25),(1,44),(0,7)])) ![(1,43),(26,26),(1,44),(0,15)] := endPiece (transfer piece140 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece142 : checked node10 4 (some (0,![(1,43),(0,25),(1,44),(0,7)])) ![(1,43),(0,29),(26,26),(0,15)] := by decide

private theorem piece143 : checked node224 5 none ![(5,39),(1,19),(7,44),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece139 (by decide) (by decide)
  · exact transfer piece141 (by decide) (by decide)
  · exact transfer piece142 (by decide) (by decide)
  · trivial

private theorem piece144 : checked node225 5 (some (0,![(7,37),(5,15),(13,44),(5,44)])) ![(5,39),(1,19),(7,44),(0,0)] := endPiece (transfer piece143 (by decide) (by decide))

private theorem piece145 : checked node226 6 none ![(11,33),(10,10),(19,44),(13,43)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece144 (by decide) (by decide)

private theorem piece146 : checked node227 6 (some (0,![(13,31),(0,15),(25,44),(21,35)])) ![(11,33),(10,10),(19,44),(13,43)] := endPiece (transfer piece145 (by decide) (by decide))

private theorem piece147 : checked node228 7 none ![(17,27),(0,10),(31,39),(28,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece146 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece148 : checked node238 7 none ![(17,27),(0,10),(21,39),(28,28)] := splitPiece (transfer piece138 (by decide) (by decide)) (transfer piece147 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece149 : checked node1 7 none ![(17,27),(11,20),(21,39),(28,28)] := by decide

private theorem piece150 : checked node239 7 none ![(17,27),(0,20),(21,39),(28,28)] := splitPiece (transfer piece148 (by decide) (by decide)) (transfer piece149 (by decide) (by decide))

private theorem piece151 : checked node240 7 none ![(17,27),(0,20),(1,39),(28,28)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece150 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece152 : checked node1 7 none ![(17,27),(21,41),(1,39),(28,28)] := by decide

private theorem piece153 : checked node241 7 none ![(17,27),(0,41),(1,39),(28,28)] := splitPiece (transfer piece151 (by decide) (by decide)) (transfer piece152 (by decide) (by decide))

private theorem piece154 : checked node242 7 (some (0,![(19,25),(0,37),(1,33),(5,44)])) ![(17,27),(0,41),(1,39),(28,28)] := endPiece (transfer piece153 (by decide) (by decide))

private theorem piece155 : checked node243 8 none ![(22,22),(0,31),(5,27),(13,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece99 (by decide) (by decide)
  · exact transfer piece136 (by decide) (by decide)
  · exact transfer piece154 (by decide) (by decide)

private theorem piece156 : checked node244 8 (some (0,![(19,43),(0,27),(11,21),(21,44)])) ![(22,22),(0,31),(5,27),(13,44)] := endPiece (transfer piece155 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece157 : checked node154 8 (some (0,![(19,43),(0,27),(11,21),(21,44)])) ![(17,43),(22,22),(5,27),(13,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece158 : checked node32 5 (some (0,![(1,43),(0,25),(1,44),(0,7)])) ![(26,26),(0,29),(1,44),(0,15)] := by decide

private theorem piece159 : checked node65 4 (some (0,![(1,43),(21,31),(1,44),(0,23)])) ![(16,16),(17,35),(1,44),(0,31)] := endPiece (transfer piece10 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece160 : checked node221 4 (some (0,![(1,43),(21,31),(1,44),(0,23)])) ![(1,43),(17,35),(16,16),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece161 : checked node4 4 (some (0,![(1,43),(21,31),(1,44),(0,23)])) ![(1,43),(17,35),(1,44),(16,16)] := by decide

private theorem piece162 : checked node222 5 none ![(1,43),(26,26),(1,44),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece159 (by decide) (by decide)
  · trivial
  · exact transfer piece160 (by decide) (by decide)
  · exact transfer piece161 (by decide) (by decide)

private theorem piece163 : checked node223 5 (some (0,![(1,43),(0,25),(1,44),(0,7)])) ![(1,43),(26,26),(1,44),(0,15)] := endPiece (transfer piece162 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece164 : checked node10 5 (some (0,![(1,43),(0,25),(1,44),(0,7)])) ![(1,43),(0,29),(26,26),(0,15)] := by decide

private theorem piece165 : checked node224 6 none ![(5,43),(1,19),(1,44),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece163 (by decide) (by decide)
  · exact transfer piece164 (by decide) (by decide)
  · trivial

private theorem piece166 : checked node225 6 (some (0,![(7,43),(5,15),(5,39),(0,44)])) ![(5,43),(1,19),(1,44),(0,0)] := endPiece (transfer piece165 (by decide) (by decide))

private theorem piece167 : checked node226 7 none ![(11,43),(10,10),(11,33),(0,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece166 (by decide) (by decide)

private theorem piece168 : checked node227 7 (some (0,![(13,43),(0,37),(17,27),(5,44)])) ![(11,43),(10,10),(11,33),(0,44)] := endPiece (transfer piece167 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece169 : checked node9 7 (some (0,![(13,43),(0,37),(17,27),(5,44)])) ![(11,43),(0,41),(11,33),(10,10)] := by decide

private theorem piece170 : checked node245 8 none ![(17,43),(0,31),(22,22),(13,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece168 (by decide) (by decide)
  · trivial
  · exact transfer piece169 (by decide) (by decide)

private theorem piece171 : checked node246 8 (some (0,![(19,43),(0,27),(11,21),(21,44)])) ![(17,43),(0,31),(22,22),(13,44)] := endPiece (transfer piece170 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece172 : checked node10 8 (some (0,![(19,43),(0,27),(11,21),(21,44)])) ![(17,43),(0,31),(5,27),(22,22)] := by decide

private theorem piece173 : checked node247 9 none ![(23,43),(0,21),(16,16),(29,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece156 (by decide) (by decide)
  · exact transfer piece157 (by decide) (by decide)
  · exact transfer piece171 (by decide) (by decide)
  · exact transfer piece172 (by decide) (by decide)

private theorem piece174 : checked node248 9 none ![(1,43),(0,21),(16,16),(29,44)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece173 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece175 : checked node1 9 none ![(1,43),(22,43),(16,16),(29,44)] := by decide

private theorem piece176 : checked node249 9 none ![(1,43),(0,43),(16,16),(29,44)] := splitPiece (transfer piece174 (by decide) (by decide)) (transfer piece175 (by decide) (by decide))

private theorem piece177 : checked node250 9 (some (0,![(1,43),(0,43),(1,44),(37,44)])) ![(1,43),(0,43),(16,16),(29,44)] := endPiece (transfer piece176 (by decide) (by decide))

private theorem piece178 : checked node251 10 none ![(1,43),(0,43),(1,44),(44,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece63 (by decide) (by decide)
  · exact transfer piece64 (by decide) (by decide)
  · exact transfer piece177 (by decide) (by decide)
  · trivial

private theorem piece179 : checked node252 10 (some (0,![(1,43),(0,43),(1,44),(0,44)])) ![(1,43),(0,43),(1,44),(44,44)] := endPiece (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node253 11 none ![(1,43),(0,43),(1,44),(0,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece62 (by decide) (by decide)
  · exact transfer piece179 (by decide) (by decide)

private theorem dead : checked node253 11 none (cap) := transfer piece180 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![6,10,12,16] : Fin 4 → ℝ) i) : 2*L ≤ 44*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<22) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node253 11 dead T (h.shift n0)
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
    U<(11/3:ℝ)*a ∨ U<(11/5:ℝ)*b ∨ U<(11/6:ℝ)*c ∨ U<(11/8:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/44) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end Medium3568

end Patrolling
