import Bound.AnchoredMetric
import Bound.MetricCutoffs
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric29

private def cap : CenteredBox 4 := ![(1,57),(0,57),(1,58),(0,58)]

set_option maxRecDepth 100000

def pos (i : Fin 1) (j : Fin 30) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,14,14,24]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,7,7,12]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58,58,58,58,58],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58,58,58,58,58],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,58,58,58,58,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 29 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 29 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node3 : MidTree 4 := .split 3 23 node1 node2

private def node4 : MidTree 4 := .endState node3

private def node5 : MidTree 4 := .endState node2

private def node6 : MidTree 4 := .ask 21 ![.empty, .empty, node4, node5]

private def node7 : MidTree 4 := .endState node6

private def node8 : MidTree 4 := .endState node0

private def node9 : MidTree 4 := .ask 14 ![.empty, node7, node8, .empty]

private def node10 : MidTree 4 := .endState node9

private def node11 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node10]

private def node12 : MidTree 4 := .endState node11

private def node13 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, .empty]

private def node14 : MidTree 4 := .split 3 29 node13 node2

private def node15 : MidTree 4 := .endState node14

private def node16 : MidTree 4 := .ask 16 ![.empty, node15, .empty, node8]

private def node17 : MidTree 4 := .endState node16

private def node18 : MidTree 4 := .split 3 29 node0 node2

private def node19 : MidTree 4 := .endState node18

private def node20 : MidTree 4 := .ask 13 ![.empty, .empty, node19, node5]

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .endState node1

private def node23 : MidTree 4 := .ask 21 ![.empty, .empty, node22, .empty]

private def node24 : MidTree 4 := .endState node23

private def node25 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node24]

private def node26 : MidTree 4 := .endState node25

private def node27 : MidTree 4 := .ask 15 ![.empty, node15, .empty, node8]

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .ask 7 ![.empty, node26, node28, .empty]

private def node30 : MidTree 4 := .midState node29

private def node31 : MidTree 4 := .split 3 34 node0 node2

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .ask 17 ![.empty, node32, .empty, node8]

private def node34 : MidTree 4 := .endState node33

private def node35 : MidTree 4 := .ask 10 ![node30, node5, node34, .empty]

private def node36 : MidTree 4 := .endState node35

private def node37 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, node36]

private def node38 : MidTree 4 := .endState node37

private def node39 : MidTree 4 := .ask 21 ![.empty, node21, node38, .empty]

private def node40 : MidTree 4 := .endState node39

private def node41 : MidTree 4 := .ask 9 ![.empty, node12, node17, node40]

private def node42 : MidTree 4 := .endState node41

private def node43 : MidTree 4 := .ask 22 ![.empty, .empty, node19, node5]

private def node44 : MidTree 4 := .endState node43

private def node45 : MidTree 4 := .ask 15 ![.empty, node44, node19, node5]

private def node46 : MidTree 4 := .midState node45

private def node47 : MidTree 4 := .ask 12 ![node46, .empty, node19, node5]

private def node48 : MidTree 4 := .endState node47

private def node49 : MidTree 4 := .split 3 29 node1 node2

private def node50 : MidTree 4 := .endState node49

private def node51 : MidTree 4 := .ask 7 ![.empty, node50, .empty, node8]

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .ask 14 ![.empty, node50, node52, node8]

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 16 ![node54, node32, .empty, node8]

private def node56 : MidTree 4 := .endState node55

private def node57 : MidTree 4 := .ask 7 ![.empty, node5, node56, .empty]

private def node58 : MidTree 4 := .split 0 21 node35 node57

private def node59 : MidTree 4 := .split 1 28 node58 node2

private def node60 : MidTree 4 := .endState node59

private def node61 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, node60]

private def node62 : MidTree 4 := .endState node61

private def node63 : MidTree 4 := .ask 20 ![.empty, node48, node62, .empty]

private def node64 : MidTree 4 := .endState node63

private def node65 : MidTree 4 := .ask 7 ![node42, node26, .empty, node64]

private def node66 : MidTree 4 := .ask 12 ![.empty, .empty, node19, node5]

private def node67 : MidTree 4 := .endState node66

private def node68 : MidTree 4 := .ask 7 ![.empty, node32, .empty, node8]

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .ask 14 ![.empty, node5, node69, .empty]

private def node71 : MidTree 4 := .endState node70

private def node72 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, node71]

private def node73 : MidTree 4 := .endState node72

private def node74 : MidTree 4 := .ask 7 ![.empty, node5, .empty, .empty]

private def node75 : MidTree 4 := .endState node74

private def node76 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node75]

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .ask 21 ![.empty, .empty, node77, .empty]

private def node79 : MidTree 4 := .ask 16 ![.empty, .empty, node22, .empty]

private def node80 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, node75]

private def node81 : MidTree 4 := .endState node80

private def node82 : MidTree 4 := .ask 22 ![.empty, .empty, node81, .empty]

private def node83 : MidTree 4 := .midState node0

private def node84 : MidTree 4 := .ask 18 ![.empty, .empty, node83, .empty]

private def node85 : MidTree 4 := .split 0 40 node82 node84

private def node86 : MidTree 4 := .split 2 48 node85 node85

private def node87 : MidTree 4 := .split 1 10 node86 node86

private def node88 : MidTree 4 := .split 3 7 node79 node87

private def node89 : MidTree 4 := .split 0 37 node78 node88

private def node90 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node91 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, .empty]

private def node92 : MidTree 4 := .split 0 40 node82 node91

private def node93 : MidTree 4 := .split 2 55 node92 node92

private def node94 : MidTree 4 := .split 1 10 node93 node93

private def node95 : MidTree 4 := .split 3 7 node90 node94

private def node96 : MidTree 4 := .split 0 37 node78 node95

private def node97 : MidTree 4 := .split 2 51 node89 node96

private def node98 : MidTree 4 := .ask 22 ![.empty, .empty, node8, .empty]

private def node99 : MidTree 4 := .ask 18 ![.empty, .empty, node22, .empty]

private def node100 : MidTree 4 := .split 0 40 node98 node99

private def node101 : MidTree 4 := .split 2 48 node100 node100

private def node102 : MidTree 4 := .split 1 18 node79 node101

private def node103 : MidTree 4 := .split 1 18 node86 node86

private def node104 : MidTree 4 := .split 3 7 node102 node103

private def node105 : MidTree 4 := .split 0 37 node78 node104

private def node106 : MidTree 4 := .split 0 40 node98 node91

private def node107 : MidTree 4 := .split 2 55 node106 node106

private def node108 : MidTree 4 := .split 1 18 node90 node107

private def node109 : MidTree 4 := .split 1 18 node93 node93

private def node110 : MidTree 4 := .split 3 7 node108 node109

private def node111 : MidTree 4 := .split 0 37 node78 node110

private def node112 : MidTree 4 := .split 2 51 node105 node111

private def node113 : MidTree 4 := .split 1 14 node97 node112

private def node114 : MidTree 4 := .split 0 42 node113 node84

private def node115 : MidTree 4 := .split 2 44 node0 node114

private def node116 : MidTree 4 := .split 2 29 node1 node115

private def node117 : MidTree 4 := .midState node116

private def node118 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node117]

private def node119 : MidTree 4 := .endState node118

private def node120 : MidTree 4 := .ask 14 ![.empty, node19, .empty, node8]

private def node121 : MidTree 4 := .endState node120

private def node122 : MidTree 4 := .ask 7 ![.empty, node119, node121, .empty]

private def node123 : MidTree 4 := .endState node122

private def node124 : MidTree 4 := .ask 19 ![.empty, node67, node73, node123]

private def node125 : MidTree 4 := .endState node124

private def node126 : MidTree 4 := .split 0 30 node84 node82

private def node127 : MidTree 4 := .split 2 44 node0 node126

private def node128 : MidTree 4 := .split 0 39 node127 node84

private def node129 : MidTree 4 := .split 2 29 node0 node128

private def node130 : MidTree 4 := .midState node129

private def node131 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node130]

private def node132 : MidTree 4 := .endState node131

private def node133 : MidTree 4 := .ask 16 ![node54, node19, .empty, node8]

private def node134 : MidTree 4 := .endState node133

private def node135 : MidTree 4 := .ask 7 ![.empty, node132, node134, .empty]

private def node136 : MidTree 4 := .endState node135

private def node137 : MidTree 4 := .ask 21 ![node125, .empty, node81, node136]

private def node138 : MidTree 4 := .split 0 29 node65 node137

private def node139 : MidTree 4 := .split 2 29 node0 node138

private def node140 : MidTree 4 := .split 3 26 node0 node2

private def node141 : MidTree 4 := .endState node140

private def node142 : MidTree 4 := .ask 20 ![.empty, node48, node141, node5]

private def node143 : MidTree 4 := .midState node2

private def node144 : MidTree 4 := .ask 22 ![.empty, .empty, node81, node143]

private def node145 : MidTree 4 := .endState node144

private def node146 : MidTree 4 := .ask 12 ![.empty, node145, .empty, node5]

private def node147 : MidTree 4 := .ask 22 ![.empty, node67, node81, .empty]

private def node148 : MidTree 4 := .midState node147

private def node149 : MidTree 4 := .split 3 27 node0 node2

private def node150 : MidTree 4 := .endState node149

private def node151 : MidTree 4 := .ask 12 ![.empty, .empty, node150, node5]

private def node152 : MidTree 4 := .endState node151

private def node153 : MidTree 4 := .ask 19 ![node148, node152, node8, .empty]

private def node154 : MidTree 4 := .split 0 36 node146 node153

private def node155 : MidTree 4 := .split 3 23 node0 node2

private def node156 : MidTree 4 := .endState node155

private def node157 : MidTree 4 := .ask 12 ![.empty, .empty, node156, node5]

private def node158 : MidTree 4 := .endState node157

private def node159 : MidTree 4 := .ask 22 ![.empty, node158, node8, .empty]

private def node160 : MidTree 4 := .endState node159

private def node161 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node160]

private def node162 : MidTree 4 := .endState node161

private def node163 : MidTree 4 := .ask 22 ![.empty, node67, node19, node5]

private def node164 : MidTree 4 := .midState node163

private def node165 : MidTree 4 := .ask 19 ![node164, node67, node19, node5]

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .ask 26 ![.empty, .empty, .empty, .empty]

private def node168 : MidTree 4 := .split 3 28 node167 node2

private def node169 : MidTree 4 := .split 3 28 node0 node2

private def node170 : MidTree 4 := .split 1 32 node168 node169

private def node171 : MidTree 4 := .split 3 18 node0 node170

private def node172 : MidTree 4 := .endState node171

private def node173 : MidTree 4 := .ask 18 ![node162, node166, node172, node5]

private def node174 : MidTree 4 := .split 0 36 node146 node173

private def node175 : MidTree 4 := .split 3 7 node154 node174

private def node176 : MidTree 4 := .split 3 24 node0 node2

private def node177 : MidTree 4 := .endState node176

private def node178 : MidTree 4 := .ask 19 ![.empty, node67, node177, node5]

private def node179 : MidTree 4 := .midState node178

private def node180 : MidTree 4 := .ask 21 ![.empty, .empty, node50, node5]

private def node181 : MidTree 4 := .endState node180

private def node182 : MidTree 4 := .ask 14 ![.empty, node181, node19, node5]

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .ask 12 ![node183, .empty, node19, node5]

private def node185 : MidTree 4 := .endState node184

private def node186 : MidTree 4 := .split 0 37 node169 node169

private def node187 : MidTree 4 := .split 1 40 node186 node186

private def node188 : MidTree 4 := .split 3 18 node0 node187

private def node189 : MidTree 4 := .endState node188

private def node190 : MidTree 4 := .ask 22 ![node179, node185, node189, .empty]

private def node191 : MidTree 4 := .split 1 36 node175 node190

private def node192 : MidTree 4 := .split 1 25 node169 node169

private def node193 : MidTree 4 := .split 3 18 node0 node192

private def node194 : MidTree 4 := .split 1 47 node169 node169

private def node195 : MidTree 4 := .split 3 18 node0 node194

private def node196 : MidTree 4 := .split 1 36 node193 node195

private def node197 : MidTree 4 := .endState node196

private def node198 : MidTree 4 := .ask 19 ![.empty, node67, node197, .empty]

private def node199 : MidTree 4 := .split 0 43 node191 node198

private def node200 : MidTree 4 := .split 2 44 node0 node199

private def node201 : MidTree 4 := .split 1 44 node169 node169

private def node202 : MidTree 4 := .split 0 42 node201 node201

private def node203 : MidTree 4 := .split 3 18 node0 node202

private def node204 : MidTree 4 := .endState node203

private def node205 : MidTree 4 := .ask 12 ![.empty, .empty, node204, node5]

private def node206 : MidTree 4 := .split 1 43 node200 node205

private def node207 : MidTree 4 := .split 1 32 node31 node31

private def node208 : MidTree 4 := .split 3 22 node0 node207

private def node209 : MidTree 4 := .endState node208

private def node210 : MidTree 4 := .ask 18 ![node162, node166, node209, node5]

private def node211 : MidTree 4 := .split 0 36 node146 node210

private def node212 : MidTree 4 := .ask 18 ![node162, node166, node141, node5]

private def node213 : MidTree 4 := .split 0 36 node146 node212

private def node214 : MidTree 4 := .split 3 22 node211 node213

private def node215 : MidTree 4 := .ask 19 ![.empty, node67, node19, node5]

private def node216 : MidTree 4 := .midState node215

private def node217 : MidTree 4 := .ask 22 ![node216, node185, node141, node5]

private def node218 : MidTree 4 := .split 1 36 node214 node217

private def node219 : MidTree 4 := .ask 19 ![.empty, node67, node141, node5]

private def node220 : MidTree 4 := .split 0 43 node218 node219

private def node221 : MidTree 4 := .split 2 44 node0 node220

private def node222 : MidTree 4 := .ask 12 ![.empty, .empty, node141, node5]

private def node223 : MidTree 4 := .split 1 43 node221 node222

private def node224 : MidTree 4 := .split 3 14 node206 node223

private def node225 : MidTree 4 := .split 0 29 node142 node224

private def node226 : MidTree 4 := .split 2 29 node0 node225

private def node227 : MidTree 4 := .split 1 28 node139 node226

private def node228 : MidTree 4 := .split 3 32 node0 node2

private def node229 : MidTree 4 := .endState node228

private def node230 : MidTree 4 := .ask 17 ![.empty, node15, .empty, node8]

private def node231 : MidTree 4 := .endState node230

private def node232 : MidTree 4 := .ask 10 ![.empty, node229, node231, node8]

private def node233 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node8]

private def node234 : MidTree 4 := .ask 7 ![.empty, node5, node34, .empty]

private def node235 : MidTree 4 := .endState node234

private def node236 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, node235]

private def node237 : MidTree 4 := .endState node236

private def node238 : MidTree 4 := .ask 10 ![.empty, node19, node231, node8]

private def node239 : MidTree 4 := .midState node238

private def node240 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node241 : MidTree 4 := .endState node240

private def node242 : MidTree 4 := .ask 7 ![node239, node15, node231, node241]

private def node243 : MidTree 4 := .endState node242

private def node244 : MidTree 4 := .ask 11 ![node237, .empty, node243, node8]

private def node245 : MidTree 4 := .ask 16 ![node54, node15, .empty, node22]

private def node246 : MidTree 4 := .endState node245

private def node247 : MidTree 4 := .ask 7 ![.empty, node229, node246, node8]

private def node248 : MidTree 4 := .split 0 22 node244 node247

private def node249 : MidTree 4 := .split 3 25 node240 node2

private def node250 : MidTree 4 := .split 3 25 node0 node2

private def node251 : MidTree 4 := .split 2 23 node249 node250

private def node252 : MidTree 4 := .split 3 36 node251 node2

private def node253 : MidTree 4 := .endState node252

private def node254 : MidTree 4 := .ask 7 ![.empty, node253, node246, .empty]

private def node255 : MidTree 4 := .split 0 22 node244 node254

private def node256 : MidTree 4 := .split 3 37 node248 node255

private def node257 : MidTree 4 := .ask 7 ![node239, node15, node231, node22]

private def node258 : MidTree 4 := .endState node257

private def node259 : MidTree 4 := .ask 11 ![node237, node229, node258, node8]

private def node260 : MidTree 4 := .split 0 22 node259 node247

private def node261 : MidTree 4 := .ask 11 ![node237, node253, node258, node8]

private def node262 : MidTree 4 := .split 0 22 node261 node254

private def node263 : MidTree 4 := .split 3 37 node260 node262

private def node264 : MidTree 4 := .split 1 7 node256 node263

private def node265 : MidTree 4 := .split 3 30 node13 node2

private def node266 : MidTree 4 := .split 2 13 node265 node265

private def node267 : MidTree 4 := .split 3 39 node266 node2

private def node268 : MidTree 4 := .split 3 30 node0 node2

private def node269 : MidTree 4 := .split 2 33 node265 node268

private def node270 : MidTree 4 := .split 3 39 node269 node2

private def node271 : MidTree 4 := .split 2 23 node267 node270

private def node272 : MidTree 4 := .endState node271

private def node273 : MidTree 4 := .ask 7 ![.empty, node272, node246, .empty]

private def node274 : MidTree 4 := .split 0 22 node244 node273

private def node275 : MidTree 4 := .ask 11 ![node237, node272, node258, node8]

private def node276 : MidTree 4 := .split 0 22 node275 node273

private def node277 : MidTree 4 := .split 1 7 node274 node276

private def node278 : MidTree 4 := .split 3 44 node264 node277

private def node279 : MidTree 4 := .split 2 15 node233 node278

private def node280 : MidTree 4 := .split 1 14 node279 node2

private def node281 : MidTree 4 := .split 0 15 node232 node280

private def node282 : MidTree 4 := .ask 7 ![.empty, node229, node134, node8]

private def node283 : MidTree 4 := .split 0 29 node281 node282

private def node284 : MidTree 4 := .split 2 29 node283 node138

private def node285 : MidTree 4 := .split 1 28 node284 node2

private def node286 : MidTree 4 := .split 3 29 node227 node285

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 29 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 29)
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
private theorem piece0 : checked node0 9 none ![(1,57),(0,28),(1,29),(0,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node42 8 (some (0,![(1,31),(0,35),(23,58),(0,41)])) ![(14,14),(0,41),(17,58),(0,53)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node26 8 (some (0,![(1,31),(0,35),(23,58),(0,41)])) ![(1,33),(14,14),(17,58),(0,53)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node64 8 (some (0,![(1,31),(0,35),(23,58),(0,41)])) ![(1,33),(0,41),(17,58),(14,14)] := by decide

private theorem piece4 : checked node65 9 none ![(1,29),(0,28),(30,58),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · trivial
  · exact transfer piece3 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece5 : checked node67 7 (some (0,![(41,43),(0,49),(9,58),(0,58)])) ![(39,45),(38,38),(3,58),(0,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node73 7 (some (0,![(41,43),(0,49),(9,58),(0,58)])) ![(39,45),(0,55),(38,38),(0,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node1 5 none ![(33,51),(7,21),(1,29),(3,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node0 5 none ![(33,51),(7,21),(30,44),(3,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece9 : checked node89 5 none ![(33,42),(7,14),(45,51),(3,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece10 : checked node96 5 none ![(33,42),(7,14),(52,58),(3,11)] := by decide

private theorem piece11 : checked node97 5 none ![(33,42),(7,14),(45,58),(3,11)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece12 : checked node105 5 none ![(33,42),(15,21),(45,51),(3,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece13 : checked node111 5 none ![(33,42),(15,21),(52,58),(3,11)] := by decide

private theorem piece14 : checked node112 5 none ![(33,42),(15,21),(45,58),(3,11)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

private theorem piece15 : checked node113 5 none ![(33,42),(7,21),(45,58),(3,11)] := splitPiece (transfer piece11 (by decide) (by decide)) (transfer piece14 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece16 : checked node84 5 none ![(43,51),(7,21),(45,58),(3,11)] := by decide

private theorem piece17 : checked node114 5 none ![(33,51),(7,21),(45,58),(3,11)] := splitPiece (transfer piece15 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

private theorem piece18 : checked node115 5 none ![(33,51),(7,21),(30,58),(3,11)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece17 (by decide) (by decide))

private theorem piece19 : checked node116 5 none ![(33,51),(7,21),(1,58),(3,11)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node117 5 (some (0,![(33,51),(7,21),(1,58),(3,58)])) ![(31,53),(1,27),(1,58),(0,0)] := midPiece (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node118 6 none ![(35,49),(14,14),(1,58),(15,58)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece20 (by decide) (by decide)

private theorem piece22 : checked node119 6 (some (0,![(37,47),(0,57),(1,58),(27,49)])) ![(35,49),(14,14),(1,58),(15,58)] := endPiece (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node121 6 (some (0,![(37,47),(0,57),(1,58),(27,49)])) ![(35,49),(0,57),(14,14),(15,58)] := by decide

private theorem piece24 : checked node122 7 none ![(39,45),(0,55),(3,58),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece22 (by decide) (by decide)
  · exact transfer piece23 (by decide) (by decide)
  · trivial

private theorem piece25 : checked node123 7 (some (0,![(41,43),(0,49),(9,58),(0,58)])) ![(39,45),(0,55),(3,58),(38,38)] := endPiece (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node124 8 none ![(42,42),(0,41),(17,58),(0,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece5 (by decide) (by decide)
  · exact transfer piece6 (by decide) (by decide)
  · exact transfer piece25 (by decide) (by decide)

private theorem piece27 : checked node125 8 (some (0,![(29,57),(0,35),(23,58),(0,41)])) ![(42,42),(0,41),(17,58),(0,53)] := endPiece (transfer piece26 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece28 : checked node81 8 (some (0,![(29,57),(0,35),(23,58),(0,41)])) ![(27,57),(0,41),(42,42),(0,53)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node136 8 (some (0,![(29,57),(0,35),(23,58),(0,41)])) ![(27,57),(0,41),(17,58),(42,42)] := by decide

private theorem piece30 : checked node137 9 none ![(30,57),(0,28),(30,58),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece27 (by decide) (by decide)
  · trivial
  · exact transfer piece28 (by decide) (by decide)
  · exact transfer piece29 (by decide) (by decide)

private theorem piece31 : checked node138 9 none ![(1,57),(0,28),(30,58),(0,29)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece30 (by decide) (by decide))

private theorem piece32 : checked node139 9 none ![(1,57),(0,28),(1,58),(0,29)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node0 9 none ![(1,57),(29,57),(1,29),(0,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece34 : checked node142 9 none ![(1,29),(29,57),(30,58),(0,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece35 : checked node0 9 none ![(30,57),(29,43),(30,44),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node154 9 none ![(30,43),(29,36),(45,58),(0,7)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node174 9 none ![(30,43),(29,36),(45,58),(8,14)] := by decide

private theorem piece38 : checked node175 9 none ![(30,43),(29,36),(45,58),(0,14)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece39 : checked node190 9 none ![(30,43),(37,43),(45,58),(0,14)] := by decide

private theorem piece40 : checked node191 9 none ![(30,43),(29,43),(45,58),(0,14)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece41 : checked node198 9 none ![(44,57),(29,43),(45,58),(0,14)] := by decide

private theorem piece42 : checked node199 9 none ![(30,57),(29,43),(45,58),(0,14)] := splitPiece (transfer piece40 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

private theorem piece43 : checked node200 9 none ![(30,57),(29,43),(30,58),(0,14)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece44 : checked node205 9 none ![(30,57),(44,57),(30,58),(0,14)] := by decide

private theorem piece45 : checked node206 9 none ![(30,57),(29,57),(30,58),(0,14)] := splitPiece (transfer piece43 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece46 : checked node0 9 none ![(30,57),(29,43),(30,44),(15,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece47 : checked node211 9 none ![(30,43),(29,36),(45,58),(15,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece48 : checked node213 9 none ![(30,43),(29,36),(45,58),(23,29)] := by decide

private theorem piece49 : checked node214 9 none ![(30,43),(29,36),(45,58),(15,29)] := splitPiece (transfer piece47 (by decide) (by decide)) (transfer piece48 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece50 : checked node217 9 none ![(30,43),(37,43),(45,58),(15,29)] := by decide

private theorem piece51 : checked node218 9 none ![(30,43),(29,43),(45,58),(15,29)] := splitPiece (transfer piece49 (by decide) (by decide)) (transfer piece50 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece52 : checked node219 9 none ![(44,57),(29,43),(45,58),(15,29)] := by decide

private theorem piece53 : checked node220 9 none ![(30,57),(29,43),(45,58),(15,29)] := splitPiece (transfer piece51 (by decide) (by decide)) (transfer piece52 (by decide) (by decide))

private theorem piece54 : checked node221 9 none ![(30,57),(29,43),(30,58),(15,29)] := splitPiece (transfer piece46 (by decide) (by decide)) (transfer piece53 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece55 : checked node222 9 none ![(30,57),(44,57),(30,58),(15,29)] := by decide

private theorem piece56 : checked node223 9 none ![(30,57),(29,57),(30,58),(15,29)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

private theorem piece57 : checked node224 9 none ![(30,57),(29,57),(30,58),(0,29)] := splitPiece (transfer piece45 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

private theorem piece58 : checked node225 9 none ![(1,57),(29,57),(30,58),(0,29)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece57 (by decide) (by decide))

private theorem piece59 : checked node226 9 none ![(1,57),(29,57),(1,58),(0,29)] := splitPiece (transfer piece33 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

private theorem piece60 : checked node227 9 none ![(1,57),(0,57),(1,58),(0,29)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece59 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece61 : checked node232 9 none ![(1,15),(0,28),(1,29),(30,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece62 : checked node233 9 none ![(16,29),(0,14),(1,15),(30,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node248 9 none ![(16,29),(0,7),(16,29),(30,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece64 : checked node255 9 none ![(16,29),(0,7),(16,29),(38,44)] := by decide

private theorem piece65 : checked node256 9 none ![(16,29),(0,7),(16,29),(30,44)] := splitPiece (transfer piece63 (by decide) (by decide)) (transfer piece64 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece66 : checked node260 9 none ![(16,29),(8,14),(16,29),(30,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece67 : checked node262 9 none ![(16,29),(8,14),(16,29),(38,44)] := by decide

private theorem piece68 : checked node263 9 none ![(16,29),(8,14),(16,29),(30,44)] := splitPiece (transfer piece66 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

private theorem piece69 : checked node264 9 none ![(16,29),(0,14),(16,29),(30,44)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece68 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece70 : checked node274 9 none ![(16,29),(0,7),(16,29),(45,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece71 : checked node275 9 none ![(16,22),(8,14),(16,29),(45,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece72 : checked node273 9 none ![(23,29),(8,14),(16,29),(45,58)] := by decide

private theorem piece73 : checked node276 9 none ![(16,29),(8,14),(16,29),(45,58)] := splitPiece (transfer piece71 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

private theorem piece74 : checked node277 9 none ![(16,29),(0,14),(16,29),(45,58)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

private theorem piece75 : checked node278 9 none ![(16,29),(0,14),(16,29),(30,58)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece74 (by decide) (by decide))

private theorem piece76 : checked node279 9 none ![(16,29),(0,14),(1,29),(30,58)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece75 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece77 : checked node2 9 none ![(16,29),(15,28),(1,29),(30,58)] := by decide

private theorem piece78 : checked node280 9 none ![(16,29),(0,28),(1,29),(30,58)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

private theorem piece79 : checked node281 9 none ![(1,29),(0,28),(1,29),(30,58)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece78 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece80 : checked node282 9 none ![(30,57),(0,28),(1,29),(30,58)] := by decide

private theorem piece81 : checked node283 9 none ![(1,57),(0,28),(1,29),(30,58)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece82 : checked node42 8 (some (0,![(1,31),(0,35),(23,58),(19,58)])) ![(14,14),(0,41),(17,58),(7,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece83 : checked node26 8 (some (0,![(1,31),(0,35),(23,58),(19,58)])) ![(1,33),(14,14),(17,58),(7,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece84 : checked node64 8 (some (0,![(1,31),(0,35),(23,58),(19,58)])) ![(1,33),(0,41),(17,58),(14,14)] := by decide

private theorem piece85 : checked node65 9 none ![(1,29),(0,28),(30,58),(30,58)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece82 (by decide) (by decide)
  · exact transfer piece83 (by decide) (by decide)
  · trivial
  · exact transfer piece84 (by decide) (by decide)

private theorem piece86 : checked node124 8 none ![(42,42),(0,41),(17,58),(7,58)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece5 (by decide) (by decide)
  · exact transfer piece6 (by decide) (by decide)
  · exact transfer piece25 (by decide) (by decide)

private theorem piece87 : checked node125 8 (some (0,![(29,57),(0,35),(23,58),(19,58)])) ![(42,42),(0,41),(17,58),(7,58)] := endPiece (transfer piece86 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece88 : checked node81 8 (some (0,![(29,57),(0,35),(23,58),(19,58)])) ![(27,57),(0,41),(42,42),(7,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece89 : checked node136 8 (some (0,![(29,57),(0,35),(23,58),(19,58)])) ![(27,57),(0,41),(17,58),(42,42)] := by decide

private theorem piece90 : checked node137 9 none ![(30,57),(0,28),(30,58),(30,58)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece87 (by decide) (by decide)
  · trivial
  · exact transfer piece88 (by decide) (by decide)
  · exact transfer piece89 (by decide) (by decide)

private theorem piece91 : checked node138 9 none ![(1,57),(0,28),(30,58),(30,58)] := splitPiece (transfer piece85 (by decide) (by decide)) (transfer piece90 (by decide) (by decide))

private theorem piece92 : checked node284 9 none ![(1,57),(0,28),(1,58),(30,58)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece91 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece93 : checked node2 9 none ![(1,57),(29,57),(1,58),(30,58)] := by decide

private theorem piece94 : checked node285 9 none ![(1,57),(0,57),(1,58),(30,58)] := splitPiece (transfer piece92 (by decide) (by decide)) (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node286 9 none ![(1,57),(0,57),(1,58),(0,58)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

private theorem dead : checked node286 9 none (cap) := transfer piece95 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 1, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 1) (i j : Fin 30), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 29),
    0 < lo g j i c → pos r (MetricCell.clip 29 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 29),
    hi g j i c < 58 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 29 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![4,14,14,24] : Fin 4 → ℝ) i) : 2*L ≤ 58*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<29) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g; norm_num [theta])
    (by intro g; fin_cases g; norm_num [theta]) cost lo hi
    (fun g j i c v inside r => metric_lower_cutoff _ (ordered r) _ _ (loTest g j i r) c v inside)
    (fun g j i c v inside r => metric_upper_cutoff _ (ordered r) _ _ (hiTest g j i r) c v inside) cap (by decide) node286 9 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g; fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(29/4:ℝ)*a ∨ U<(29/14:ℝ)*c ∨ U<(29/24:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/58) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric29

end Patrolling
