import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric17

private def cap : CenteredBox 4 := ![(1,33),(0,33),(1,34),(0,34)]

def pos (i : Fin 1) (j : Fin 18) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,8,8,14]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34,34,34,34,34],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34,34,34,34,34],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34,34,34,34,34,34,34,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,4,4,7]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,34,34,34,34,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 17 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 17 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 17 node0 node1

private def node3 : MidTree 4 := .midState node2

private def node4 : MidTree 4 := .midState node1

private def node5 : MidTree 4 := .ask 11 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node8 : MidTree 4 := .split 3 17 node7 node1

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .endState node0

private def node11 : MidTree 4 := .ask 10 ![.empty, node9, .empty, node10]

private def node12 : MidTree 4 := .endState node11

private def node13 : MidTree 4 := .endState node2

private def node14 : MidTree 4 := .endState node1

private def node15 : MidTree 4 := .ask 13 ![.empty, .empty, node13, node14]

private def node16 : MidTree 4 := .endState node15

private def node17 : MidTree 4 := .split 3 16 node0 node1

private def node18 : MidTree 4 := .endState node17

private def node19 : MidTree 4 := .ask 9 ![.empty, node16, node18, node14]

private def node20 : MidTree 4 := .midState node19

private def node21 : MidTree 4 := .midState node0

private def node22 : MidTree 4 := .ask 6 ![.empty, node3, node12, node21]

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .split 3 20 node0 node1

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .midState node11

private def node27 : MidTree 4 := .ask 4 ![node23, node25, node26, node10]

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .ask 7 ![.empty, node14, node28, .empty]

private def node30 : MidTree 4 := .ask 13 ![.empty, .empty, node10, .empty]

private def node31 : MidTree 4 := .endState node30

private def node32 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node31]

private def node33 : MidTree 4 := .endState node32

private def node34 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, node10]

private def node35 : MidTree 4 := .midState node34

private def node36 : MidTree 4 := .ask 4 ![.empty, node33, node35, .empty]

private def node37 : MidTree 4 := .midState node36

private def node38 : MidTree 4 := .endState node34

private def node39 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node40 : MidTree 4 := .endState node39

private def node41 : MidTree 4 := .ask 4 ![node23, node25, node38, node40]

private def node42 : MidTree 4 := .ask 4 ![.empty, node25, node35, node40]

private def node43 : MidTree 4 := .ask 4 ![.empty, node13, .empty, node10]

private def node44 : MidTree 4 := .midState node43

private def node45 : MidTree 4 := .ask 10 ![.empty, .empty, node44, node10]

private def node46 : MidTree 4 := .split 0 13 node42 node45

private def node47 : MidTree 4 := .split 1 2 node46 node46

private def node48 : MidTree 4 := .split 3 16 node39 node1

private def node49 : MidTree 4 := .split 2 14 node48 node48

private def node50 : MidTree 4 := .split 3 22 node49 node1

private def node51 : MidTree 4 := .endState node50

private def node52 : MidTree 4 := .ask 4 ![.empty, node51, node35, .empty]

private def node53 : MidTree 4 := .split 3 18 node0 node1

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 4 ![.empty, node54, .empty, node10]

private def node56 : MidTree 4 := .midState node55

private def node57 : MidTree 4 := .ask 10 ![.empty, .empty, node56, node10]

private def node58 : MidTree 4 := .split 0 13 node52 node57

private def node59 : MidTree 4 := .split 1 2 node58 node58

private def node60 : MidTree 4 := .split 3 24 node47 node59

private def node61 : MidTree 4 := .split 0 11 node41 node60

private def node62 : MidTree 4 := .ask 4 ![node23, node25, node12, node40]

private def node63 : MidTree 4 := .split 1 7 node46 node1

private def node64 : MidTree 4 := .split 1 7 node58 node1

private def node65 : MidTree 4 := .split 3 24 node63 node64

private def node66 : MidTree 4 := .split 0 11 node62 node65

private def node67 : MidTree 4 := .split 1 4 node61 node66

private def node68 : MidTree 4 := .midState node24

private def node69 : MidTree 4 := .ask 6 ![.empty, node68, node12, node21]

private def node70 : MidTree 4 := .endState node69

private def node71 : MidTree 4 := .ask 4 ![node70, node14, node38, .empty]

private def node72 : MidTree 4 := .ask 4 ![.empty, node14, node35, .empty]

private def node73 : MidTree 4 := .ask 4 ![.empty, node25, .empty, node10]

private def node74 : MidTree 4 := .midState node73

private def node75 : MidTree 4 := .ask 10 ![.empty, .empty, node74, node10]

private def node76 : MidTree 4 := .split 0 13 node72 node75

private def node77 : MidTree 4 := .split 1 2 node76 node76

private def node78 : MidTree 4 := .split 0 15 node48 node48

private def node79 : MidTree 4 := .split 0 15 node17 node17

private def node80 : MidTree 4 := .split 2 17 node78 node79

private def node81 : MidTree 4 := .split 3 22 node80 node1

private def node82 : MidTree 4 := .endState node81

private def node83 : MidTree 4 := .ask 4 ![.empty, node82, .empty, .empty]

private def node84 : MidTree 4 := .midState node83

private def node85 : MidTree 4 := .ask 10 ![.empty, .empty, node84, node10]

private def node86 : MidTree 4 := .split 0 13 node72 node85

private def node87 : MidTree 4 := .split 1 2 node86 node86

private def node88 : MidTree 4 := .split 3 31 node77 node87

private def node89 : MidTree 4 := .split 0 11 node71 node88

private def node90 : MidTree 4 := .ask 4 ![node70, node14, node12, .empty]

private def node91 : MidTree 4 := .split 1 7 node76 node1

private def node92 : MidTree 4 := .split 1 7 node86 node1

private def node93 : MidTree 4 := .split 3 31 node91 node92

private def node94 : MidTree 4 := .split 0 11 node90 node93

private def node95 : MidTree 4 := .split 1 4 node89 node94

private def node96 : MidTree 4 := .split 3 27 node67 node95

private def node97 : MidTree 4 := .endState node96

private def node98 : MidTree 4 := .ask 7 ![node37, .empty, node97, .empty]

private def node99 : MidTree 4 := .ask 4 ![.empty, node14, .empty, .empty]

private def node100 : MidTree 4 := .split 0 12 node98 node99

private def node101 : MidTree 4 := .ask 4 ![.empty, node33, .empty, .empty]

private def node102 : MidTree 4 := .midState node101

private def node103 : MidTree 4 := .ask 7 ![node102, .empty, node97, .empty]

private def node104 : MidTree 4 := .split 0 12 node103 node99

private def node105 : MidTree 4 := .split 2 20 node100 node104

private def node106 : MidTree 4 := .split 0 11 node62 node60

private def node107 : MidTree 4 := .split 1 8 node46 node1

private def node108 : MidTree 4 := .split 1 8 node58 node1

private def node109 : MidTree 4 := .split 3 24 node107 node108

private def node110 : MidTree 4 := .split 0 11 node62 node109

private def node111 : MidTree 4 := .split 1 5 node106 node110

private def node112 : MidTree 4 := .split 0 11 node90 node88

private def node113 : MidTree 4 := .split 1 8 node76 node1

private def node114 : MidTree 4 := .split 1 8 node86 node1

private def node115 : MidTree 4 := .split 3 31 node113 node114

private def node116 : MidTree 4 := .split 0 11 node90 node115

private def node117 : MidTree 4 := .split 1 5 node112 node116

private def node118 : MidTree 4 := .split 3 27 node111 node117

private def node119 : MidTree 4 := .endState node118

private def node120 : MidTree 4 := .ask 7 ![node37, .empty, node119, .empty]

private def node121 : MidTree 4 := .split 0 12 node120 node99

private def node122 : MidTree 4 := .ask 7 ![node102, .empty, node119, .empty]

private def node123 : MidTree 4 := .split 0 12 node122 node99

private def node124 : MidTree 4 := .split 2 20 node121 node123

private def node125 : MidTree 4 := .split 1 2 node105 node124

private def node126 : MidTree 4 := .split 0 13 node125 node99

private def node127 : MidTree 4 := .ask 7 ![node102, .empty, .empty, .empty]

private def node128 : MidTree 4 := .split 0 12 node127 node99

private def node129 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node130 : MidTree 4 := .split 0 12 node129 node99

private def node131 : MidTree 4 := .split 2 24 node128 node130

private def node132 : MidTree 4 := .split 1 2 node131 node131

private def node133 : MidTree 4 := .split 0 13 node132 node99

private def node134 : MidTree 4 := .split 2 22 node126 node133

private def node135 : MidTree 4 := .split 3 19 node0 node1

private def node136 : MidTree 4 := .endState node135

private def node137 : MidTree 4 := .ask 10 ![.empty, node136, .empty, node10]

private def node138 : MidTree 4 := .midState node137

private def node139 : MidTree 4 := .ask 4 ![.empty, node33, node138, .empty]

private def node140 : MidTree 4 := .midState node139

private def node141 : MidTree 4 := .split 3 24 node46 node58

private def node142 : MidTree 4 := .split 1 3 node141 node141

private def node143 : MidTree 4 := .split 0 11 node62 node142

private def node144 : MidTree 4 := .split 3 31 node76 node86

private def node145 : MidTree 4 := .split 1 3 node144 node144

private def node146 : MidTree 4 := .split 0 11 node90 node145

private def node147 : MidTree 4 := .split 3 27 node143 node146

private def node148 : MidTree 4 := .ask 4 ![.empty, node25, node26, node40]

private def node149 : MidTree 4 := .split 0 13 node148 node45

private def node150 : MidTree 4 := .split 3 18 node7 node1

private def node151 : MidTree 4 := .endState node150

private def node152 : MidTree 4 := .ask 10 ![.empty, node151, .empty, node10]

private def node153 : MidTree 4 := .midState node152

private def node154 : MidTree 4 := .ask 4 ![.empty, node51, node153, .empty]

private def node155 : MidTree 4 := .split 0 13 node154 node57

private def node156 : MidTree 4 := .split 3 24 node149 node155

private def node157 : MidTree 4 := .split 1 10 node156 node1

private def node158 : MidTree 4 := .split 0 11 node62 node157

private def node159 : MidTree 4 := .ask 10 ![.empty, node25, .empty, node10]

private def node160 : MidTree 4 := .midState node159

private def node161 : MidTree 4 := .ask 4 ![.empty, node14, node160, .empty]

private def node162 : MidTree 4 := .split 0 13 node161 node75

private def node163 : MidTree 4 := .split 0 13 node48 node48

private def node164 : MidTree 4 := .split 2 11 node163 node163

private def node165 : MidTree 4 := .split 3 22 node164 node1

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .ask 10 ![.empty, node166, .empty, node10]

private def node168 : MidTree 4 := .midState node167

private def node169 : MidTree 4 := .ask 4 ![.empty, node14, node168, .empty]

private def node170 : MidTree 4 := .split 0 13 node169 node85

private def node171 : MidTree 4 := .split 3 31 node162 node170

private def node172 : MidTree 4 := .split 1 10 node171 node1

private def node173 : MidTree 4 := .split 0 11 node90 node172

private def node174 : MidTree 4 := .split 3 27 node158 node173

private def node175 : MidTree 4 := .split 1 6 node147 node174

private def node176 : MidTree 4 := .endState node175

private def node177 : MidTree 4 := .ask 7 ![node140, .empty, node176, .empty]

private def node178 : MidTree 4 := .split 0 12 node177 node99

private def node179 : MidTree 4 := .ask 7 ![node102, .empty, node176, .empty]

private def node180 : MidTree 4 := .split 0 12 node179 node99

private def node181 : MidTree 4 := .split 2 20 node178 node180

private def node182 : MidTree 4 := .split 1 7 node147 node1

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .ask 7 ![node140, node14, node183, .empty]

private def node185 : MidTree 4 := .split 0 12 node184 node99

private def node186 : MidTree 4 := .ask 7 ![node102, node14, node183, .empty]

private def node187 : MidTree 4 := .split 0 12 node186 node99

private def node188 : MidTree 4 := .split 2 20 node185 node187

private def node189 : MidTree 4 := .split 1 6 node181 node188

private def node190 : MidTree 4 := .split 0 13 node189 node99

private def node191 : MidTree 4 := .ask 7 ![node102, node14, .empty, .empty]

private def node192 : MidTree 4 := .split 0 12 node191 node99

private def node193 : MidTree 4 := .split 2 24 node192 node130

private def node194 : MidTree 4 := .split 1 6 node131 node193

private def node195 : MidTree 4 := .split 0 13 node194 node99

private def node196 : MidTree 4 := .split 2 22 node190 node195

private def node197 : MidTree 4 := .split 1 4 node134 node196

private def node198 : MidTree 4 := .split 0 15 node197 node99

private def node199 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, .empty]

private def node200 : MidTree 4 := .split 0 13 node199 node99

private def node201 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, .empty]

private def node202 : MidTree 4 := .split 2 30 node200 node201

private def node203 : MidTree 4 := .split 1 4 node202 node202

private def node204 : MidTree 4 := .split 0 15 node203 node99

private def node205 : MidTree 4 := .split 2 26 node198 node204

private def node206 : MidTree 4 := .split 1 8 node205 node1

private def node207 : MidTree 4 := .split 0 10 node29 node206

private def node208 : MidTree 4 := .split 1 16 node207 node1

private def node209 : MidTree 4 := .endState node208

private def node210 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node209]

private def node211 : MidTree 4 := .endState node210

private def node212 : MidTree 4 := .ask 13 ![.empty, node20, node211, .empty]

private def node213 : MidTree 4 := .endState node212

private def node214 : MidTree 4 := .ask 6 ![.empty, node6, node12, node213]

private def node215 : MidTree 4 := .endState node214

private def node216 : MidTree 4 := .endState node7

private def node217 : MidTree 4 := .ask 12 ![.empty, .empty, node216, .empty]

private def node218 : MidTree 4 := .split 0 19 node217 node129

private def node219 : MidTree 4 := .endState node99

private def node220 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node219]

private def node221 : MidTree 4 := .endState node220

private def node222 : MidTree 4 := .ask 13 ![.empty, .empty, node221, .empty]

private def node223 : MidTree 4 := .midState node222

private def node224 : MidTree 4 := .ask 10 ![node223, .empty, node10, .empty]

private def node225 : MidTree 4 := .split 0 22 node30 node224

private def node226 : MidTree 4 := .split 3 14 node0 node1

private def node227 : MidTree 4 := .endState node226

private def node228 : MidTree 4 := .ask 7 ![.empty, .empty, node227, node14]

private def node229 : MidTree 4 := .midState node228

private def node230 : MidTree 4 := .ask 13 ![.empty, node229, node221, .empty]

private def node231 : MidTree 4 := .midState node230

private def node232 : MidTree 4 := .split 0 19 node2 node2

private def node233 : MidTree 4 := .split 1 17 node232 node232

private def node234 : MidTree 4 := .split 3 11 node0 node233

private def node235 : MidTree 4 := .endState node234

private def node236 : MidTree 4 := .ask 13 ![.empty, .empty, node235, .empty]

private def node237 : MidTree 4 := .midState node236

private def node238 : MidTree 4 := .ask 7 ![.empty, node237, .empty, node14]

private def node239 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, node14]

private def node240 : MidTree 4 := .midState node239

private def node241 : MidTree 4 := .ask 13 ![.empty, node240, node10, .empty]

private def node242 : MidTree 4 := .split 0 20 node238 node241

private def node243 : MidTree 4 := .split 0 19 node135 node135

private def node244 : MidTree 4 := .split 1 17 node243 node243

private def node245 : MidTree 4 := .split 3 12 node0 node244

private def node246 : MidTree 4 := .endState node245

private def node247 : MidTree 4 := .ask 13 ![.empty, .empty, node246, .empty]

private def node248 : MidTree 4 := .midState node247

private def node249 : MidTree 4 := .ask 7 ![.empty, node248, .empty, node14]

private def node250 : MidTree 4 := .split 0 20 node249 node241

private def node251 : MidTree 4 := .split 3 1 node242 node250

private def node252 : MidTree 4 := .split 2 28 node251 node251

private def node253 : MidTree 4 := .ask 7 ![.empty, .empty, node13, node14]

private def node254 : MidTree 4 := .endState node253

private def node255 : MidTree 4 := .split 1 20 node135 node135

private def node256 : MidTree 4 := .split 3 12 node0 node255

private def node257 : MidTree 4 := .midState node256

private def node258 : MidTree 4 := .ask 11 ![.empty, node254, node257, node4]

private def node259 : MidTree 4 := .endState node258

private def node260 : MidTree 4 := .split 3 15 node0 node1

private def node261 : MidTree 4 := .endState node260

private def node262 : MidTree 4 := .ask 7 ![.empty, .empty, node261, node14]

private def node263 : MidTree 4 := .endState node262

private def node264 : MidTree 4 := .ask 13 ![node259, node263, node10, .empty]

private def node265 : MidTree 4 := .split 0 21 node252 node264

private def node266 : MidTree 4 := .split 3 13 node0 node1

private def node267 : MidTree 4 := .endState node266

private def node268 : MidTree 4 := .ask 13 ![.empty, .empty, node267, node14]

private def node269 : MidTree 4 := .midState node268

private def node270 : MidTree 4 := .ask 7 ![.empty, node269, .empty, node14]

private def node271 : MidTree 4 := .split 0 20 node270 node241

private def node272 : MidTree 4 := .split 2 28 node271 node271

private def node273 : MidTree 4 := .midState node266

private def node274 : MidTree 4 := .ask 11 ![.empty, node254, node273, node4]

private def node275 : MidTree 4 := .endState node274

private def node276 : MidTree 4 := .ask 7 ![.empty, .empty, node18, node14]

private def node277 : MidTree 4 := .endState node276

private def node278 : MidTree 4 := .ask 13 ![node275, node277, node10, .empty]

private def node279 : MidTree 4 := .split 0 21 node272 node278

private def node280 : MidTree 4 := .split 3 3 node265 node279

private def node281 : MidTree 4 := .split 2 32 node251 node251

private def node282 : MidTree 4 := .endState node239

private def node283 : MidTree 4 := .ask 13 ![node259, node282, node10, .empty]

private def node284 : MidTree 4 := .split 0 21 node281 node283

private def node285 : MidTree 4 := .split 2 32 node271 node271

private def node286 : MidTree 4 := .ask 13 ![node275, node282, node10, .empty]

private def node287 : MidTree 4 := .split 0 21 node285 node286

private def node288 : MidTree 4 := .split 3 3 node284 node287

private def node289 : MidTree 4 := .split 2 30 node280 node288

private def node290 : MidTree 4 := .split 0 24 node289 node278

private def node291 : MidTree 4 := .ask 13 ![.empty, .empty, node227, node14]

private def node292 : MidTree 4 := .midState node291

private def node293 : MidTree 4 := .ask 7 ![.empty, node292, .empty, node14]

private def node294 : MidTree 4 := .split 1 20 node17 node17

private def node295 : MidTree 4 := .split 3 10 node0 node294

private def node296 : MidTree 4 := .endState node295

private def node297 : MidTree 4 := .ask 13 ![.empty, node240, node296, .empty]

private def node298 : MidTree 4 := .split 0 20 node293 node297

private def node299 : MidTree 4 := .ask 13 ![.empty, .empty, node261, node14]

private def node300 : MidTree 4 := .midState node299

private def node301 : MidTree 4 := .ask 7 ![.empty, node300, .empty, node14]

private def node302 : MidTree 4 := .split 1 20 node2 node2

private def node303 : MidTree 4 := .split 3 11 node0 node302

private def node304 : MidTree 4 := .endState node303

private def node305 : MidTree 4 := .ask 13 ![.empty, node240, node304, .empty]

private def node306 : MidTree 4 := .split 0 20 node301 node305

private def node307 : MidTree 4 := .split 3 8 node298 node306

private def node308 : MidTree 4 := .split 2 28 node307 node307

private def node309 : MidTree 4 := .midState node260

private def node310 : MidTree 4 := .ask 11 ![.empty, node254, node309, node4]

private def node311 : MidTree 4 := .endState node310

private def node312 : MidTree 4 := .ask 13 ![node311, node254, node304, .empty]

private def node313 : MidTree 4 := .split 0 21 node308 node312

private def node314 : MidTree 4 := .midState node15

private def node315 : MidTree 4 := .ask 7 ![.empty, node314, .empty, node14]

private def node316 : MidTree 4 := .ask 13 ![.empty, node240, node267, node14]

private def node317 : MidTree 4 := .split 0 20 node315 node316

private def node318 : MidTree 4 := .split 2 28 node317 node317

private def node319 : MidTree 4 := .ask 11 ![.empty, node254, node3, node4]

private def node320 : MidTree 4 := .endState node319

private def node321 : MidTree 4 := .ask 13 ![node320, node254, node267, node14]

private def node322 : MidTree 4 := .split 0 21 node318 node321

private def node323 : MidTree 4 := .split 3 10 node313 node322

private def node324 : MidTree 4 := .split 2 32 node307 node307

private def node325 : MidTree 4 := .ask 13 ![node311, node282, node304, .empty]

private def node326 : MidTree 4 := .split 0 21 node324 node325

private def node327 : MidTree 4 := .split 2 32 node317 node317

private def node328 : MidTree 4 := .ask 13 ![node320, node282, node267, node14]

private def node329 : MidTree 4 := .split 0 21 node327 node328

private def node330 : MidTree 4 := .split 3 10 node326 node329

private def node331 : MidTree 4 := .split 2 30 node323 node330

private def node332 : MidTree 4 := .split 0 24 node331 node321

private def node333 : MidTree 4 := .split 3 6 node290 node332

private def node334 : MidTree 4 := .split 2 26 node0 node333

private def node335 : MidTree 4 := .endState node334

private def node336 : MidTree 4 := .ask 10 ![node231, node335, node10, .empty]

private def node337 : MidTree 4 := .split 0 22 node30 node336

private def node338 : MidTree 4 := .split 1 12 node225 node337

private def node339 : MidTree 4 := .ask 10 ![node223, .empty, .empty, .empty]

private def node340 : MidTree 4 := .split 0 22 node30 node339

private def node341 : MidTree 4 := .ask 13 ![.empty, node240, node221, .empty]

private def node342 : MidTree 4 := .midState node341

private def node343 : MidTree 4 := .split 2 25 node0 node251

private def node344 : MidTree 4 := .split 0 21 node343 node264

private def node345 : MidTree 4 := .split 2 25 node0 node271

private def node346 : MidTree 4 := .split 0 21 node345 node278

private def node347 : MidTree 4 := .split 3 3 node344 node346

private def node348 : MidTree 4 := .split 0 24 node347 node278

private def node349 : MidTree 4 := .split 2 31 node251 node251

private def node350 : MidTree 4 := .split 0 21 node349 node264

private def node351 : MidTree 4 := .split 2 31 node271 node271

private def node352 : MidTree 4 := .split 0 21 node351 node278

private def node353 : MidTree 4 := .split 3 3 node350 node352

private def node354 : MidTree 4 := .split 0 24 node353 node278

private def node355 : MidTree 4 := .split 2 28 node348 node354

private def node356 : MidTree 4 := .split 2 25 node0 node307

private def node357 : MidTree 4 := .split 0 21 node356 node312

private def node358 : MidTree 4 := .split 2 25 node0 node317

private def node359 : MidTree 4 := .split 0 21 node358 node321

private def node360 : MidTree 4 := .split 3 10 node357 node359

private def node361 : MidTree 4 := .split 0 24 node360 node321

private def node362 : MidTree 4 := .split 2 31 node307 node307

private def node363 : MidTree 4 := .split 0 21 node362 node312

private def node364 : MidTree 4 := .split 2 31 node317 node317

private def node365 : MidTree 4 := .split 0 21 node364 node321

private def node366 : MidTree 4 := .split 3 10 node363 node365

private def node367 : MidTree 4 := .split 0 24 node366 node321

private def node368 : MidTree 4 := .split 2 28 node361 node367

private def node369 : MidTree 4 := .split 3 6 node355 node368

private def node370 : MidTree 4 := .endState node369

private def node371 : MidTree 4 := .ask 10 ![node342, node370, .empty, .empty]

private def node372 : MidTree 4 := .split 0 22 node30 node371

private def node373 : MidTree 4 := .split 1 12 node340 node372

private def node374 : MidTree 4 := .split 2 30 node338 node373

private def node375 : MidTree 4 := .split 0 19 node217 node374

private def node376 : MidTree 4 := .split 1 8 node218 node375

private def node377 : MidTree 4 := .split 2 26 node0 node376

private def node378 : MidTree 4 := .split 0 13 node217 node377

private def node379 : MidTree 4 := .split 2 18 node39 node378

private def node380 : MidTree 4 := .endState node379

private def node381 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node380]

private def node382 : MidTree 4 := .endState node381

private def node383 : MidTree 4 := .ask 9 ![.empty, node16, node13, node14]

private def node384 : MidTree 4 := .endState node383

private def node385 : MidTree 4 := .ask 7 ![node384, .empty, node13, node14]

private def node386 : MidTree 4 := .endState node385

private def node387 : MidTree 4 := .endState node159

private def node388 : MidTree 4 := .ask 6 ![.empty, node14, node387, .empty]

private def node389 : MidTree 4 := .ask 9 ![.empty, node9, .empty, node216]

private def node390 : MidTree 4 := .endState node389

private def node391 : MidTree 4 := .ask 4 ![node23, node25, node390, node40]

private def node392 : MidTree 4 := .ask 4 ![node23, node25, node35, node40]

private def node393 : MidTree 4 := .split 0 13 node392 node45

private def node394 : MidTree 4 := .split 1 2 node393 node393

private def node395 : MidTree 4 := .midState node53

private def node396 : MidTree 4 := .ask 6 ![.empty, node395, node12, node21]

private def node397 : MidTree 4 := .endState node396

private def node398 : MidTree 4 := .ask 4 ![node397, node51, node35, .empty]

private def node399 : MidTree 4 := .split 0 13 node398 node57

private def node400 : MidTree 4 := .split 1 2 node399 node399

private def node401 : MidTree 4 := .split 3 24 node394 node400

private def node402 : MidTree 4 := .split 0 10 node391 node401

private def node403 : MidTree 4 := .ask 9 ![.empty, node9, .empty, node10]

private def node404 : MidTree 4 := .endState node403

private def node405 : MidTree 4 := .ask 4 ![node23, node25, node404, node40]

private def node406 : MidTree 4 := .split 1 8 node393 node1

private def node407 : MidTree 4 := .split 1 8 node399 node1

private def node408 : MidTree 4 := .split 3 24 node406 node407

private def node409 : MidTree 4 := .split 0 10 node405 node408

private def node410 : MidTree 4 := .split 1 5 node402 node409

private def node411 : MidTree 4 := .ask 4 ![node70, node14, node390, .empty]

private def node412 : MidTree 4 := .ask 4 ![node70, node14, node35, .empty]

private def node413 : MidTree 4 := .split 0 13 node412 node75

private def node414 : MidTree 4 := .split 1 2 node413 node413

private def node415 : MidTree 4 := .split 2 8 node48 node48

private def node416 : MidTree 4 := .split 2 14 node415 node17

private def node417 : MidTree 4 := .split 3 22 node416 node1

private def node418 : MidTree 4 := .midState node417

private def node419 : MidTree 4 := .ask 6 ![.empty, node418, node12, node21]

private def node420 : MidTree 4 := .endState node419

private def node421 : MidTree 4 := .ask 4 ![node420, node14, node35, .empty]

private def node422 : MidTree 4 := .split 0 13 node421 node85

private def node423 : MidTree 4 := .split 1 2 node422 node422

private def node424 : MidTree 4 := .split 3 31 node414 node423

private def node425 : MidTree 4 := .split 0 10 node411 node424

private def node426 : MidTree 4 := .ask 4 ![node70, node14, node404, .empty]

private def node427 : MidTree 4 := .split 1 8 node413 node1

private def node428 : MidTree 4 := .split 1 8 node422 node1

private def node429 : MidTree 4 := .split 3 31 node427 node428

private def node430 : MidTree 4 := .split 0 10 node426 node429

private def node431 : MidTree 4 := .split 1 5 node425 node430

private def node432 : MidTree 4 := .split 3 27 node410 node431

private def node433 : MidTree 4 := .endState node432

private def node434 : MidTree 4 := .ask 7 ![node37, .empty, node433, .empty]

private def node435 : MidTree 4 := .split 0 12 node434 node99

private def node436 : MidTree 4 := .split 2 22 node435 node128

private def node437 : MidTree 4 := .split 3 24 node393 node399

private def node438 : MidTree 4 := .split 1 3 node437 node437

private def node439 : MidTree 4 := .split 0 10 node391 node438

private def node440 : MidTree 4 := .split 3 31 node413 node422

private def node441 : MidTree 4 := .split 1 3 node440 node440

private def node442 : MidTree 4 := .split 0 10 node411 node441

private def node443 : MidTree 4 := .split 3 27 node439 node442

private def node444 : MidTree 4 := .split 1 7 node443 node1

private def node445 : MidTree 4 := .endState node444

private def node446 : MidTree 4 := .ask 7 ![node140, node14, node445, .empty]

private def node447 : MidTree 4 := .split 0 12 node446 node99

private def node448 : MidTree 4 := .split 2 22 node447 node192

private def node449 : MidTree 4 := .split 1 4 node436 node448

private def node450 : MidTree 4 := .split 1 4 node130 node130

private def node451 : MidTree 4 := .split 2 26 node449 node450

private def node452 : MidTree 4 := .split 0 8 node388 node451

private def node453 : MidTree 4 := .split 1 8 node452 node1

private def node454 : MidTree 4 := .split 0 15 node453 node99

private def node455 : MidTree 4 := .split 1 16 node454 node1

private def node456 : MidTree 4 := .endState node455

private def node457 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node456]

private def node458 : MidTree 4 := .endState node457

private def node459 : MidTree 4 := .ask 13 ![.empty, node386, node458, .empty]

private def node460 : MidTree 4 := .endState node459

private def node461 : MidTree 4 := .ask 4 ![node215, node382, .empty, node460]

private def node462 : MidTree 4 := .ask 6 ![.empty, node3, .empty, node21]

private def node463 : MidTree 4 := .endState node462

private def node464 : MidTree 4 := .ask 10 ![node223, .empty, node216, .empty]

private def node465 : MidTree 4 := .split 0 22 node30 node464

private def node466 : MidTree 4 := .split 0 23 node289 node278

private def node467 : MidTree 4 := .split 0 23 node331 node321

private def node468 : MidTree 4 := .split 3 6 node466 node467

private def node469 : MidTree 4 := .split 2 26 node0 node468

private def node470 : MidTree 4 := .endState node469

private def node471 : MidTree 4 := .ask 10 ![node231, node470, node216, .empty]

private def node472 : MidTree 4 := .split 0 22 node30 node471

private def node473 : MidTree 4 := .split 1 12 node465 node472

private def node474 : MidTree 4 := .split 0 21 node251 node264

private def node475 : MidTree 4 := .split 2 25 node0 node474

private def node476 : MidTree 4 := .split 0 21 node271 node278

private def node477 : MidTree 4 := .split 2 25 node0 node476

private def node478 : MidTree 4 := .split 3 3 node475 node477

private def node479 : MidTree 4 := .split 0 23 node478 node278

private def node480 : MidTree 4 := .split 0 21 node251 node283

private def node481 : MidTree 4 := .split 2 31 node474 node480

private def node482 : MidTree 4 := .split 0 21 node271 node286

private def node483 : MidTree 4 := .split 2 31 node476 node482

private def node484 : MidTree 4 := .split 3 3 node481 node483

private def node485 : MidTree 4 := .split 0 23 node484 node278

private def node486 : MidTree 4 := .split 2 28 node479 node485

private def node487 : MidTree 4 := .split 0 21 node307 node312

private def node488 : MidTree 4 := .split 2 25 node0 node487

private def node489 : MidTree 4 := .split 0 21 node317 node321

private def node490 : MidTree 4 := .split 2 25 node0 node489

private def node491 : MidTree 4 := .split 3 10 node488 node490

private def node492 : MidTree 4 := .split 0 23 node491 node321

private def node493 : MidTree 4 := .split 0 21 node307 node325

private def node494 : MidTree 4 := .split 2 31 node487 node493

private def node495 : MidTree 4 := .split 0 21 node317 node328

private def node496 : MidTree 4 := .split 2 31 node489 node495

private def node497 : MidTree 4 := .split 3 10 node494 node496

private def node498 : MidTree 4 := .split 0 23 node497 node321

private def node499 : MidTree 4 := .split 2 28 node492 node498

private def node500 : MidTree 4 := .split 3 6 node486 node499

private def node501 : MidTree 4 := .endState node500

private def node502 : MidTree 4 := .ask 10 ![node342, node501, .empty, .empty]

private def node503 : MidTree 4 := .split 0 22 node30 node502

private def node504 : MidTree 4 := .split 1 12 node340 node503

private def node505 : MidTree 4 := .split 2 30 node473 node504

private def node506 : MidTree 4 := .split 0 19 node217 node505

private def node507 : MidTree 4 := .split 1 8 node218 node506

private def node508 : MidTree 4 := .split 2 26 node0 node507

private def node509 : MidTree 4 := .midState node253

private def node510 : MidTree 4 := .ask 13 ![node320, node509, node267, node14]

private def node511 : MidTree 4 := .endState node510

private def node512 : MidTree 4 := .ask 10 ![.empty, node511, node10, .empty]

private def node513 : MidTree 4 := .split 0 24 node508 node512

private def node514 : MidTree 4 := .split 2 17 node0 node513

private def node515 : MidTree 4 := .endState node514

private def node516 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node515]

private def node517 : MidTree 4 := .endState node516

private def node518 : MidTree 4 := .endState node43

private def node519 : MidTree 4 := .ask 8 ![.empty, node13, node518, node10]

private def node520 : MidTree 4 := .midState node519

private def node521 : MidTree 4 := .ask 4 ![.empty, node517, node520, .empty]

private def node522 : MidTree 4 := .endState node521

private def node523 : MidTree 4 := .ask 11 ![.empty, node254, node463, node522]

private def node524 : MidTree 4 := .endState node523

private def node525 : MidTree 4 := .split 0 12 node102 node219

private def node526 : MidTree 4 := .split 2 20 node525 node525

private def node527 : MidTree 4 := .split 1 1 node526 node526

private def node528 : MidTree 4 := .split 0 13 node527 node219

private def node529 : MidTree 4 := .endState node130

private def node530 : MidTree 4 := .split 2 24 node525 node529

private def node531 : MidTree 4 := .split 1 1 node530 node530

private def node532 : MidTree 4 := .split 0 13 node531 node219

private def node533 : MidTree 4 := .split 2 22 node528 node532

private def node534 : MidTree 4 := .split 1 5 node526 node526

private def node535 : MidTree 4 := .split 0 13 node534 node219

private def node536 : MidTree 4 := .split 1 5 node530 node530

private def node537 : MidTree 4 := .split 0 13 node536 node219

private def node538 : MidTree 4 := .split 2 22 node535 node537

private def node539 : MidTree 4 := .split 1 3 node533 node538

private def node540 : MidTree 4 := .split 0 16 node539 node219

private def node541 : MidTree 4 := .split 1 3 node202 node202

private def node542 : MidTree 4 := .split 0 16 node541 node99

private def node543 : MidTree 4 := .endState node542

private def node544 : MidTree 4 := .split 2 26 node540 node543

private def node545 : MidTree 4 := .split 1 7 node544 node14

private def node546 : MidTree 4 := .split 0 22 node545 node219

private def node547 : MidTree 4 := .split 1 15 node546 node14

private def node548 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node547]

private def node549 : MidTree 4 := .endState node548

private def node550 : MidTree 4 := .split 0 24 node473 node512

private def node551 : MidTree 4 := .ask 10 ![.empty, node511, .empty, .empty]

private def node552 : MidTree 4 := .split 0 24 node504 node551

private def node553 : MidTree 4 := .split 2 30 node550 node552

private def node554 : MidTree 4 := .ask 12 ![.empty, .empty, node10, .empty]

private def node555 : MidTree 4 := .split 0 27 node553 node554

private def node556 : MidTree 4 := .split 1 8 node129 node555

private def node557 : MidTree 4 := .split 2 26 node0 node556

private def node558 : MidTree 4 := .split 0 20 node217 node557

private def node559 : MidTree 4 := .split 2 17 node0 node558

private def node560 : MidTree 4 := .endState node559

private def node561 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node560]

private def node562 : MidTree 4 := .endState node561

private def node563 : MidTree 4 := .ask 4 ![.empty, node9, .empty, node10]

private def node564 : MidTree 4 := .endState node563

private def node565 : MidTree 4 := .ask 8 ![.empty, node9, node564, node10]

private def node566 : MidTree 4 := .endState node565

private def node567 : MidTree 4 := .ask 10 ![node566, node13, .empty, node10]

private def node568 : MidTree 4 := .endState node567

private def node569 : MidTree 4 := .ask 4 ![.empty, node562, node568, .empty]

private def node570 : MidTree 4 := .endState node569

private def node571 : MidTree 4 := .ask 13 ![node524, .empty, node549, node570]

private def node572 : MidTree 4 := .split 0 17 node461 node571

private def node573 : MidTree 4 := .split 2 17 node0 node572

private def node574 : MidTree 4 := .ask 12 ![.empty, node386, node261, node14]

private def node575 : MidTree 4 := .ask 7 ![node384, .empty, node261, node14]

private def node576 : MidTree 4 := .endState node575

private def node577 : MidTree 4 := .ask 13 ![.empty, node576, node10, .empty]

private def node578 : MidTree 4 := .midState node276

private def node579 : MidTree 4 := .ask 13 ![.empty, node578, node221, .empty]

private def node580 : MidTree 4 := .midState node579

private def node581 : MidTree 4 := .split 2 28 node242 node242

private def node582 : MidTree 4 := .split 2 28 node250 node250

private def node583 : MidTree 4 := .split 3 2 node581 node582

private def node584 : MidTree 4 := .split 0 21 node583 node264

private def node585 : MidTree 4 := .split 2 32 node242 node242

private def node586 : MidTree 4 := .split 2 32 node250 node250

private def node587 : MidTree 4 := .split 3 2 node585 node586

private def node588 : MidTree 4 := .split 0 21 node587 node283

private def node589 : MidTree 4 := .split 2 30 node584 node588

private def node590 : MidTree 4 := .split 3 6 node271 node298

private def node591 : MidTree 4 := .split 2 28 node590 node590

private def node592 : MidTree 4 := .midState node226

private def node593 : MidTree 4 := .ask 11 ![.empty, node254, node592, node4]

private def node594 : MidTree 4 := .endState node593

private def node595 : MidTree 4 := .ask 13 ![node594, node254, node296, .empty]

private def node596 : MidTree 4 := .split 0 21 node591 node595

private def node597 : MidTree 4 := .split 2 32 node590 node590

private def node598 : MidTree 4 := .ask 13 ![node594, node282, node296, .empty]

private def node599 : MidTree 4 := .split 0 21 node597 node598

private def node600 : MidTree 4 := .split 2 30 node596 node599

private def node601 : MidTree 4 := .split 3 4 node589 node600

private def node602 : MidTree 4 := .split 0 27 node17 node17

private def node603 : MidTree 4 := .split 1 20 node602 node602

private def node604 : MidTree 4 := .split 3 10 node0 node603

private def node605 : MidTree 4 := .endState node604

private def node606 : MidTree 4 := .ask 13 ![node594, node254, node605, .empty]

private def node607 : MidTree 4 := .split 0 24 node601 node606

private def node608 : MidTree 4 := .split 2 26 node0 node607

private def node609 : MidTree 4 := .ask 13 ![.empty, .empty, node18, node14]

private def node610 : MidTree 4 := .midState node609

private def node611 : MidTree 4 := .ask 7 ![.empty, node610, .empty, node14]

private def node612 : MidTree 4 := .endState node256

private def node613 : MidTree 4 := .ask 13 ![.empty, node240, node612, .empty]

private def node614 : MidTree 4 := .split 0 20 node611 node613

private def node615 : MidTree 4 := .split 2 28 node614 node614

private def node616 : MidTree 4 := .split 3 11 node615 node318

private def node617 : MidTree 4 := .split 0 21 node616 node321

private def node618 : MidTree 4 := .split 2 32 node614 node614

private def node619 : MidTree 4 := .split 3 11 node618 node327

private def node620 : MidTree 4 := .split 0 21 node619 node328

private def node621 : MidTree 4 := .split 2 30 node617 node620

private def node622 : MidTree 4 := .split 3 13 node621 node1

private def node623 : MidTree 4 := .ask 13 ![node320, node254, node261, node14]

private def node624 : MidTree 4 := .split 0 24 node622 node623

private def node625 : MidTree 4 := .split 2 26 node0 node624

private def node626 : MidTree 4 := .split 3 8 node608 node625

private def node627 : MidTree 4 := .endState node626

private def node628 : MidTree 4 := .ask 10 ![node580, node627, node10, .empty]

private def node629 : MidTree 4 := .split 0 21 node577 node628

private def node630 : MidTree 4 := .split 1 14 node17 node17

private def node631 : MidTree 4 := .split 0 20 node630 node630

private def node632 : MidTree 4 := .split 0 20 node17 node17

private def node633 : MidTree 4 := .split 1 19 node631 node632

private def node634 : MidTree 4 := .split 3 10 node0 node633

private def node635 : MidTree 4 := .endState node634

private def node636 : MidTree 4 := .ask 13 ![.empty, node386, node635, .empty]

private def node637 : MidTree 4 := .ask 13 ![.empty, node509, node221, node4]

private def node638 : MidTree 4 := .midState node637

private def node639 : MidTree 4 := .split 3 2 node581 node272

private def node640 : MidTree 4 := .split 0 21 node639 node278

private def node641 : MidTree 4 := .split 3 2 node585 node285

private def node642 : MidTree 4 := .split 0 21 node641 node286

private def node643 : MidTree 4 := .split 2 30 node640 node642

private def node644 : MidTree 4 := .split 2 28 node298 node298

private def node645 : MidTree 4 := .split 2 28 node306 node306

private def node646 : MidTree 4 := .split 3 8 node644 node645

private def node647 : MidTree 4 := .split 0 21 node646 node312

private def node648 : MidTree 4 := .split 2 32 node298 node298

private def node649 : MidTree 4 := .split 2 32 node306 node306

private def node650 : MidTree 4 := .split 3 8 node648 node649

private def node651 : MidTree 4 := .split 0 21 node650 node325

private def node652 : MidTree 4 := .split 2 30 node647 node651

private def node653 : MidTree 4 := .split 3 5 node643 node652

private def node654 : MidTree 4 := .split 0 27 node2 node2

private def node655 : MidTree 4 := .split 1 20 node654 node654

private def node656 : MidTree 4 := .split 3 11 node0 node655

private def node657 : MidTree 4 := .endState node656

private def node658 : MidTree 4 := .ask 13 ![node311, node254, node657, .empty]

private def node659 : MidTree 4 := .split 0 24 node653 node658

private def node660 : MidTree 4 := .split 2 26 node0 node659

private def node661 : MidTree 4 := .split 0 24 node17 node17

private def node662 : MidTree 4 := .split 3 13 node318 node1

private def node663 : MidTree 4 := .ask 13 ![node320, node254, node227, node14]

private def node664 : MidTree 4 := .split 0 21 node662 node663

private def node665 : MidTree 4 := .split 3 13 node327 node1

private def node666 : MidTree 4 := .ask 13 ![node320, node282, node227, node14]

private def node667 : MidTree 4 := .split 0 21 node665 node666

private def node668 : MidTree 4 := .split 2 30 node664 node667

private def node669 : MidTree 4 := .split 3 16 node668 node1

private def node670 : MidTree 4 := .ask 13 ![node320, node254, node13, node14]

private def node671 : MidTree 4 := .split 0 24 node669 node670

private def node672 : MidTree 4 := .split 2 26 node661 node671

private def node673 : MidTree 4 := .split 3 10 node660 node672

private def node674 : MidTree 4 := .endState node673

private def node675 : MidTree 4 := .split 1 14 node48 node48

private def node676 : MidTree 4 := .split 0 24 node675 node630

private def node677 : MidTree 4 := .split 1 19 node676 node661

private def node678 : MidTree 4 := .split 3 10 node0 node677

private def node679 : MidTree 4 := .endState node678

private def node680 : MidTree 4 := .ask 10 ![node638, node674, node679, node14]

private def node681 : MidTree 4 := .split 0 21 node636 node680

private def node682 : MidTree 4 := .split 3 4 node629 node681

private def node683 : MidTree 4 := .split 1 21 node682 node239

private def node684 : MidTree 4 := .split 3 16 node7 node1

private def node685 : MidTree 4 := .split 0 28 node684 node17

private def node686 : MidTree 4 := .split 1 15 node685 node685

private def node687 : MidTree 4 := .split 3 10 node0 node686

private def node688 : MidTree 4 := .split 0 28 node17 node17

private def node689 : MidTree 4 := .split 1 27 node688 node688

private def node690 : MidTree 4 := .split 3 10 node0 node689

private def node691 : MidTree 4 := .split 1 21 node687 node690

private def node692 : MidTree 4 := .endState node691

private def node693 : MidTree 4 := .ask 11 ![.empty, node254, node692, .empty]

private def node694 : MidTree 4 := .split 0 25 node683 node693

private def node695 : MidTree 4 := .split 2 26 node0 node694

private def node696 : MidTree 4 := .split 1 26 node17 node17

private def node697 : MidTree 4 := .split 0 24 node696 node696

private def node698 : MidTree 4 := .split 3 10 node0 node697

private def node699 : MidTree 4 := .endState node698

private def node700 : MidTree 4 := .ask 7 ![.empty, .empty, node699, node14]

private def node701 : MidTree 4 := .split 1 25 node695 node700

private def node702 : MidTree 4 := .ask 13 ![.empty, node386, node267, node14]

private def node703 : MidTree 4 := .split 3 13 node334 node1

private def node704 : MidTree 4 := .endState node703

private def node705 : MidTree 4 := .ask 10 ![node638, node704, node267, node14]

private def node706 : MidTree 4 := .split 0 21 node702 node705

private def node707 : MidTree 4 := .split 3 13 node706 node1

private def node708 : MidTree 4 := .split 1 21 node707 node239

private def node709 : MidTree 4 := .ask 11 ![.empty, node254, node261, node14]

private def node710 : MidTree 4 := .split 0 25 node708 node709

private def node711 : MidTree 4 := .split 2 26 node0 node710

private def node712 : MidTree 4 := .split 1 25 node711 node262

private def node713 : MidTree 4 := .split 3 8 node701 node712

private def node714 : MidTree 4 := .split 0 17 node574 node713

private def node715 : MidTree 4 := .split 2 17 node0 node714

private def node716 : MidTree 4 := .split 1 16 node573 node715

private def node717 : MidTree 4 := .ask 4 ![node23, node9, node26, node10]

private def node718 : MidTree 4 := .endState node717

private def node719 : MidTree 4 := .ask 7 ![.empty, node136, node718, node10]

private def node720 : MidTree 4 := .ask 8 ![.empty, node13, node564, node10]

private def node721 : MidTree 4 := .endState node720

private def node722 : MidTree 4 := .ask 10 ![node721, .empty, .empty, node10]

private def node723 : MidTree 4 := .ask 4 ![node23, node136, node35, node40]

private def node724 : MidTree 4 := .ask 4 ![.empty, node33, node35, node21]

private def node725 : MidTree 4 := .midState node724

private def node726 : MidTree 4 := .split 3 20 node0 node96

private def node727 : MidTree 4 := .endState node726

private def node728 : MidTree 4 := .ask 7 ![node725, .empty, node727, node10]

private def node729 : MidTree 4 := .ask 4 ![.empty, node25, node35, node10]

private def node730 : MidTree 4 := .split 0 11 node728 node729

private def node731 : MidTree 4 := .split 3 20 node0 node730

private def node732 : MidTree 4 := .split 3 20 node0 node118

private def node733 : MidTree 4 := .endState node732

private def node734 : MidTree 4 := .ask 7 ![node725, .empty, node733, node10]

private def node735 : MidTree 4 := .split 0 11 node734 node729

private def node736 : MidTree 4 := .split 3 20 node0 node735

private def node737 : MidTree 4 := .split 1 2 node731 node736

private def node738 : MidTree 4 := .split 2 13 node723 node737

private def node739 : MidTree 4 := .ask 10 ![node566, .empty, .empty, node10]

private def node740 : MidTree 4 := .endState node739

private def node741 : MidTree 4 := .ask 4 ![.empty, node136, node740, node10]

private def node742 : MidTree 4 := .split 0 13 node738 node741

private def node743 : MidTree 4 := .split 3 15 node39 node1

private def node744 : MidTree 4 := .split 2 12 node743 node743

private def node745 : MidTree 4 := .split 3 21 node744 node1

private def node746 : MidTree 4 := .endState node745

private def node747 : MidTree 4 := .ask 4 ![node23, node746, node35, .empty]

private def node748 : MidTree 4 := .ask 4 ![node23, node151, node38, node40]

private def node749 : MidTree 4 := .ask 4 ![.empty, node136, node35, node40]

private def node750 : MidTree 4 := .split 0 13 node749 node45

private def node751 : MidTree 4 := .split 1 2 node750 node750

private def node752 : MidTree 4 := .split 3 18 node7 node751

private def node753 : MidTree 4 := .split 0 11 node748 node752

private def node754 : MidTree 4 := .ask 4 ![node23, node151, node12, node40]

private def node755 : MidTree 4 := .split 1 7 node750 node1

private def node756 : MidTree 4 := .split 3 18 node7 node755

private def node757 : MidTree 4 := .split 0 11 node754 node756

private def node758 : MidTree 4 := .split 1 4 node753 node757

private def node759 : MidTree 4 := .split 3 15 node39 node758

private def node760 : MidTree 4 := .split 0 9 node743 node743

private def node761 : MidTree 4 := .split 2 14 node760 node760

private def node762 : MidTree 4 := .split 3 21 node761 node1

private def node763 : MidTree 4 := .endState node762

private def node764 : MidTree 4 := .ask 4 ![node23, node763, node38, .empty]

private def node765 : MidTree 4 := .split 2 14 node743 node743

private def node766 : MidTree 4 := .split 3 21 node765 node1

private def node767 : MidTree 4 := .endState node766

private def node768 : MidTree 4 := .ask 4 ![.empty, node767, node35, .empty]

private def node769 : MidTree 4 := .split 0 13 node768 node45

private def node770 : MidTree 4 := .split 1 2 node769 node769

private def node771 : MidTree 4 := .split 2 14 node150 node150

private def node772 : MidTree 4 := .split 3 23 node771 node1

private def node773 : MidTree 4 := .endState node772

private def node774 : MidTree 4 := .ask 4 ![.empty, node773, node35, .empty]

private def node775 : MidTree 4 := .ask 4 ![.empty, node136, .empty, node10]

private def node776 : MidTree 4 := .midState node775

private def node777 : MidTree 4 := .ask 10 ![.empty, .empty, node776, node10]

private def node778 : MidTree 4 := .split 0 13 node774 node777

private def node779 : MidTree 4 := .split 1 2 node778 node778

private def node780 : MidTree 4 := .split 3 25 node770 node779

private def node781 : MidTree 4 := .split 0 11 node764 node780

private def node782 : MidTree 4 := .ask 4 ![node23, node763, node12, .empty]

private def node783 : MidTree 4 := .split 1 7 node769 node1

private def node784 : MidTree 4 := .split 1 7 node778 node1

private def node785 : MidTree 4 := .split 3 25 node783 node784

private def node786 : MidTree 4 := .split 0 11 node782 node785

private def node787 : MidTree 4 := .split 1 4 node781 node786

private def node788 : MidTree 4 := .split 3 28 node787 node95

private def node789 : MidTree 4 := .split 3 21 node759 node788

private def node790 : MidTree 4 := .endState node789

private def node791 : MidTree 4 := .ask 7 ![node725, .empty, node790, node10]

private def node792 : MidTree 4 := .split 2 16 node743 node260

private def node793 : MidTree 4 := .split 3 21 node792 node1

private def node794 : MidTree 4 := .endState node793

private def node795 : MidTree 4 := .ask 4 ![.empty, node794, node35, .empty]

private def node796 : MidTree 4 := .split 0 11 node791 node795

private def node797 : MidTree 4 := .split 3 18 node7 node750

private def node798 : MidTree 4 := .split 1 2 node797 node797

private def node799 : MidTree 4 := .split 0 11 node754 node798

private def node800 : MidTree 4 := .split 1 8 node797 node1

private def node801 : MidTree 4 := .split 0 11 node754 node800

private def node802 : MidTree 4 := .split 1 5 node799 node801

private def node803 : MidTree 4 := .split 3 15 node39 node802

private def node804 : MidTree 4 := .split 0 11 node782 node780

private def node805 : MidTree 4 := .split 1 8 node769 node1

private def node806 : MidTree 4 := .split 1 8 node778 node1

private def node807 : MidTree 4 := .split 3 25 node805 node806

private def node808 : MidTree 4 := .split 0 11 node782 node807

private def node809 : MidTree 4 := .split 1 5 node804 node808

private def node810 : MidTree 4 := .split 1 2 node144 node144

private def node811 : MidTree 4 := .split 0 11 node90 node810

private def node812 : MidTree 4 := .split 1 8 node144 node1

private def node813 : MidTree 4 := .split 0 11 node90 node812

private def node814 : MidTree 4 := .split 1 5 node811 node813

private def node815 : MidTree 4 := .split 3 28 node809 node814

private def node816 : MidTree 4 := .split 3 21 node803 node815

private def node817 : MidTree 4 := .endState node816

private def node818 : MidTree 4 := .ask 7 ![node725, .empty, node817, node10]

private def node819 : MidTree 4 := .split 0 11 node818 node795

private def node820 : MidTree 4 := .split 1 2 node796 node819

private def node821 : MidTree 4 := .split 2 13 node747 node820

private def node822 : MidTree 4 := .split 2 14 node743 node260

private def node823 : MidTree 4 := .split 3 21 node822 node1

private def node824 : MidTree 4 := .endState node823

private def node825 : MidTree 4 := .ask 4 ![.empty, node824, node740, .empty]

private def node826 : MidTree 4 := .split 0 13 node821 node825

private def node827 : MidTree 4 := .split 3 22 node742 node826

private def node828 : MidTree 4 := .ask 4 ![.empty, node33, node26, node21]

private def node829 : MidTree 4 := .midState node828

private def node830 : MidTree 4 := .split 3 20 node0 node182

private def node831 : MidTree 4 := .endState node830

private def node832 : MidTree 4 := .ask 7 ![node829, node25, node831, node10]

private def node833 : MidTree 4 := .split 0 11 node832 node729

private def node834 : MidTree 4 := .split 3 20 node0 node833

private def node835 : MidTree 4 := .split 2 13 node723 node834

private def node836 : MidTree 4 := .ask 10 ![node566, node9, .empty, node10]

private def node837 : MidTree 4 := .endState node836

private def node838 : MidTree 4 := .ask 4 ![.empty, node136, node837, node10]

private def node839 : MidTree 4 := .split 0 13 node835 node838

private def node840 : MidTree 4 := .split 1 3 node797 node797

private def node841 : MidTree 4 := .split 0 11 node754 node840

private def node842 : MidTree 4 := .split 3 15 node39 node841

private def node843 : MidTree 4 := .split 1 7 node842 node743

private def node844 : MidTree 4 := .split 3 25 node769 node778

private def node845 : MidTree 4 := .split 1 3 node844 node844

private def node846 : MidTree 4 := .split 0 11 node782 node845

private def node847 : MidTree 4 := .split 3 28 node846 node146

private def node848 : MidTree 4 := .split 1 7 node847 node1

private def node849 : MidTree 4 := .split 3 21 node843 node848

private def node850 : MidTree 4 := .endState node849

private def node851 : MidTree 4 := .ask 7 ![node829, node794, node850, node10]

private def node852 : MidTree 4 := .split 0 11 node851 node795

private def node853 : MidTree 4 := .split 2 13 node747 node852

private def node854 : MidTree 4 := .ask 4 ![.empty, node824, node837, .empty]

private def node855 : MidTree 4 := .split 0 13 node853 node854

private def node856 : MidTree 4 := .split 3 22 node839 node855

private def node857 : MidTree 4 := .split 1 4 node827 node856

private def node858 : MidTree 4 := .midState node135

private def node859 : MidTree 4 := .ask 6 ![.empty, node858, node12, node21]

private def node860 : MidTree 4 := .endState node859

private def node861 : MidTree 4 := .split 0 12 node150 node150

private def node862 : MidTree 4 := .split 2 12 node861 node861

private def node863 : MidTree 4 := .split 3 23 node862 node1

private def node864 : MidTree 4 := .endState node863

private def node865 : MidTree 4 := .ask 4 ![node860, node864, node35, .empty]

private def node866 : MidTree 4 := .ask 4 ![node23, node136, node38, node40]

private def node867 : MidTree 4 := .split 3 21 node750 node769

private def node868 : MidTree 4 := .split 1 2 node867 node867

private def node869 : MidTree 4 := .split 0 11 node866 node868

private def node870 : MidTree 4 := .ask 4 ![node23, node136, node12, node40]

private def node871 : MidTree 4 := .split 1 7 node867 node1

private def node872 : MidTree 4 := .split 0 11 node870 node871

private def node873 : MidTree 4 := .split 1 4 node869 node872

private def node874 : MidTree 4 := .split 3 18 node7 node873

private def node875 : MidTree 4 := .split 0 9 node48 node48

private def node876 : MidTree 4 := .split 2 14 node875 node875

private def node877 : MidTree 4 := .split 3 22 node876 node1

private def node878 : MidTree 4 := .endState node877

private def node879 : MidTree 4 := .ask 4 ![node397, node878, node38, .empty]

private def node880 : MidTree 4 := .split 3 26 node59 node779

private def node881 : MidTree 4 := .split 0 11 node879 node880

private def node882 : MidTree 4 := .ask 4 ![node397, node878, node12, .empty]

private def node883 : MidTree 4 := .split 3 26 node64 node784

private def node884 : MidTree 4 := .split 0 11 node882 node883

private def node885 : MidTree 4 := .split 1 4 node881 node884

private def node886 : MidTree 4 := .midState node823

private def node887 : MidTree 4 := .ask 6 ![.empty, node886, node12, node21]

private def node888 : MidTree 4 := .endState node887

private def node889 : MidTree 4 := .ask 4 ![node888, node14, node38, .empty]

private def node890 : MidTree 4 := .split 0 15 node743 node743

private def node891 : MidTree 4 := .split 0 15 node260 node260

private def node892 : MidTree 4 := .split 2 17 node890 node891

private def node893 : MidTree 4 := .split 3 21 node892 node1

private def node894 : MidTree 4 := .endState node893

private def node895 : MidTree 4 := .ask 4 ![.empty, node894, .empty, .empty]

private def node896 : MidTree 4 := .midState node895

private def node897 : MidTree 4 := .ask 10 ![.empty, .empty, node896, node10]

private def node898 : MidTree 4 := .split 0 13 node72 node897

private def node899 : MidTree 4 := .split 3 32 node898 node86

private def node900 : MidTree 4 := .split 1 2 node899 node899

private def node901 : MidTree 4 := .split 0 11 node889 node900

private def node902 : MidTree 4 := .endState node152

private def node903 : MidTree 4 := .ask 4 ![node888, node14, node902, .empty]

private def node904 : MidTree 4 := .split 1 7 node899 node1

private def node905 : MidTree 4 := .split 0 11 node903 node904

private def node906 : MidTree 4 := .split 1 4 node901 node905

private def node907 : MidTree 4 := .split 3 29 node885 node906

private def node908 : MidTree 4 := .split 3 23 node874 node907

private def node909 : MidTree 4 := .endState node908

private def node910 : MidTree 4 := .ask 7 ![node725, .empty, node909, node10]

private def node911 : MidTree 4 := .split 2 16 node150 node53

private def node912 : MidTree 4 := .split 3 23 node911 node1

private def node913 : MidTree 4 := .endState node912

private def node914 : MidTree 4 := .ask 4 ![.empty, node913, node35, .empty]

private def node915 : MidTree 4 := .split 0 11 node910 node914

private def node916 : MidTree 4 := .split 0 11 node870 node868

private def node917 : MidTree 4 := .split 3 18 node7 node916

private def node918 : MidTree 4 := .split 1 8 node867 node1

private def node919 : MidTree 4 := .split 0 11 node870 node918

private def node920 : MidTree 4 := .split 3 18 node7 node919

private def node921 : MidTree 4 := .split 1 5 node917 node920

private def node922 : MidTree 4 := .split 3 26 node58 node778

private def node923 : MidTree 4 := .split 1 2 node922 node922

private def node924 : MidTree 4 := .split 0 11 node882 node923

private def node925 : MidTree 4 := .split 0 11 node903 node900

private def node926 : MidTree 4 := .split 3 29 node924 node925

private def node927 : MidTree 4 := .split 1 8 node922 node1

private def node928 : MidTree 4 := .split 0 11 node882 node927

private def node929 : MidTree 4 := .split 1 8 node899 node1

private def node930 : MidTree 4 := .split 0 11 node903 node929

private def node931 : MidTree 4 := .split 3 29 node928 node930

private def node932 : MidTree 4 := .split 1 5 node926 node931

private def node933 : MidTree 4 := .split 3 23 node921 node932

private def node934 : MidTree 4 := .endState node933

private def node935 : MidTree 4 := .ask 7 ![node725, .empty, node934, node10]

private def node936 : MidTree 4 := .split 0 11 node935 node914

private def node937 : MidTree 4 := .split 1 2 node915 node936

private def node938 : MidTree 4 := .split 3 19 node0 node46

private def node939 : MidTree 4 := .split 1 2 node938 node938

private def node940 : MidTree 4 := .split 3 21 node939 node770

private def node941 : MidTree 4 := .split 0 11 node748 node940

private def node942 : MidTree 4 := .split 1 7 node938 node1

private def node943 : MidTree 4 := .split 3 21 node942 node783

private def node944 : MidTree 4 := .split 0 11 node754 node943

private def node945 : MidTree 4 := .split 1 4 node941 node944

private def node946 : MidTree 4 := .split 0 9 node150 node150

private def node947 : MidTree 4 := .split 2 14 node946 node946

private def node948 : MidTree 4 := .split 3 23 node947 node1

private def node949 : MidTree 4 := .endState node948

private def node950 : MidTree 4 := .ask 4 ![node860, node949, node38, .empty]

private def node951 : MidTree 4 := .split 3 28 node778 node76

private def node952 : MidTree 4 := .split 1 2 node951 node951

private def node953 : MidTree 4 := .split 1 2 node898 node898

private def node954 : MidTree 4 := .split 3 30 node952 node953

private def node955 : MidTree 4 := .split 0 11 node950 node954

private def node956 : MidTree 4 := .ask 4 ![node860, node949, node12, .empty]

private def node957 : MidTree 4 := .split 1 7 node951 node1

private def node958 : MidTree 4 := .split 1 7 node898 node1

private def node959 : MidTree 4 := .split 3 30 node957 node958

private def node960 : MidTree 4 := .split 0 11 node956 node959

private def node961 : MidTree 4 := .split 1 4 node955 node960

private def node962 : MidTree 4 := .split 3 25 node945 node961

private def node963 : MidTree 4 := .endState node962

private def node964 : MidTree 4 := .ask 7 ![node37, .empty, node963, .empty]

private def node965 : MidTree 4 := .split 0 11 node964 node72

private def node966 : MidTree 4 := .split 0 11 node754 node940

private def node967 : MidTree 4 := .split 1 8 node938 node1

private def node968 : MidTree 4 := .split 3 21 node967 node805

private def node969 : MidTree 4 := .split 0 11 node754 node968

private def node970 : MidTree 4 := .split 1 5 node966 node969

private def node971 : MidTree 4 := .split 0 11 node956 node954

private def node972 : MidTree 4 := .split 1 8 node951 node1

private def node973 : MidTree 4 := .split 1 8 node898 node1

private def node974 : MidTree 4 := .split 3 30 node972 node973

private def node975 : MidTree 4 := .split 0 11 node956 node974

private def node976 : MidTree 4 := .split 1 5 node971 node975

private def node977 : MidTree 4 := .split 3 25 node970 node976

private def node978 : MidTree 4 := .endState node977

private def node979 : MidTree 4 := .ask 7 ![node37, .empty, node978, .empty]

private def node980 : MidTree 4 := .split 0 11 node979 node72

private def node981 : MidTree 4 := .split 1 2 node965 node980

private def node982 : MidTree 4 := .split 3 30 node937 node981

private def node983 : MidTree 4 := .split 2 13 node865 node982

private def node984 : MidTree 4 := .split 0 16 node150 node150

private def node985 : MidTree 4 := .split 2 8 node984 node984

private def node986 : MidTree 4 := .split 3 23 node985 node1

private def node987 : MidTree 4 := .split 2 20 node150 node53

private def node988 : MidTree 4 := .split 0 16 node987 node987

private def node989 : MidTree 4 := .split 3 23 node988 node1

private def node990 : MidTree 4 := .split 2 14 node986 node989

private def node991 : MidTree 4 := .endState node990

private def node992 : MidTree 4 := .ask 4 ![.empty, node991, node740, .empty]

private def node993 : MidTree 4 := .split 0 13 node983 node992

private def node994 : MidTree 4 := .split 1 3 node867 node867

private def node995 : MidTree 4 := .split 0 11 node870 node994

private def node996 : MidTree 4 := .split 3 18 node7 node995

private def node997 : MidTree 4 := .split 1 7 node996 node150

private def node998 : MidTree 4 := .split 1 3 node922 node922

private def node999 : MidTree 4 := .split 0 11 node882 node998

private def node1000 : MidTree 4 := .split 1 3 node899 node899

private def node1001 : MidTree 4 := .split 0 11 node903 node1000

private def node1002 : MidTree 4 := .split 3 29 node999 node1001

private def node1003 : MidTree 4 := .split 1 7 node1002 node1

private def node1004 : MidTree 4 := .split 3 23 node997 node1003

private def node1005 : MidTree 4 := .endState node1004

private def node1006 : MidTree 4 := .ask 7 ![node829, node913, node1005, node10]

private def node1007 : MidTree 4 := .split 0 11 node1006 node914

private def node1008 : MidTree 4 := .ask 4 ![.empty, node33, node26, .empty]

private def node1009 : MidTree 4 := .midState node1008

private def node1010 : MidTree 4 := .split 1 3 node938 node938

private def node1011 : MidTree 4 := .split 1 3 node769 node769

private def node1012 : MidTree 4 := .split 3 21 node1010 node1011

private def node1013 : MidTree 4 := .split 0 11 node754 node1012

private def node1014 : MidTree 4 := .split 1 7 node1013 node1

private def node1015 : MidTree 4 := .split 1 3 node951 node951

private def node1016 : MidTree 4 := .split 1 3 node898 node898

private def node1017 : MidTree 4 := .split 3 30 node1015 node1016

private def node1018 : MidTree 4 := .split 0 11 node956 node1017

private def node1019 : MidTree 4 := .split 1 7 node1018 node1

private def node1020 : MidTree 4 := .split 3 25 node1014 node1019

private def node1021 : MidTree 4 := .endState node1020

private def node1022 : MidTree 4 := .ask 7 ![node1009, node14, node1021, .empty]

private def node1023 : MidTree 4 := .split 0 11 node1022 node72

private def node1024 : MidTree 4 := .split 3 30 node1007 node1023

private def node1025 : MidTree 4 := .split 2 13 node865 node1024

private def node1026 : MidTree 4 := .ask 4 ![.empty, node991, node837, .empty]

private def node1027 : MidTree 4 := .split 0 13 node1025 node1026

private def node1028 : MidTree 4 := .split 1 4 node993 node1027

private def node1029 : MidTree 4 := .split 3 26 node857 node1028

private def node1030 : MidTree 4 := .split 2 9 node722 node1029

private def node1031 : MidTree 4 := .split 1 8 node1030 node1

private def node1032 : MidTree 4 := .split 0 9 node719 node1031

private def node1033 : MidTree 4 := .ask 4 ![.empty, node136, node568, node10]

private def node1034 : MidTree 4 := .split 0 17 node1032 node1033

private def node1035 : MidTree 4 := .split 2 17 node1034 node572

private def node1036 : MidTree 4 := .split 1 16 node1035 node1

private def node1037 : MidTree 4 := .split 3 17 node716 node1036

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 17 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 17)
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
private theorem piece0 : checked node0 9 none ![(1,33),(0,16),(1,17),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node6 7 (some (0,![(7,9),(0,27),(7,34),(0,34)])) ![(5,11),(12,12),(3,34),(0,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node12 7 (some (0,![(7,9),(0,27),(7,34),(0,34)])) ![(5,11),(0,31),(12,12),(0,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node20 6 (some (0,![(3,13),(0,33),(1,34),(5,19)])) ![(1,15),(26,26),(1,34),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node29 5 none ![(1,10),(0,16),(19,33),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node37 4 (some (0,![(9,13),(0,5),(15,23),(27,34)])) ![(14,14),(0,9),(11,27),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node41 4 none ![(7,11),(0,4),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node47 4 none ![(12,15),(0,4),(14,14),(21,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node59 4 none ![(12,15),(0,4),(14,14),(25,27)] := by decide

private theorem piece9 : checked node60 4 none ![(12,15),(0,4),(14,14),(21,27)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

private theorem piece10 : checked node61 4 none ![(7,15),(0,4),(14,14),(21,27)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece11 : checked node66 4 none ![(7,15),(5,9),(14,14),(21,27)] := by decide

private theorem piece12 : checked node67 4 none ![(7,15),(0,9),(14,14),(21,27)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node71 4 none ![(7,11),(0,4),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node77 4 none ![(12,15),(0,4),(14,14),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node87 4 none ![(12,15),(0,4),(14,14),(32,34)] := by decide

private theorem piece16 : checked node88 4 none ![(12,15),(0,4),(14,14),(28,34)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

private theorem piece17 : checked node89 4 none ![(7,15),(0,4),(14,14),(28,34)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece18 : checked node94 4 none ![(7,15),(5,9),(14,14),(28,34)] := by decide

private theorem piece19 : checked node95 4 none ![(7,15),(0,9),(14,14),(28,34)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node96 4 none ![(7,15),(0,9),(14,14),(21,34)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node97 4 (some (0,![(9,13),(0,5),(15,23),(27,34)])) ![(7,15),(0,9),(14,14),(21,34)] := endPiece (transfer piece20 (by decide) (by decide))

private theorem piece22 : checked node98 5 none ![(11,12),(0,2),(19,20),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece5 (by decide) (by decide)
  · trivial
  · exact transfer piece21 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece23 : checked node99 5 none ![(13,13),(0,2),(19,20),(34,34)] := by decide

private theorem piece24 : checked node100 5 none ![(11,13),(0,2),(19,20),(34,34)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece23 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece25 : checked node102 4 (some (0,![(9,13),(0,5),(17,25),(27,34)])) ![(14,14),(0,9),(13,29),(21,34)] := by decide

private theorem piece26 : checked node97 4 (some (0,![(9,13),(0,5),(17,25),(27,34)])) ![(7,15),(0,9),(14,14),(21,34)] := endPiece (transfer piece20 (by decide) (by decide))

private theorem piece27 : checked node103 5 none ![(11,12),(0,2),(21,22),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece25 (by decide) (by decide)
  · trivial
  · exact transfer piece26 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece28 : checked node99 5 none ![(13,13),(0,2),(21,22),(34,34)] := by decide

private theorem piece29 : checked node104 5 none ![(11,13),(0,2),(21,22),(34,34)] := splitPiece (transfer piece27 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

private theorem piece30 : checked node105 5 none ![(11,13),(0,2),(19,22),(34,34)] := splitPiece (transfer piece24 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node37 4 (some (0,![(9,13),(0,7),(15,23),(27,34)])) ![(14,14),(0,11),(11,27),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece32 : checked node62 4 none ![(7,11),(0,5),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece33 : checked node47 4 none ![(12,15),(0,5),(14,14),(21,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece34 : checked node59 4 none ![(12,15),(0,5),(14,14),(25,27)] := by decide

private theorem piece35 : checked node60 4 none ![(12,15),(0,5),(14,14),(21,27)] := splitPiece (transfer piece33 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

private theorem piece36 : checked node106 4 none ![(7,15),(0,5),(14,14),(21,27)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece37 : checked node110 4 none ![(7,15),(6,11),(14,14),(21,27)] := by decide

private theorem piece38 : checked node111 4 none ![(7,15),(0,11),(14,14),(21,27)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece39 : checked node90 4 none ![(7,11),(0,5),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece40 : checked node77 4 none ![(12,15),(0,5),(14,14),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece41 : checked node87 4 none ![(12,15),(0,5),(14,14),(32,34)] := by decide

private theorem piece42 : checked node88 4 none ![(12,15),(0,5),(14,14),(28,34)] := splitPiece (transfer piece40 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

private theorem piece43 : checked node112 4 none ![(7,15),(0,5),(14,14),(28,34)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece44 : checked node116 4 none ![(7,15),(6,11),(14,14),(28,34)] := by decide

private theorem piece45 : checked node117 4 none ![(7,15),(0,11),(14,14),(28,34)] := splitPiece (transfer piece43 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

private theorem piece46 : checked node118 4 none ![(7,15),(0,11),(14,14),(21,34)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece45 (by decide) (by decide))

private theorem piece47 : checked node119 4 (some (0,![(9,13),(0,7),(15,23),(27,34)])) ![(7,15),(0,11),(14,14),(21,34)] := endPiece (transfer piece46 (by decide) (by decide))

private theorem piece48 : checked node120 5 none ![(11,12),(3,4),(19,20),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece31 (by decide) (by decide)
  · trivial
  · exact transfer piece47 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece49 : checked node99 5 none ![(13,13),(3,4),(19,20),(34,34)] := by decide

private theorem piece50 : checked node121 5 none ![(11,13),(3,4),(19,20),(34,34)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece49 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece51 : checked node102 4 (some (0,![(9,13),(0,7),(17,25),(27,34)])) ![(14,14),(0,11),(13,29),(21,34)] := by decide

private theorem piece52 : checked node119 4 (some (0,![(9,13),(0,7),(17,25),(27,34)])) ![(7,15),(0,11),(14,14),(21,34)] := endPiece (transfer piece46 (by decide) (by decide))

private theorem piece53 : checked node122 5 none ![(11,12),(3,4),(21,22),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece51 (by decide) (by decide)
  · trivial
  · exact transfer piece52 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece54 : checked node99 5 none ![(13,13),(3,4),(21,22),(34,34)] := by decide

private theorem piece55 : checked node123 5 none ![(11,13),(3,4),(21,22),(34,34)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node124 5 none ![(11,13),(3,4),(19,22),(34,34)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

private theorem piece57 : checked node125 5 none ![(11,13),(0,4),(19,22),(34,34)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node99 5 none ![(14,15),(0,4),(19,22),(34,34)] := by decide

private theorem piece59 : checked node126 5 none ![(11,15),(0,4),(19,22),(34,34)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece60 : checked node133 5 none ![(11,15),(0,4),(23,26),(34,34)] := by decide

private theorem piece61 : checked node134 5 none ![(11,15),(0,4),(19,26),(34,34)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece60 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece62 : checked node140 4 (some (0,![(9,13),(1,9),(15,23),(27,34)])) ![(14,14),(0,13),(11,27),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node62 4 none ![(7,11),(0,6),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece64 : checked node141 4 none ![(12,15),(0,3),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece65 : checked node141 4 none ![(12,15),(4,6),(14,14),(21,27)] := by decide

private theorem piece66 : checked node142 4 none ![(12,15),(0,6),(14,14),(21,27)] := splitPiece (transfer piece64 (by decide) (by decide)) (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node143 4 none ![(7,15),(0,6),(14,14),(21,27)] := splitPiece (transfer piece63 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece68 : checked node90 4 none ![(7,11),(0,6),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece69 : checked node144 4 none ![(12,15),(0,3),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece70 : checked node144 4 none ![(12,15),(4,6),(14,14),(28,34)] := by decide

private theorem piece71 : checked node145 4 none ![(12,15),(0,6),(14,14),(28,34)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece70 (by decide) (by decide))

private theorem piece72 : checked node146 4 none ![(7,15),(0,6),(14,14),(28,34)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node147 4 none ![(7,15),(0,6),(14,14),(21,34)] := splitPiece (transfer piece67 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece74 : checked node158 4 none ![(7,15),(7,13),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece75 : checked node90 4 none ![(7,11),(7,13),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece76 : checked node172 4 none ![(12,15),(7,13),(14,14),(28,34)] := by decide

private theorem piece77 : checked node173 4 none ![(7,15),(7,13),(14,14),(28,34)] := splitPiece (transfer piece75 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

private theorem piece78 : checked node174 4 none ![(7,15),(7,13),(14,14),(21,34)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

private theorem piece79 : checked node175 4 none ![(7,15),(0,13),(14,14),(21,34)] := splitPiece (transfer piece73 (by decide) (by decide)) (transfer piece78 (by decide) (by decide))

private theorem piece80 : checked node176 4 (some (0,![(9,13),(1,9),(15,23),(27,34)])) ![(7,15),(0,13),(14,14),(21,34)] := endPiece (transfer piece79 (by decide) (by decide))

private theorem piece81 : checked node177 5 none ![(11,12),(5,6),(19,20),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece62 (by decide) (by decide)
  · trivial
  · exact transfer piece80 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece82 : checked node99 5 none ![(13,13),(5,6),(19,20),(34,34)] := by decide

private theorem piece83 : checked node178 5 none ![(11,13),(5,6),(19,20),(34,34)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece84 : checked node102 4 (some (0,![(9,13),(1,9),(17,25),(27,34)])) ![(14,14),(0,13),(13,29),(21,34)] := by decide

private theorem piece85 : checked node176 4 (some (0,![(9,13),(1,9),(17,25),(27,34)])) ![(7,15),(0,13),(14,14),(21,34)] := endPiece (transfer piece79 (by decide) (by decide))

private theorem piece86 : checked node179 5 none ![(11,12),(5,6),(21,22),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece84 (by decide) (by decide)
  · trivial
  · exact transfer piece85 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece87 : checked node99 5 none ![(13,13),(5,6),(21,22),(34,34)] := by decide

private theorem piece88 : checked node180 5 none ![(11,13),(5,6),(21,22),(34,34)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

private theorem piece89 : checked node181 5 none ![(11,13),(5,6),(19,22),(34,34)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece90 : checked node140 4 (some (0,![(9,13),(3,11),(15,23),(27,34)])) ![(14,14),(0,15),(11,27),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece91 : checked node14 4 (some (0,![(9,13),(3,11),(15,23),(27,34)])) ![(7,15),(14,14),(11,27),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece92 : checked node62 4 none ![(7,11),(0,7),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece93 : checked node141 4 none ![(12,15),(4,7),(14,14),(21,27)] := by decide

private theorem piece94 : checked node142 4 none ![(12,15),(0,7),(14,14),(21,27)] := splitPiece (transfer piece64 (by decide) (by decide)) (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node143 4 none ![(7,15),(0,7),(14,14),(21,27)] := splitPiece (transfer piece92 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece96 : checked node90 4 none ![(7,11),(0,7),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece97 : checked node144 4 none ![(12,15),(4,7),(14,14),(28,34)] := by decide

private theorem piece98 : checked node145 4 none ![(12,15),(0,7),(14,14),(28,34)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node146 4 none ![(7,15),(0,7),(14,14),(28,34)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

private theorem piece100 : checked node147 4 none ![(7,15),(0,7),(14,14),(21,34)] := splitPiece (transfer piece95 (by decide) (by decide)) (transfer piece99 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece101 : checked node1 4 none ![(7,15),(8,15),(14,14),(21,34)] := by decide

private theorem piece102 : checked node182 4 none ![(7,15),(0,15),(14,14),(21,34)] := splitPiece (transfer piece100 (by decide) (by decide)) (transfer piece101 (by decide) (by decide))

private theorem piece103 : checked node183 4 (some (0,![(9,13),(3,11),(15,23),(27,34)])) ![(7,15),(0,15),(14,14),(21,34)] := endPiece (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node184 5 none ![(11,12),(7,8),(19,20),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece90 (by decide) (by decide)
  · exact transfer piece91 (by decide) (by decide)
  · exact transfer piece103 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece105 : checked node99 5 none ![(13,13),(7,8),(19,20),(34,34)] := by decide

private theorem piece106 : checked node185 5 none ![(11,13),(7,8),(19,20),(34,34)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece105 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece107 : checked node102 4 (some (0,![(9,13),(3,11),(17,25),(27,34)])) ![(14,14),(0,15),(13,29),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece108 : checked node14 4 (some (0,![(9,13),(3,11),(17,25),(27,34)])) ![(7,15),(14,14),(13,29),(21,34)] := by decide

private theorem piece109 : checked node183 4 (some (0,![(9,13),(3,11),(17,25),(27,34)])) ![(7,15),(0,15),(14,14),(21,34)] := endPiece (transfer piece102 (by decide) (by decide))

private theorem piece110 : checked node186 5 none ![(11,12),(7,8),(21,22),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece107 (by decide) (by decide)
  · exact transfer piece108 (by decide) (by decide)
  · exact transfer piece109 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece111 : checked node99 5 none ![(13,13),(7,8),(21,22),(34,34)] := by decide

private theorem piece112 : checked node187 5 none ![(11,13),(7,8),(21,22),(34,34)] := splitPiece (transfer piece110 (by decide) (by decide)) (transfer piece111 (by decide) (by decide))

private theorem piece113 : checked node188 5 none ![(11,13),(7,8),(19,22),(34,34)] := splitPiece (transfer piece106 (by decide) (by decide)) (transfer piece112 (by decide) (by decide))

private theorem piece114 : checked node189 5 none ![(11,13),(5,8),(19,22),(34,34)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece115 : checked node99 5 none ![(14,15),(5,8),(19,22),(34,34)] := by decide

private theorem piece116 : checked node190 5 none ![(11,15),(5,8),(19,22),(34,34)] := splitPiece (transfer piece114 (by decide) (by decide)) (transfer piece115 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece117 : checked node195 5 none ![(11,15),(5,8),(23,26),(34,34)] := by decide

private theorem piece118 : checked node196 5 none ![(11,15),(5,8),(19,26),(34,34)] := splitPiece (transfer piece116 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

private theorem piece119 : checked node197 5 none ![(11,15),(0,8),(19,26),(34,34)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece118 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece120 : checked node99 5 none ![(16,19),(0,8),(19,26),(34,34)] := by decide

private theorem piece121 : checked node198 5 none ![(11,19),(0,8),(19,26),(34,34)] := splitPiece (transfer piece119 (by decide) (by decide)) (transfer piece120 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece122 : checked node204 5 none ![(11,19),(0,8),(27,33),(34,34)] := by decide

private theorem piece123 : checked node205 5 none ![(11,19),(0,8),(19,33),(34,34)] := splitPiece (transfer piece121 (by decide) (by decide)) (transfer piece122 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece124 : checked node1 5 none ![(11,19),(9,16),(19,33),(34,34)] := by decide

private theorem piece125 : checked node206 5 none ![(11,19),(0,16),(19,33),(34,34)] := splitPiece (transfer piece123 (by decide) (by decide)) (transfer piece124 (by decide) (by decide))

private theorem piece126 : checked node207 5 none ![(1,19),(0,16),(19,33),(34,34)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece125 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece127 : checked node1 5 none ![(1,19),(17,33),(19,33),(34,34)] := by decide

private theorem piece128 : checked node208 5 none ![(1,19),(0,33),(19,33),(34,34)] := splitPiece (transfer piece126 (by decide) (by decide)) (transfer piece127 (by decide) (by decide))

private theorem piece129 : checked node209 5 (some (0,![(1,17),(0,33),(23,29),(0,33)])) ![(1,19),(0,33),(19,33),(34,34)] := endPiece (transfer piece128 (by decide) (by decide))

private theorem piece130 : checked node210 6 none ![(1,15),(0,33),(26,26),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece129 (by decide) (by decide)

private theorem piece131 : checked node211 6 (some (0,![(3,13),(0,33),(1,34),(5,19)])) ![(1,15),(0,33),(26,26),(0,25)] := endPiece (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node212 7 none ![(5,11),(0,31),(3,34),(12,12)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece131 (by decide) (by decide)
  · trivial

private theorem piece133 : checked node213 7 (some (0,![(7,9),(0,27),(7,34),(0,34)])) ![(5,11),(0,31),(3,34),(12,12)] := endPiece (transfer piece132 (by decide) (by decide))

private theorem piece134 : checked node214 8 none ![(8,8),(0,23),(11,34),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece133 (by decide) (by decide)

private theorem piece135 : checked node215 8 (some (0,![(1,19),(0,19),(15,34),(0,25)])) ![(8,8),(0,23),(11,34),(0,31)] := endPiece (transfer piece134 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece136 : checked node39 7 none ![(1,25),(1,15),(3,18),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece137 : checked node217 7 none ![(1,13),(1,15),(19,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece138 : checked node0 7 none ![(14,25),(1,15),(19,26),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece139 : checked node218 7 none ![(14,25),(1,8),(27,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece140 : checked node217 7 none ![(14,19),(9,15),(27,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece141 : checked node225 7 none ![(20,25),(9,12),(27,30),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node30 7 none ![(20,22),(13,15),(27,30),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece143 : checked node231 6 (some (0,![(21,27),(9,19),(23,33),(0,7)])) ![(20,20),(5,23),(19,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece144 : checked node0 6 none ![(19,29),(20,20),(19,26),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece145 : checked node251 6 none ![(19,21),(20,20),(27,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece146 : checked node251 6 none ![(19,21),(20,20),(29,30),(0,3)] := by decide

private theorem piece147 : checked node252 6 none ![(19,21),(20,20),(27,30),(0,3)] := splitPiece (transfer piece145 (by decide) (by decide)) (transfer piece146 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece148 : checked node264 6 none ![(22,24),(20,20),(27,30),(0,3)] := by decide

private theorem piece149 : checked node265 6 none ![(19,24),(20,20),(27,30),(0,3)] := splitPiece (transfer piece147 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece150 : checked node279 6 none ![(19,24),(20,20),(27,30),(4,6)] := by decide

private theorem piece151 : checked node280 6 none ![(19,24),(20,20),(27,30),(0,6)] := splitPiece (transfer piece149 (by decide) (by decide)) (transfer piece150 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece152 : checked node251 6 none ![(19,21),(20,20),(31,32),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece153 : checked node251 6 none ![(19,21),(20,20),(33,34),(0,3)] := by decide

private theorem piece154 : checked node281 6 none ![(19,21),(20,20),(31,34),(0,3)] := splitPiece (transfer piece152 (by decide) (by decide)) (transfer piece153 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece155 : checked node283 6 none ![(22,24),(20,20),(31,34),(0,3)] := by decide

private theorem piece156 : checked node284 6 none ![(19,24),(20,20),(31,34),(0,3)] := splitPiece (transfer piece154 (by decide) (by decide)) (transfer piece155 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece157 : checked node287 6 none ![(19,24),(20,20),(31,34),(4,6)] := by decide

private theorem piece158 : checked node288 6 none ![(19,24),(20,20),(31,34),(0,6)] := splitPiece (transfer piece156 (by decide) (by decide)) (transfer piece157 (by decide) (by decide))

private theorem piece159 : checked node289 6 none ![(19,24),(20,20),(27,34),(0,6)] := splitPiece (transfer piece151 (by decide) (by decide)) (transfer piece158 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece160 : checked node278 6 none ![(25,29),(20,20),(27,34),(0,6)] := by decide

private theorem piece161 : checked node290 6 none ![(19,29),(20,20),(27,34),(0,6)] := splitPiece (transfer piece159 (by decide) (by decide)) (transfer piece160 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece162 : checked node307 6 none ![(19,21),(20,20),(27,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece163 : checked node307 6 none ![(19,21),(20,20),(29,30),(7,10)] := by decide

private theorem piece164 : checked node308 6 none ![(19,21),(20,20),(27,30),(7,10)] := splitPiece (transfer piece162 (by decide) (by decide)) (transfer piece163 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece165 : checked node312 6 none ![(22,24),(20,20),(27,30),(7,10)] := by decide

private theorem piece166 : checked node313 6 none ![(19,24),(20,20),(27,30),(7,10)] := splitPiece (transfer piece164 (by decide) (by decide)) (transfer piece165 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece167 : checked node322 6 none ![(19,24),(20,20),(27,30),(11,13)] := by decide

private theorem piece168 : checked node323 6 none ![(19,24),(20,20),(27,30),(7,13)] := splitPiece (transfer piece166 (by decide) (by decide)) (transfer piece167 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece169 : checked node307 6 none ![(19,21),(20,20),(31,32),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece170 : checked node307 6 none ![(19,21),(20,20),(33,34),(7,10)] := by decide

private theorem piece171 : checked node324 6 none ![(19,21),(20,20),(31,34),(7,10)] := splitPiece (transfer piece169 (by decide) (by decide)) (transfer piece170 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece172 : checked node325 6 none ![(22,24),(20,20),(31,34),(7,10)] := by decide

private theorem piece173 : checked node326 6 none ![(19,24),(20,20),(31,34),(7,10)] := splitPiece (transfer piece171 (by decide) (by decide)) (transfer piece172 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece174 : checked node329 6 none ![(19,24),(20,20),(31,34),(11,13)] := by decide

private theorem piece175 : checked node330 6 none ![(19,24),(20,20),(31,34),(7,13)] := splitPiece (transfer piece173 (by decide) (by decide)) (transfer piece174 (by decide) (by decide))

private theorem piece176 : checked node331 6 none ![(19,24),(20,20),(27,34),(7,13)] := splitPiece (transfer piece168 (by decide) (by decide)) (transfer piece175 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece177 : checked node321 6 none ![(25,29),(20,20),(27,34),(7,13)] := by decide

private theorem piece178 : checked node332 6 none ![(19,29),(20,20),(27,34),(7,13)] := splitPiece (transfer piece176 (by decide) (by decide)) (transfer piece177 (by decide) (by decide))

private theorem piece179 : checked node333 6 none ![(19,29),(20,20),(27,34),(0,13)] := splitPiece (transfer piece161 (by decide) (by decide)) (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node334 6 none ![(19,29),(20,20),(19,34),(0,13)] := splitPiece (transfer piece144 (by decide) (by decide)) (transfer piece179 (by decide) (by decide))

private theorem piece181 : checked node335 6 (some (0,![(21,27),(9,19),(23,33),(0,7)])) ![(19,29),(20,20),(19,34),(0,13)] := endPiece (transfer piece180 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece182 : checked node10 6 (some (0,![(21,27),(9,19),(23,33),(0,7)])) ![(19,29),(5,23),(20,20),(0,13)] := by decide

private theorem piece183 : checked node336 7 none ![(23,25),(13,15),(27,30),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece143 (by decide) (by decide)
  · exact transfer piece181 (by decide) (by decide)
  · exact transfer piece182 (by decide) (by decide)
  · trivial

private theorem piece184 : checked node337 7 none ![(20,25),(13,15),(27,30),(0,0)] := splitPiece (transfer piece142 (by decide) (by decide)) (transfer piece183 (by decide) (by decide))

private theorem piece185 : checked node338 7 none ![(20,25),(9,15),(27,30),(0,0)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece184 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece186 : checked node340 7 none ![(20,25),(9,12),(31,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece187 : checked node30 7 none ![(20,22),(13,15),(31,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece188 : checked node342 6 (some (0,![(21,27),(9,19),(27,34),(0,7)])) ![(20,20),(5,23),(23,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece189 : checked node344 6 none ![(19,24),(20,20),(23,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece190 : checked node346 6 none ![(19,24),(20,20),(23,28),(4,6)] := by decide

private theorem piece191 : checked node347 6 none ![(19,24),(20,20),(23,28),(0,6)] := splitPiece (transfer piece189 (by decide) (by decide)) (transfer piece190 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece192 : checked node278 6 none ![(25,29),(20,20),(23,28),(0,6)] := by decide

private theorem piece193 : checked node348 6 none ![(19,29),(20,20),(23,28),(0,6)] := splitPiece (transfer piece191 (by decide) (by decide)) (transfer piece192 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece194 : checked node251 6 none ![(19,21),(20,20),(29,31),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece195 : checked node251 6 none ![(19,21),(20,20),(32,34),(0,3)] := by decide

private theorem piece196 : checked node349 6 none ![(19,21),(20,20),(29,34),(0,3)] := splitPiece (transfer piece194 (by decide) (by decide)) (transfer piece195 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece197 : checked node264 6 none ![(22,24),(20,20),(29,34),(0,3)] := by decide

private theorem piece198 : checked node350 6 none ![(19,24),(20,20),(29,34),(0,3)] := splitPiece (transfer piece196 (by decide) (by decide)) (transfer piece197 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece199 : checked node352 6 none ![(19,24),(20,20),(29,34),(4,6)] := by decide

private theorem piece200 : checked node353 6 none ![(19,24),(20,20),(29,34),(0,6)] := splitPiece (transfer piece198 (by decide) (by decide)) (transfer piece199 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece201 : checked node278 6 none ![(25,29),(20,20),(29,34),(0,6)] := by decide

private theorem piece202 : checked node354 6 none ![(19,29),(20,20),(29,34),(0,6)] := splitPiece (transfer piece200 (by decide) (by decide)) (transfer piece201 (by decide) (by decide))

private theorem piece203 : checked node355 6 none ![(19,29),(20,20),(23,34),(0,6)] := splitPiece (transfer piece193 (by decide) (by decide)) (transfer piece202 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece204 : checked node357 6 none ![(19,24),(20,20),(23,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece205 : checked node359 6 none ![(19,24),(20,20),(23,28),(11,13)] := by decide

private theorem piece206 : checked node360 6 none ![(19,24),(20,20),(23,28),(7,13)] := splitPiece (transfer piece204 (by decide) (by decide)) (transfer piece205 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece207 : checked node321 6 none ![(25,29),(20,20),(23,28),(7,13)] := by decide

private theorem piece208 : checked node361 6 none ![(19,29),(20,20),(23,28),(7,13)] := splitPiece (transfer piece206 (by decide) (by decide)) (transfer piece207 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece209 : checked node307 6 none ![(19,21),(20,20),(29,31),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece210 : checked node307 6 none ![(19,21),(20,20),(32,34),(7,10)] := by decide

private theorem piece211 : checked node362 6 none ![(19,21),(20,20),(29,34),(7,10)] := splitPiece (transfer piece209 (by decide) (by decide)) (transfer piece210 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece212 : checked node312 6 none ![(22,24),(20,20),(29,34),(7,10)] := by decide

private theorem piece213 : checked node363 6 none ![(19,24),(20,20),(29,34),(7,10)] := splitPiece (transfer piece211 (by decide) (by decide)) (transfer piece212 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece214 : checked node365 6 none ![(19,24),(20,20),(29,34),(11,13)] := by decide

private theorem piece215 : checked node366 6 none ![(19,24),(20,20),(29,34),(7,13)] := splitPiece (transfer piece213 (by decide) (by decide)) (transfer piece214 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece216 : checked node321 6 none ![(25,29),(20,20),(29,34),(7,13)] := by decide

private theorem piece217 : checked node367 6 none ![(19,29),(20,20),(29,34),(7,13)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece216 (by decide) (by decide))

private theorem piece218 : checked node368 6 none ![(19,29),(20,20),(23,34),(7,13)] := splitPiece (transfer piece208 (by decide) (by decide)) (transfer piece217 (by decide) (by decide))

private theorem piece219 : checked node369 6 none ![(19,29),(20,20),(23,34),(0,13)] := splitPiece (transfer piece203 (by decide) (by decide)) (transfer piece218 (by decide) (by decide))

private theorem piece220 : checked node370 6 (some (0,![(21,27),(9,19),(27,34),(0,7)])) ![(19,29),(20,20),(23,34),(0,13)] := endPiece (transfer piece219 (by decide) (by decide))

private theorem piece221 : checked node371 7 none ![(23,25),(13,15),(31,34),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece188 (by decide) (by decide)
  · exact transfer piece220 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece222 : checked node372 7 none ![(20,25),(13,15),(31,34),(0,0)] := splitPiece (transfer piece187 (by decide) (by decide)) (transfer piece221 (by decide) (by decide))

private theorem piece223 : checked node373 7 none ![(20,25),(9,15),(31,34),(0,0)] := splitPiece (transfer piece186 (by decide) (by decide)) (transfer piece222 (by decide) (by decide))

private theorem piece224 : checked node374 7 none ![(20,25),(9,15),(27,34),(0,0)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece223 (by decide) (by decide))

private theorem piece225 : checked node375 7 none ![(14,25),(9,15),(27,34),(0,0)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece224 (by decide) (by decide))

private theorem piece226 : checked node376 7 none ![(14,25),(1,15),(27,34),(0,0)] := splitPiece (transfer piece139 (by decide) (by decide)) (transfer piece225 (by decide) (by decide))

private theorem piece227 : checked node377 7 none ![(14,25),(1,15),(19,34),(0,0)] := splitPiece (transfer piece138 (by decide) (by decide)) (transfer piece226 (by decide) (by decide))

private theorem piece228 : checked node378 7 none ![(1,25),(1,15),(19,34),(0,0)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece227 (by decide) (by decide))

private theorem piece229 : checked node379 7 none ![(1,25),(1,15),(3,34),(0,0)] := splitPiece (transfer piece136 (by decide) (by decide)) (transfer piece228 (by decide) (by decide))

private theorem piece230 : checked node380 7 (some (0,![(1,23),(5,11),(7,34),(0,34)])) ![(1,25),(1,15),(3,34),(0,0)] := endPiece (transfer piece229 (by decide) (by decide))

private theorem piece231 : checked node381 8 none ![(1,21),(8,8),(11,34),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece230 (by decide) (by decide)

private theorem piece232 : checked node382 8 (some (0,![(1,19),(0,19),(15,34),(0,25)])) ![(1,21),(8,8),(11,34),(0,31)] := endPiece (transfer piece231 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece233 : checked node386 7 (some (0,![(1,23),(0,27),(7,34),(1,15)])) ![(1,25),(26,26),(3,34),(0,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece234 : checked node388 6 none ![(1,8),(0,8),(19,33),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece235 : checked node37 5 (some (0,![(7,13),(0,7),(15,25),(27,34)])) ![(14,14),(0,11),(11,29),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece236 : checked node391 5 none ![(5,10),(0,5),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece237 : checked node394 5 none ![(11,15),(0,5),(14,14),(21,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece238 : checked node400 5 none ![(11,15),(0,5),(14,14),(25,27)] := by decide

private theorem piece239 : checked node401 5 none ![(11,15),(0,5),(14,14),(21,27)] := splitPiece (transfer piece237 (by decide) (by decide)) (transfer piece238 (by decide) (by decide))

private theorem piece240 : checked node402 5 none ![(5,15),(0,5),(14,14),(21,27)] := splitPiece (transfer piece236 (by decide) (by decide)) (transfer piece239 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece241 : checked node405 5 none ![(5,10),(6,11),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece242 : checked node408 5 none ![(11,15),(6,11),(14,14),(21,27)] := by decide

private theorem piece243 : checked node409 5 none ![(5,15),(6,11),(14,14),(21,27)] := splitPiece (transfer piece241 (by decide) (by decide)) (transfer piece242 (by decide) (by decide))

private theorem piece244 : checked node410 5 none ![(5,15),(0,11),(14,14),(21,27)] := splitPiece (transfer piece240 (by decide) (by decide)) (transfer piece243 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece245 : checked node411 5 none ![(5,10),(0,5),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece246 : checked node414 5 none ![(11,15),(0,5),(14,14),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece247 : checked node422 5 none ![(11,15),(0,2),(14,14),(32,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece248 : checked node422 5 none ![(11,15),(3,5),(14,14),(32,34)] := by decide

private theorem piece249 : checked node423 5 none ![(11,15),(0,5),(14,14),(32,34)] := splitPiece (transfer piece247 (by decide) (by decide)) (transfer piece248 (by decide) (by decide))

private theorem piece250 : checked node424 5 none ![(11,15),(0,5),(14,14),(28,34)] := splitPiece (transfer piece246 (by decide) (by decide)) (transfer piece249 (by decide) (by decide))

private theorem piece251 : checked node425 5 none ![(5,15),(0,5),(14,14),(28,34)] := splitPiece (transfer piece245 (by decide) (by decide)) (transfer piece250 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece252 : checked node426 5 none ![(5,10),(6,11),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece253 : checked node429 5 none ![(11,15),(6,11),(14,14),(28,34)] := by decide

private theorem piece254 : checked node430 5 none ![(5,15),(6,11),(14,14),(28,34)] := splitPiece (transfer piece252 (by decide) (by decide)) (transfer piece253 (by decide) (by decide))

private theorem piece255 : checked node431 5 none ![(5,15),(0,11),(14,14),(28,34)] := splitPiece (transfer piece251 (by decide) (by decide)) (transfer piece254 (by decide) (by decide))

private theorem piece256 : checked node432 5 none ![(5,15),(0,11),(14,14),(21,34)] := splitPiece (transfer piece244 (by decide) (by decide)) (transfer piece255 (by decide) (by decide))

private theorem piece257 : checked node433 5 (some (0,![(7,13),(0,7),(15,25),(27,34)])) ![(5,15),(0,11),(14,14),(21,34)] := endPiece (transfer piece256 (by decide) (by decide))

private theorem piece258 : checked node434 6 none ![(9,12),(0,4),(19,22),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece235 (by decide) (by decide)
  · trivial
  · exact transfer piece257 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece259 : checked node99 6 none ![(13,15),(0,4),(19,22),(34,34)] := by decide

private theorem piece260 : checked node435 6 none ![(9,15),(0,4),(19,22),(34,34)] := splitPiece (transfer piece258 (by decide) (by decide)) (transfer piece259 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece261 : checked node128 6 none ![(9,15),(0,4),(23,26),(34,34)] := by decide

private theorem piece262 : checked node436 6 none ![(9,15),(0,4),(19,26),(34,34)] := splitPiece (transfer piece260 (by decide) (by decide)) (transfer piece261 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece263 : checked node140 5 (some (0,![(7,13),(1,11),(15,25),(27,34)])) ![(14,14),(0,15),(11,29),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece264 : checked node14 5 (some (0,![(7,13),(1,11),(15,25),(27,34)])) ![(5,15),(14,14),(11,29),(21,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece265 : checked node391 5 none ![(5,10),(0,7),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece266 : checked node437 5 none ![(11,15),(0,3),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece267 : checked node437 5 none ![(11,15),(4,7),(14,14),(21,27)] := by decide

private theorem piece268 : checked node438 5 none ![(11,15),(0,7),(14,14),(21,27)] := splitPiece (transfer piece266 (by decide) (by decide)) (transfer piece267 (by decide) (by decide))

private theorem piece269 : checked node439 5 none ![(5,15),(0,7),(14,14),(21,27)] := splitPiece (transfer piece265 (by decide) (by decide)) (transfer piece268 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece270 : checked node411 5 none ![(5,10),(0,7),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece271 : checked node440 5 none ![(11,15),(0,3),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece272 : checked node440 5 none ![(11,15),(4,7),(14,14),(28,34)] := by decide

private theorem piece273 : checked node441 5 none ![(11,15),(0,7),(14,14),(28,34)] := splitPiece (transfer piece271 (by decide) (by decide)) (transfer piece272 (by decide) (by decide))

private theorem piece274 : checked node442 5 none ![(5,15),(0,7),(14,14),(28,34)] := splitPiece (transfer piece270 (by decide) (by decide)) (transfer piece273 (by decide) (by decide))

private theorem piece275 : checked node443 5 none ![(5,15),(0,7),(14,14),(21,34)] := splitPiece (transfer piece269 (by decide) (by decide)) (transfer piece274 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece276 : checked node1 5 none ![(5,15),(8,15),(14,14),(21,34)] := by decide

private theorem piece277 : checked node444 5 none ![(5,15),(0,15),(14,14),(21,34)] := splitPiece (transfer piece275 (by decide) (by decide)) (transfer piece276 (by decide) (by decide))

private theorem piece278 : checked node445 5 (some (0,![(7,13),(1,11),(15,25),(27,34)])) ![(5,15),(0,15),(14,14),(21,34)] := endPiece (transfer piece277 (by decide) (by decide))

private theorem piece279 : checked node446 6 none ![(9,12),(5,8),(19,22),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece263 (by decide) (by decide)
  · exact transfer piece264 (by decide) (by decide)
  · exact transfer piece278 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece280 : checked node99 6 none ![(13,15),(5,8),(19,22),(34,34)] := by decide

private theorem piece281 : checked node447 6 none ![(9,15),(5,8),(19,22),(34,34)] := splitPiece (transfer piece279 (by decide) (by decide)) (transfer piece280 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece282 : checked node192 6 none ![(9,15),(5,8),(23,26),(34,34)] := by decide

private theorem piece283 : checked node448 6 none ![(9,15),(5,8),(19,26),(34,34)] := splitPiece (transfer piece281 (by decide) (by decide)) (transfer piece282 (by decide) (by decide))

private theorem piece284 : checked node449 6 none ![(9,15),(0,8),(19,26),(34,34)] := splitPiece (transfer piece262 (by decide) (by decide)) (transfer piece283 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece285 : checked node450 6 none ![(9,15),(0,8),(27,33),(34,34)] := by decide

private theorem piece286 : checked node451 6 none ![(9,15),(0,8),(19,33),(34,34)] := splitPiece (transfer piece284 (by decide) (by decide)) (transfer piece285 (by decide) (by decide))

private theorem piece287 : checked node452 6 none ![(1,15),(0,8),(19,33),(34,34)] := splitPiece (transfer piece234 (by decide) (by decide)) (transfer piece286 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece288 : checked node1 6 none ![(1,15),(9,16),(19,33),(34,34)] := by decide

private theorem piece289 : checked node453 6 none ![(1,15),(0,16),(19,33),(34,34)] := splitPiece (transfer piece287 (by decide) (by decide)) (transfer piece288 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece290 : checked node99 6 none ![(16,29),(0,16),(19,33),(34,34)] := by decide

private theorem piece291 : checked node454 6 none ![(1,29),(0,16),(19,33),(34,34)] := splitPiece (transfer piece289 (by decide) (by decide)) (transfer piece290 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece292 : checked node1 6 none ![(1,29),(17,33),(19,33),(34,34)] := by decide

private theorem piece293 : checked node455 6 none ![(1,29),(0,33),(19,33),(34,34)] := splitPiece (transfer piece291 (by decide) (by decide)) (transfer piece292 (by decide) (by decide))

private theorem piece294 : checked node456 6 (some (0,![(1,27),(0,33),(23,29),(0,29)])) ![(1,29),(0,33),(19,33),(34,34)] := endPiece (transfer piece293 (by decide) (by decide))

private theorem piece295 : checked node457 7 none ![(1,25),(0,31),(26,26),(0,21)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece294 (by decide) (by decide)

private theorem piece296 : checked node458 7 (some (0,![(1,23),(0,27),(7,34),(1,15)])) ![(1,25),(0,31),(26,26),(0,21)] := endPiece (transfer piece295 (by decide) (by decide))

private theorem piece297 : checked node459 8 none ![(1,21),(0,23),(11,34),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece233 (by decide) (by decide)
  · exact transfer piece296 (by decide) (by decide)
  · trivial

private theorem piece298 : checked node460 8 (some (0,![(1,19),(0,19),(15,34),(0,25)])) ![(1,21),(0,23),(11,34),(8,8)] := endPiece (transfer piece297 (by decide) (by decide))

private theorem piece299 : checked node461 9 none ![(1,17),(0,16),(18,34),(0,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece135 (by decide) (by decide)
  · exact transfer piece232 (by decide) (by decide)
  · trivial
  · exact transfer piece298 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece300 : checked node254 7 (some (0,![(25,27),(0,27),(7,34),(0,34)])) ![(23,29),(22,22),(3,34),(0,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece301 : checked node463 7 (some (0,![(25,27),(0,27),(7,34),(0,34)])) ![(23,29),(0,31),(22,22),(0,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece302 : checked node0 5 none ![(15,33),(1,15),(1,17),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece303 : checked node0 5 none ![(15,24),(1,15),(18,26),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece304 : checked node218 5 none ![(15,24),(1,8),(27,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece305 : checked node217 5 none ![(15,19),(9,15),(27,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece306 : checked node465 5 none ![(20,24),(9,12),(27,30),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece307 : checked node30 5 none ![(20,22),(13,15),(27,30),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece308 : checked node231 4 (some (0,![(21,25),(9,19),(23,33),(0,7)])) ![(20,20),(5,23),(19,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece309 : checked node0 4 none ![(19,27),(20,20),(19,26),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece310 : checked node251 4 none ![(19,21),(20,20),(27,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece311 : checked node251 4 none ![(19,21),(20,20),(29,30),(0,3)] := by decide

private theorem piece312 : checked node252 4 none ![(19,21),(20,20),(27,30),(0,3)] := splitPiece (transfer piece310 (by decide) (by decide)) (transfer piece311 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece313 : checked node264 4 none ![(22,23),(20,20),(27,30),(0,3)] := by decide

private theorem piece314 : checked node265 4 none ![(19,23),(20,20),(27,30),(0,3)] := splitPiece (transfer piece312 (by decide) (by decide)) (transfer piece313 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece315 : checked node279 4 none ![(19,23),(20,20),(27,30),(4,6)] := by decide

private theorem piece316 : checked node280 4 none ![(19,23),(20,20),(27,30),(0,6)] := splitPiece (transfer piece314 (by decide) (by decide)) (transfer piece315 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece317 : checked node251 4 none ![(19,21),(20,20),(31,32),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece318 : checked node251 4 none ![(19,21),(20,20),(33,34),(0,3)] := by decide

private theorem piece319 : checked node281 4 none ![(19,21),(20,20),(31,34),(0,3)] := splitPiece (transfer piece317 (by decide) (by decide)) (transfer piece318 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece320 : checked node283 4 none ![(22,23),(20,20),(31,34),(0,3)] := by decide

private theorem piece321 : checked node284 4 none ![(19,23),(20,20),(31,34),(0,3)] := splitPiece (transfer piece319 (by decide) (by decide)) (transfer piece320 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece322 : checked node287 4 none ![(19,23),(20,20),(31,34),(4,6)] := by decide

private theorem piece323 : checked node288 4 none ![(19,23),(20,20),(31,34),(0,6)] := splitPiece (transfer piece321 (by decide) (by decide)) (transfer piece322 (by decide) (by decide))

private theorem piece324 : checked node289 4 none ![(19,23),(20,20),(27,34),(0,6)] := splitPiece (transfer piece316 (by decide) (by decide)) (transfer piece323 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece325 : checked node278 4 none ![(24,27),(20,20),(27,34),(0,6)] := by decide

private theorem piece326 : checked node466 4 none ![(19,27),(20,20),(27,34),(0,6)] := splitPiece (transfer piece324 (by decide) (by decide)) (transfer piece325 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece327 : checked node307 4 none ![(19,21),(20,20),(27,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece328 : checked node307 4 none ![(19,21),(20,20),(29,30),(7,10)] := by decide

private theorem piece329 : checked node308 4 none ![(19,21),(20,20),(27,30),(7,10)] := splitPiece (transfer piece327 (by decide) (by decide)) (transfer piece328 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece330 : checked node312 4 none ![(22,23),(20,20),(27,30),(7,10)] := by decide

private theorem piece331 : checked node313 4 none ![(19,23),(20,20),(27,30),(7,10)] := splitPiece (transfer piece329 (by decide) (by decide)) (transfer piece330 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece332 : checked node322 4 none ![(19,23),(20,20),(27,30),(11,13)] := by decide

private theorem piece333 : checked node323 4 none ![(19,23),(20,20),(27,30),(7,13)] := splitPiece (transfer piece331 (by decide) (by decide)) (transfer piece332 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece334 : checked node307 4 none ![(19,21),(20,20),(31,32),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece335 : checked node307 4 none ![(19,21),(20,20),(33,34),(7,10)] := by decide

private theorem piece336 : checked node324 4 none ![(19,21),(20,20),(31,34),(7,10)] := splitPiece (transfer piece334 (by decide) (by decide)) (transfer piece335 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece337 : checked node325 4 none ![(22,23),(20,20),(31,34),(7,10)] := by decide

private theorem piece338 : checked node326 4 none ![(19,23),(20,20),(31,34),(7,10)] := splitPiece (transfer piece336 (by decide) (by decide)) (transfer piece337 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece339 : checked node329 4 none ![(19,23),(20,20),(31,34),(11,13)] := by decide

private theorem piece340 : checked node330 4 none ![(19,23),(20,20),(31,34),(7,13)] := splitPiece (transfer piece338 (by decide) (by decide)) (transfer piece339 (by decide) (by decide))

private theorem piece341 : checked node331 4 none ![(19,23),(20,20),(27,34),(7,13)] := splitPiece (transfer piece333 (by decide) (by decide)) (transfer piece340 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece342 : checked node321 4 none ![(24,27),(20,20),(27,34),(7,13)] := by decide

private theorem piece343 : checked node467 4 none ![(19,27),(20,20),(27,34),(7,13)] := splitPiece (transfer piece341 (by decide) (by decide)) (transfer piece342 (by decide) (by decide))

private theorem piece344 : checked node468 4 none ![(19,27),(20,20),(27,34),(0,13)] := splitPiece (transfer piece326 (by decide) (by decide)) (transfer piece343 (by decide) (by decide))

private theorem piece345 : checked node469 4 none ![(19,27),(20,20),(19,34),(0,13)] := splitPiece (transfer piece309 (by decide) (by decide)) (transfer piece344 (by decide) (by decide))

private theorem piece346 : checked node470 4 (some (0,![(21,25),(9,19),(23,33),(0,7)])) ![(19,27),(20,20),(19,34),(0,13)] := endPiece (transfer piece345 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece347 : checked node216 4 (some (0,![(21,25),(9,19),(23,33),(0,7)])) ![(19,27),(5,23),(20,20),(0,13)] := by decide

private theorem piece348 : checked node471 5 none ![(23,24),(13,15),(27,30),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece308 (by decide) (by decide)
  · exact transfer piece346 (by decide) (by decide)
  · exact transfer piece347 (by decide) (by decide)
  · trivial

private theorem piece349 : checked node472 5 none ![(20,24),(13,15),(27,30),(0,0)] := splitPiece (transfer piece307 (by decide) (by decide)) (transfer piece348 (by decide) (by decide))

private theorem piece350 : checked node473 5 none ![(20,24),(9,15),(27,30),(0,0)] := splitPiece (transfer piece306 (by decide) (by decide)) (transfer piece349 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece351 : checked node340 5 none ![(20,24),(9,12),(31,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece352 : checked node30 5 none ![(20,22),(13,15),(31,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece353 : checked node342 4 (some (0,![(21,25),(9,19),(27,34),(0,7)])) ![(20,20),(5,23),(23,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece354 : checked node475 4 none ![(19,23),(20,20),(23,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece355 : checked node477 4 none ![(19,23),(20,20),(23,28),(4,6)] := by decide

private theorem piece356 : checked node478 4 none ![(19,23),(20,20),(23,28),(0,6)] := splitPiece (transfer piece354 (by decide) (by decide)) (transfer piece355 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece357 : checked node278 4 none ![(24,27),(20,20),(23,28),(0,6)] := by decide

private theorem piece358 : checked node479 4 none ![(19,27),(20,20),(23,28),(0,6)] := splitPiece (transfer piece356 (by decide) (by decide)) (transfer piece357 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece359 : checked node474 4 none ![(19,23),(20,20),(29,31),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece360 : checked node480 4 none ![(19,23),(20,20),(32,34),(0,3)] := by decide

private theorem piece361 : checked node481 4 none ![(19,23),(20,20),(29,34),(0,3)] := splitPiece (transfer piece359 (by decide) (by decide)) (transfer piece360 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece362 : checked node483 4 none ![(19,23),(20,20),(29,34),(4,6)] := by decide

private theorem piece363 : checked node484 4 none ![(19,23),(20,20),(29,34),(0,6)] := splitPiece (transfer piece361 (by decide) (by decide)) (transfer piece362 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece364 : checked node278 4 none ![(24,27),(20,20),(29,34),(0,6)] := by decide

private theorem piece365 : checked node485 4 none ![(19,27),(20,20),(29,34),(0,6)] := splitPiece (transfer piece363 (by decide) (by decide)) (transfer piece364 (by decide) (by decide))

private theorem piece366 : checked node486 4 none ![(19,27),(20,20),(23,34),(0,6)] := splitPiece (transfer piece358 (by decide) (by decide)) (transfer piece365 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece367 : checked node488 4 none ![(19,23),(20,20),(23,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece368 : checked node490 4 none ![(19,23),(20,20),(23,28),(11,13)] := by decide

private theorem piece369 : checked node491 4 none ![(19,23),(20,20),(23,28),(7,13)] := splitPiece (transfer piece367 (by decide) (by decide)) (transfer piece368 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece370 : checked node321 4 none ![(24,27),(20,20),(23,28),(7,13)] := by decide

private theorem piece371 : checked node492 4 none ![(19,27),(20,20),(23,28),(7,13)] := splitPiece (transfer piece369 (by decide) (by decide)) (transfer piece370 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece372 : checked node487 4 none ![(19,23),(20,20),(29,31),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece373 : checked node493 4 none ![(19,23),(20,20),(32,34),(7,10)] := by decide

private theorem piece374 : checked node494 4 none ![(19,23),(20,20),(29,34),(7,10)] := splitPiece (transfer piece372 (by decide) (by decide)) (transfer piece373 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece375 : checked node489 4 none ![(19,23),(20,20),(29,31),(11,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece376 : checked node495 4 none ![(19,23),(20,20),(32,34),(11,13)] := by decide

private theorem piece377 : checked node496 4 none ![(19,23),(20,20),(29,34),(11,13)] := splitPiece (transfer piece375 (by decide) (by decide)) (transfer piece376 (by decide) (by decide))

private theorem piece378 : checked node497 4 none ![(19,23),(20,20),(29,34),(7,13)] := splitPiece (transfer piece374 (by decide) (by decide)) (transfer piece377 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece379 : checked node321 4 none ![(24,27),(20,20),(29,34),(7,13)] := by decide

private theorem piece380 : checked node498 4 none ![(19,27),(20,20),(29,34),(7,13)] := splitPiece (transfer piece378 (by decide) (by decide)) (transfer piece379 (by decide) (by decide))

private theorem piece381 : checked node499 4 none ![(19,27),(20,20),(23,34),(7,13)] := splitPiece (transfer piece371 (by decide) (by decide)) (transfer piece380 (by decide) (by decide))

private theorem piece382 : checked node500 4 none ![(19,27),(20,20),(23,34),(0,13)] := splitPiece (transfer piece366 (by decide) (by decide)) (transfer piece381 (by decide) (by decide))

private theorem piece383 : checked node501 4 (some (0,![(21,25),(9,19),(27,34),(0,7)])) ![(19,27),(20,20),(23,34),(0,13)] := endPiece (transfer piece382 (by decide) (by decide))

private theorem piece384 : checked node502 5 none ![(23,24),(13,15),(31,34),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece353 (by decide) (by decide)
  · exact transfer piece383 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece385 : checked node503 5 none ![(20,24),(13,15),(31,34),(0,0)] := splitPiece (transfer piece352 (by decide) (by decide)) (transfer piece384 (by decide) (by decide))

private theorem piece386 : checked node504 5 none ![(20,24),(9,15),(31,34),(0,0)] := splitPiece (transfer piece351 (by decide) (by decide)) (transfer piece385 (by decide) (by decide))

private theorem piece387 : checked node505 5 none ![(20,24),(9,15),(27,34),(0,0)] := splitPiece (transfer piece350 (by decide) (by decide)) (transfer piece386 (by decide) (by decide))

private theorem piece388 : checked node506 5 none ![(15,24),(9,15),(27,34),(0,0)] := splitPiece (transfer piece305 (by decide) (by decide)) (transfer piece387 (by decide) (by decide))

private theorem piece389 : checked node507 5 none ![(15,24),(1,15),(27,34),(0,0)] := splitPiece (transfer piece304 (by decide) (by decide)) (transfer piece388 (by decide) (by decide))

private theorem piece390 : checked node508 5 none ![(15,24),(1,15),(18,34),(0,0)] := splitPiece (transfer piece303 (by decide) (by decide)) (transfer piece389 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece391 : checked node512 5 none ![(25,33),(1,15),(18,34),(0,0)] := by decide

private theorem piece392 : checked node513 5 none ![(15,33),(1,15),(18,34),(0,0)] := splitPiece (transfer piece390 (by decide) (by decide)) (transfer piece391 (by decide) (by decide))

private theorem piece393 : checked node514 5 none ![(15,33),(1,15),(1,34),(0,0)] := splitPiece (transfer piece302 (by decide) (by decide)) (transfer piece392 (by decide) (by decide))

private theorem piece394 : checked node515 5 (some (0,![(17,33),(5,11),(1,34),(1,34)])) ![(15,33),(1,15),(1,34),(0,0)] := endPiece (transfer piece393 (by decide) (by decide))

private theorem piece395 : checked node516 6 none ![(19,33),(8,8),(1,34),(9,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece394 (by decide) (by decide)

private theorem piece396 : checked node517 6 (some (0,![(21,31),(0,33),(1,34),(15,29)])) ![(19,33),(8,8),(1,34),(9,34)] := endPiece (transfer piece395 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece397 : checked node520 6 (some (0,![(21,31),(0,33),(1,34),(15,29)])) ![(19,33),(0,33),(8,8),(9,34)] := by decide

private theorem piece398 : checked node521 7 none ![(23,29),(0,31),(3,34),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece396 (by decide) (by decide)
  · exact transfer piece397 (by decide) (by decide)
  · trivial

private theorem piece399 : checked node522 7 (some (0,![(25,27),(0,27),(7,34),(0,34)])) ![(23,29),(0,31),(3,34),(22,22)] := endPiece (transfer piece398 (by decide) (by decide))

private theorem piece400 : checked node523 8 none ![(26,26),(0,23),(11,34),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece300 (by decide) (by decide)
  · exact transfer piece301 (by decide) (by decide)
  · exact transfer piece399 (by decide) (by decide)

private theorem piece401 : checked node524 8 (some (0,![(17,33),(0,19),(15,34),(0,25)])) ![(26,26),(0,23),(11,34),(0,31)] := endPiece (transfer piece400 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece402 : checked node528 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(0,3),(19,22),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece403 : checked node532 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(0,3),(23,26),(34,34)] := by decide

private theorem piece404 : checked node533 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(0,3),(19,26),(34,34)] := splitPiece (transfer piece402 (by decide) (by decide)) (transfer piece403 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece405 : checked node535 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(4,7),(19,22),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece406 : checked node537 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(4,7),(23,26),(34,34)] := by decide

private theorem piece407 : checked node538 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(4,7),(19,26),(34,34)] := splitPiece (transfer piece405 (by decide) (by decide)) (transfer piece406 (by decide) (by decide))

private theorem piece408 : checked node539 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,16),(0,7),(19,26),(34,34)] := splitPiece (transfer piece404 (by decide) (by decide)) (transfer piece407 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece409 : checked node219 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(17,22),(0,7),(19,26),(34,34)] := by decide

private theorem piece410 : checked node540 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,22),(0,7),(19,26),(34,34)] := splitPiece (transfer piece408 (by decide) (by decide)) (transfer piece409 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece411 : checked node543 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,22),(0,7),(27,33),(34,34)] := by decide

private theorem piece412 : checked node544 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,22),(0,7),(19,33),(34,34)] := splitPiece (transfer piece410 (by decide) (by decide)) (transfer piece411 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece413 : checked node14 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,22),(8,15),(19,33),(34,34)] := by decide

private theorem piece414 : checked node545 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,22),(0,15),(19,33),(34,34)] := splitPiece (transfer piece412 (by decide) (by decide)) (transfer piece413 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece415 : checked node219 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(23,33),(0,15),(19,33),(34,34)] := by decide

private theorem piece416 : checked node546 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,33),(0,15),(19,33),(34,34)] := splitPiece (transfer piece414 (by decide) (by decide)) (transfer piece415 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece417 : checked node14 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,33),(16,31),(19,33),(34,34)] := by decide

private theorem piece418 : checked node547 7 (some (0,![(13,33),(0,27),(23,29),(0,34)])) ![(11,33),(0,31),(19,33),(34,34)] := splitPiece (transfer piece416 (by decide) (by decide)) (transfer piece417 (by decide) (by decide))

private theorem piece419 : checked node548 8 none ![(15,33),(0,23),(26,26),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece418 (by decide) (by decide)

private theorem piece420 : checked node549 8 (some (0,![(17,33),(0,19),(15,34),(0,25)])) ![(15,33),(0,23),(26,26),(0,31)] := endPiece (transfer piece419 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece421 : checked node0 6 none ![(7,33),(1,15),(1,17),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece422 : checked node217 6 none ![(7,20),(1,15),(18,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece423 : checked node0 6 none ![(21,33),(1,15),(18,26),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece424 : checked node129 6 none ![(21,33),(1,8),(27,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece425 : checked node465 6 none ![(21,24),(9,12),(27,30),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece426 : checked node30 6 none ![(21,22),(13,15),(27,30),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece427 : checked node231 5 (some (0,![(21,25),(9,19),(23,33),(0,7)])) ![(20,20),(5,23),(19,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece428 : checked node0 5 none ![(19,27),(20,20),(19,26),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece429 : checked node251 5 none ![(19,21),(20,20),(27,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece430 : checked node251 5 none ![(19,21),(20,20),(29,30),(0,3)] := by decide

private theorem piece431 : checked node252 5 none ![(19,21),(20,20),(27,30),(0,3)] := splitPiece (transfer piece429 (by decide) (by decide)) (transfer piece430 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece432 : checked node264 5 none ![(22,23),(20,20),(27,30),(0,3)] := by decide

private theorem piece433 : checked node265 5 none ![(19,23),(20,20),(27,30),(0,3)] := splitPiece (transfer piece431 (by decide) (by decide)) (transfer piece432 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece434 : checked node279 5 none ![(19,23),(20,20),(27,30),(4,6)] := by decide

private theorem piece435 : checked node280 5 none ![(19,23),(20,20),(27,30),(0,6)] := splitPiece (transfer piece433 (by decide) (by decide)) (transfer piece434 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece436 : checked node251 5 none ![(19,21),(20,20),(31,32),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece437 : checked node251 5 none ![(19,21),(20,20),(33,34),(0,3)] := by decide

private theorem piece438 : checked node281 5 none ![(19,21),(20,20),(31,34),(0,3)] := splitPiece (transfer piece436 (by decide) (by decide)) (transfer piece437 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece439 : checked node283 5 none ![(22,23),(20,20),(31,34),(0,3)] := by decide

private theorem piece440 : checked node284 5 none ![(19,23),(20,20),(31,34),(0,3)] := splitPiece (transfer piece438 (by decide) (by decide)) (transfer piece439 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece441 : checked node287 5 none ![(19,23),(20,20),(31,34),(4,6)] := by decide

private theorem piece442 : checked node288 5 none ![(19,23),(20,20),(31,34),(0,6)] := splitPiece (transfer piece440 (by decide) (by decide)) (transfer piece441 (by decide) (by decide))

private theorem piece443 : checked node289 5 none ![(19,23),(20,20),(27,34),(0,6)] := splitPiece (transfer piece435 (by decide) (by decide)) (transfer piece442 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece444 : checked node278 5 none ![(24,27),(20,20),(27,34),(0,6)] := by decide

private theorem piece445 : checked node466 5 none ![(19,27),(20,20),(27,34),(0,6)] := splitPiece (transfer piece443 (by decide) (by decide)) (transfer piece444 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece446 : checked node307 5 none ![(19,21),(20,20),(27,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece447 : checked node307 5 none ![(19,21),(20,20),(29,30),(7,10)] := by decide

private theorem piece448 : checked node308 5 none ![(19,21),(20,20),(27,30),(7,10)] := splitPiece (transfer piece446 (by decide) (by decide)) (transfer piece447 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece449 : checked node312 5 none ![(22,23),(20,20),(27,30),(7,10)] := by decide

private theorem piece450 : checked node313 5 none ![(19,23),(20,20),(27,30),(7,10)] := splitPiece (transfer piece448 (by decide) (by decide)) (transfer piece449 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece451 : checked node322 5 none ![(19,23),(20,20),(27,30),(11,13)] := by decide

private theorem piece452 : checked node323 5 none ![(19,23),(20,20),(27,30),(7,13)] := splitPiece (transfer piece450 (by decide) (by decide)) (transfer piece451 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece453 : checked node307 5 none ![(19,21),(20,20),(31,32),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece454 : checked node307 5 none ![(19,21),(20,20),(33,34),(7,10)] := by decide

private theorem piece455 : checked node324 5 none ![(19,21),(20,20),(31,34),(7,10)] := splitPiece (transfer piece453 (by decide) (by decide)) (transfer piece454 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece456 : checked node325 5 none ![(22,23),(20,20),(31,34),(7,10)] := by decide

private theorem piece457 : checked node326 5 none ![(19,23),(20,20),(31,34),(7,10)] := splitPiece (transfer piece455 (by decide) (by decide)) (transfer piece456 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece458 : checked node329 5 none ![(19,23),(20,20),(31,34),(11,13)] := by decide

private theorem piece459 : checked node330 5 none ![(19,23),(20,20),(31,34),(7,13)] := splitPiece (transfer piece457 (by decide) (by decide)) (transfer piece458 (by decide) (by decide))

private theorem piece460 : checked node331 5 none ![(19,23),(20,20),(27,34),(7,13)] := splitPiece (transfer piece452 (by decide) (by decide)) (transfer piece459 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece461 : checked node321 5 none ![(24,27),(20,20),(27,34),(7,13)] := by decide

private theorem piece462 : checked node467 5 none ![(19,27),(20,20),(27,34),(7,13)] := splitPiece (transfer piece460 (by decide) (by decide)) (transfer piece461 (by decide) (by decide))

private theorem piece463 : checked node468 5 none ![(19,27),(20,20),(27,34),(0,13)] := splitPiece (transfer piece445 (by decide) (by decide)) (transfer piece462 (by decide) (by decide))

private theorem piece464 : checked node469 5 none ![(19,27),(20,20),(19,34),(0,13)] := splitPiece (transfer piece428 (by decide) (by decide)) (transfer piece463 (by decide) (by decide))

private theorem piece465 : checked node470 5 (some (0,![(21,25),(9,19),(23,33),(0,7)])) ![(19,27),(20,20),(19,34),(0,13)] := endPiece (transfer piece464 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece466 : checked node216 5 (some (0,![(21,25),(9,19),(23,33),(0,7)])) ![(19,27),(5,23),(20,20),(0,13)] := by decide

private theorem piece467 : checked node471 6 none ![(23,24),(13,15),(27,30),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece427 (by decide) (by decide)
  · exact transfer piece465 (by decide) (by decide)
  · exact transfer piece466 (by decide) (by decide)
  · trivial

private theorem piece468 : checked node472 6 none ![(21,24),(13,15),(27,30),(0,0)] := splitPiece (transfer piece426 (by decide) (by decide)) (transfer piece467 (by decide) (by decide))

private theorem piece469 : checked node473 6 none ![(21,24),(9,15),(27,30),(0,0)] := splitPiece (transfer piece425 (by decide) (by decide)) (transfer piece468 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece470 : checked node512 6 none ![(25,27),(9,15),(27,30),(0,0)] := by decide

private theorem piece471 : checked node550 6 none ![(21,27),(9,15),(27,30),(0,0)] := splitPiece (transfer piece469 (by decide) (by decide)) (transfer piece470 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece472 : checked node340 6 none ![(21,24),(9,12),(31,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece473 : checked node30 6 none ![(21,22),(13,15),(31,34),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece474 : checked node342 5 (some (0,![(21,25),(9,19),(27,34),(0,7)])) ![(20,20),(5,23),(23,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece475 : checked node475 5 none ![(19,23),(20,20),(23,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece476 : checked node477 5 none ![(19,23),(20,20),(23,28),(4,6)] := by decide

private theorem piece477 : checked node478 5 none ![(19,23),(20,20),(23,28),(0,6)] := splitPiece (transfer piece475 (by decide) (by decide)) (transfer piece476 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece478 : checked node278 5 none ![(24,27),(20,20),(23,28),(0,6)] := by decide

private theorem piece479 : checked node479 5 none ![(19,27),(20,20),(23,28),(0,6)] := splitPiece (transfer piece477 (by decide) (by decide)) (transfer piece478 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece480 : checked node474 5 none ![(19,23),(20,20),(29,31),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece481 : checked node480 5 none ![(19,23),(20,20),(32,34),(0,3)] := by decide

private theorem piece482 : checked node481 5 none ![(19,23),(20,20),(29,34),(0,3)] := splitPiece (transfer piece480 (by decide) (by decide)) (transfer piece481 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece483 : checked node483 5 none ![(19,23),(20,20),(29,34),(4,6)] := by decide

private theorem piece484 : checked node484 5 none ![(19,23),(20,20),(29,34),(0,6)] := splitPiece (transfer piece482 (by decide) (by decide)) (transfer piece483 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece485 : checked node278 5 none ![(24,27),(20,20),(29,34),(0,6)] := by decide

private theorem piece486 : checked node485 5 none ![(19,27),(20,20),(29,34),(0,6)] := splitPiece (transfer piece484 (by decide) (by decide)) (transfer piece485 (by decide) (by decide))

private theorem piece487 : checked node486 5 none ![(19,27),(20,20),(23,34),(0,6)] := splitPiece (transfer piece479 (by decide) (by decide)) (transfer piece486 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece488 : checked node488 5 none ![(19,23),(20,20),(23,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece489 : checked node490 5 none ![(19,23),(20,20),(23,28),(11,13)] := by decide

private theorem piece490 : checked node491 5 none ![(19,23),(20,20),(23,28),(7,13)] := splitPiece (transfer piece488 (by decide) (by decide)) (transfer piece489 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece491 : checked node321 5 none ![(24,27),(20,20),(23,28),(7,13)] := by decide

private theorem piece492 : checked node492 5 none ![(19,27),(20,20),(23,28),(7,13)] := splitPiece (transfer piece490 (by decide) (by decide)) (transfer piece491 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece493 : checked node487 5 none ![(19,23),(20,20),(29,31),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece494 : checked node493 5 none ![(19,23),(20,20),(32,34),(7,10)] := by decide

private theorem piece495 : checked node494 5 none ![(19,23),(20,20),(29,34),(7,10)] := splitPiece (transfer piece493 (by decide) (by decide)) (transfer piece494 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece496 : checked node489 5 none ![(19,23),(20,20),(29,31),(11,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece497 : checked node495 5 none ![(19,23),(20,20),(32,34),(11,13)] := by decide

private theorem piece498 : checked node496 5 none ![(19,23),(20,20),(29,34),(11,13)] := splitPiece (transfer piece496 (by decide) (by decide)) (transfer piece497 (by decide) (by decide))

private theorem piece499 : checked node497 5 none ![(19,23),(20,20),(29,34),(7,13)] := splitPiece (transfer piece495 (by decide) (by decide)) (transfer piece498 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece500 : checked node321 5 none ![(24,27),(20,20),(29,34),(7,13)] := by decide

private theorem piece501 : checked node498 5 none ![(19,27),(20,20),(29,34),(7,13)] := splitPiece (transfer piece499 (by decide) (by decide)) (transfer piece500 (by decide) (by decide))

private theorem piece502 : checked node499 5 none ![(19,27),(20,20),(23,34),(7,13)] := splitPiece (transfer piece492 (by decide) (by decide)) (transfer piece501 (by decide) (by decide))

private theorem piece503 : checked node500 5 none ![(19,27),(20,20),(23,34),(0,13)] := splitPiece (transfer piece487 (by decide) (by decide)) (transfer piece502 (by decide) (by decide))

private theorem piece504 : checked node501 5 (some (0,![(21,25),(9,19),(27,34),(0,7)])) ![(19,27),(20,20),(23,34),(0,13)] := endPiece (transfer piece503 (by decide) (by decide))

private theorem piece505 : checked node502 6 none ![(23,24),(13,15),(31,34),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece474 (by decide) (by decide)
  · exact transfer piece504 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece506 : checked node503 6 none ![(21,24),(13,15),(31,34),(0,0)] := splitPiece (transfer piece473 (by decide) (by decide)) (transfer piece505 (by decide) (by decide))

private theorem piece507 : checked node504 6 none ![(21,24),(9,15),(31,34),(0,0)] := splitPiece (transfer piece472 (by decide) (by decide)) (transfer piece506 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece508 : checked node551 6 none ![(25,27),(9,15),(31,34),(0,0)] := by decide

private theorem piece509 : checked node552 6 none ![(21,27),(9,15),(31,34),(0,0)] := splitPiece (transfer piece507 (by decide) (by decide)) (transfer piece508 (by decide) (by decide))

private theorem piece510 : checked node553 6 none ![(21,27),(9,15),(27,34),(0,0)] := splitPiece (transfer piece471 (by decide) (by decide)) (transfer piece509 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece511 : checked node554 6 none ![(28,33),(9,15),(27,34),(0,0)] := by decide

private theorem piece512 : checked node555 6 none ![(21,33),(9,15),(27,34),(0,0)] := splitPiece (transfer piece510 (by decide) (by decide)) (transfer piece511 (by decide) (by decide))

private theorem piece513 : checked node556 6 none ![(21,33),(1,15),(27,34),(0,0)] := splitPiece (transfer piece424 (by decide) (by decide)) (transfer piece512 (by decide) (by decide))

private theorem piece514 : checked node557 6 none ![(21,33),(1,15),(18,34),(0,0)] := splitPiece (transfer piece423 (by decide) (by decide)) (transfer piece513 (by decide) (by decide))

private theorem piece515 : checked node558 6 none ![(7,33),(1,15),(18,34),(0,0)] := splitPiece (transfer piece422 (by decide) (by decide)) (transfer piece514 (by decide) (by decide))

private theorem piece516 : checked node559 6 none ![(7,33),(1,15),(1,34),(0,0)] := splitPiece (transfer piece421 (by decide) (by decide)) (transfer piece515 (by decide) (by decide))

private theorem piece517 : checked node560 6 (some (0,![(9,33),(5,11),(1,34),(5,34)])) ![(7,33),(1,15),(1,34),(0,0)] := endPiece (transfer piece516 (by decide) (by decide))

private theorem piece518 : checked node561 7 none ![(11,33),(8,8),(3,34),(13,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece517 (by decide) (by decide)

private theorem piece519 : checked node562 7 (some (0,![(13,33),(0,27),(7,34),(19,33)])) ![(11,33),(8,8),(3,34),(13,34)] := endPiece (transfer piece518 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece520 : checked node568 7 (some (0,![(13,33),(0,27),(7,34),(19,33)])) ![(11,33),(0,31),(8,8),(13,34)] := by decide

private theorem piece521 : checked node569 8 none ![(15,33),(0,23),(11,34),(26,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece519 (by decide) (by decide)
  · exact transfer piece520 (by decide) (by decide)
  · trivial

private theorem piece522 : checked node570 8 (some (0,![(17,33),(0,19),(15,34),(0,25)])) ![(15,33),(0,23),(11,34),(26,26)] := endPiece (transfer piece521 (by decide) (by decide))

private theorem piece523 : checked node571 9 none ![(18,33),(0,16),(18,34),(0,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece401 (by decide) (by decide)
  · trivial
  · exact transfer piece420 (by decide) (by decide)
  · exact transfer piece522 (by decide) (by decide)

private theorem piece524 : checked node572 9 none ![(1,33),(0,16),(18,34),(0,17)] := splitPiece (transfer piece299 (by decide) (by decide)) (transfer piece523 (by decide) (by decide))

private theorem piece525 : checked node573 9 none ![(1,33),(0,16),(1,34),(0,17)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece524 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece526 : checked node0 9 none ![(1,33),(17,33),(1,17),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece527 : checked node574 9 none ![(1,17),(17,33),(18,34),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece528 : checked node0 9 none ![(18,33),(17,25),(18,26),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece529 : checked node577 9 none ![(18,21),(17,21),(27,34),(0,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece530 : checked node580 8 (some (0,![(21,27),(13,25),(23,34),(0,11)])) ![(20,20),(9,29),(19,34),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece531 : checked node0 8 none ![(19,29),(20,20),(19,26),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece532 : checked node581 8 none ![(19,21),(20,20),(27,30),(0,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece533 : checked node582 8 none ![(19,21),(20,20),(27,30),(3,4)] := by decide

private theorem piece534 : checked node583 8 none ![(19,21),(20,20),(27,30),(0,4)] := splitPiece (transfer piece532 (by decide) (by decide)) (transfer piece533 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece535 : checked node264 8 none ![(22,24),(20,20),(27,30),(0,4)] := by decide

private theorem piece536 : checked node584 8 none ![(19,24),(20,20),(27,30),(0,4)] := splitPiece (transfer piece534 (by decide) (by decide)) (transfer piece535 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece537 : checked node585 8 none ![(19,21),(20,20),(31,34),(0,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece538 : checked node586 8 none ![(19,21),(20,20),(31,34),(3,4)] := by decide

private theorem piece539 : checked node587 8 none ![(19,21),(20,20),(31,34),(0,4)] := splitPiece (transfer piece537 (by decide) (by decide)) (transfer piece538 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece540 : checked node283 8 none ![(22,24),(20,20),(31,34),(0,4)] := by decide

private theorem piece541 : checked node588 8 none ![(19,24),(20,20),(31,34),(0,4)] := splitPiece (transfer piece539 (by decide) (by decide)) (transfer piece540 (by decide) (by decide))

private theorem piece542 : checked node589 8 none ![(19,24),(20,20),(27,34),(0,4)] := splitPiece (transfer piece536 (by decide) (by decide)) (transfer piece541 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece543 : checked node591 8 none ![(19,21),(20,20),(27,30),(5,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece544 : checked node595 8 none ![(22,24),(20,20),(27,30),(5,8)] := by decide

private theorem piece545 : checked node596 8 none ![(19,24),(20,20),(27,30),(5,8)] := splitPiece (transfer piece543 (by decide) (by decide)) (transfer piece544 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece546 : checked node597 8 none ![(19,21),(20,20),(31,34),(5,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece547 : checked node598 8 none ![(22,24),(20,20),(31,34),(5,8)] := by decide

private theorem piece548 : checked node599 8 none ![(19,24),(20,20),(31,34),(5,8)] := splitPiece (transfer piece546 (by decide) (by decide)) (transfer piece547 (by decide) (by decide))

private theorem piece549 : checked node600 8 none ![(19,24),(20,20),(27,34),(5,8)] := splitPiece (transfer piece545 (by decide) (by decide)) (transfer piece548 (by decide) (by decide))

private theorem piece550 : checked node601 8 none ![(19,24),(20,20),(27,34),(0,8)] := splitPiece (transfer piece542 (by decide) (by decide)) (transfer piece549 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece551 : checked node606 8 none ![(25,29),(20,20),(27,34),(0,8)] := by decide

private theorem piece552 : checked node607 8 none ![(19,29),(20,20),(27,34),(0,8)] := splitPiece (transfer piece550 (by decide) (by decide)) (transfer piece551 (by decide) (by decide))

private theorem piece553 : checked node608 8 none ![(19,29),(20,20),(19,34),(0,8)] := splitPiece (transfer piece531 (by decide) (by decide)) (transfer piece552 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece554 : checked node0 8 none ![(19,29),(20,20),(19,26),(9,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece555 : checked node615 8 none ![(19,21),(20,20),(27,30),(9,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece556 : checked node318 8 none ![(19,21),(20,20),(27,30),(12,13)] := by decide

private theorem piece557 : checked node616 8 none ![(19,21),(20,20),(27,30),(9,13)] := splitPiece (transfer piece555 (by decide) (by decide)) (transfer piece556 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece558 : checked node321 8 none ![(22,24),(20,20),(27,30),(9,13)] := by decide

private theorem piece559 : checked node617 8 none ![(19,24),(20,20),(27,30),(9,13)] := splitPiece (transfer piece557 (by decide) (by decide)) (transfer piece558 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece560 : checked node618 8 none ![(19,21),(20,20),(31,34),(9,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece561 : checked node327 8 none ![(19,21),(20,20),(31,34),(12,13)] := by decide

private theorem piece562 : checked node619 8 none ![(19,21),(20,20),(31,34),(9,13)] := splitPiece (transfer piece560 (by decide) (by decide)) (transfer piece561 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece563 : checked node328 8 none ![(22,24),(20,20),(31,34),(9,13)] := by decide

private theorem piece564 : checked node620 8 none ![(19,24),(20,20),(31,34),(9,13)] := splitPiece (transfer piece562 (by decide) (by decide)) (transfer piece563 (by decide) (by decide))

private theorem piece565 : checked node621 8 none ![(19,24),(20,20),(27,34),(9,13)] := splitPiece (transfer piece559 (by decide) (by decide)) (transfer piece564 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece566 : checked node1 8 none ![(19,24),(20,20),(27,34),(14,17)] := by decide

private theorem piece567 : checked node622 8 none ![(19,24),(20,20),(27,34),(9,17)] := splitPiece (transfer piece565 (by decide) (by decide)) (transfer piece566 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece568 : checked node623 8 none ![(25,29),(20,20),(27,34),(9,17)] := by decide

private theorem piece569 : checked node624 8 none ![(19,29),(20,20),(27,34),(9,17)] := splitPiece (transfer piece567 (by decide) (by decide)) (transfer piece568 (by decide) (by decide))

private theorem piece570 : checked node625 8 none ![(19,29),(20,20),(19,34),(9,17)] := splitPiece (transfer piece554 (by decide) (by decide)) (transfer piece569 (by decide) (by decide))

private theorem piece571 : checked node626 8 none ![(19,29),(20,20),(19,34),(0,17)] := splitPiece (transfer piece553 (by decide) (by decide)) (transfer piece570 (by decide) (by decide))

private theorem piece572 : checked node627 8 (some (0,![(21,27),(13,25),(23,34),(0,11)])) ![(19,29),(20,20),(19,34),(0,17)] := endPiece (transfer piece571 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece573 : checked node10 8 (some (0,![(21,27),(13,25),(23,34),(0,11)])) ![(19,29),(9,29),(20,20),(0,17)] := by decide

private theorem piece574 : checked node628 9 none ![(22,25),(17,21),(27,34),(0,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece530 (by decide) (by decide)
  · exact transfer piece572 (by decide) (by decide)
  · exact transfer piece573 (by decide) (by decide)
  · trivial

private theorem piece575 : checked node629 9 none ![(18,25),(17,21),(27,34),(0,4)] := splitPiece (transfer piece529 (by decide) (by decide)) (transfer piece574 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece576 : checked node636 9 none ![(18,21),(17,21),(27,34),(5,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece577 : checked node638 8 (some (0,![(21,27),(13,25),(23,34),(0,15)])) ![(20,20),(9,29),(19,34),(0,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece578 : checked node0 8 none ![(19,29),(20,20),(19,26),(0,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece579 : checked node272 8 none ![(19,21),(20,20),(27,30),(3,5)] := by decide

private theorem piece580 : checked node639 8 none ![(19,21),(20,20),(27,30),(0,5)] := splitPiece (transfer piece532 (by decide) (by decide)) (transfer piece579 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece581 : checked node278 8 none ![(22,24),(20,20),(27,30),(0,5)] := by decide

private theorem piece582 : checked node640 8 none ![(19,24),(20,20),(27,30),(0,5)] := splitPiece (transfer piece580 (by decide) (by decide)) (transfer piece581 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece583 : checked node285 8 none ![(19,21),(20,20),(31,34),(3,5)] := by decide

private theorem piece584 : checked node641 8 none ![(19,21),(20,20),(31,34),(0,5)] := splitPiece (transfer piece537 (by decide) (by decide)) (transfer piece583 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece585 : checked node286 8 none ![(22,24),(20,20),(31,34),(0,5)] := by decide

private theorem piece586 : checked node642 8 none ![(19,24),(20,20),(31,34),(0,5)] := splitPiece (transfer piece584 (by decide) (by decide)) (transfer piece585 (by decide) (by decide))

private theorem piece587 : checked node643 8 none ![(19,24),(20,20),(27,34),(0,5)] := splitPiece (transfer piece582 (by decide) (by decide)) (transfer piece586 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece588 : checked node644 8 none ![(19,21),(20,20),(27,30),(6,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece589 : checked node645 8 none ![(19,21),(20,20),(27,30),(9,10)] := by decide

private theorem piece590 : checked node646 8 none ![(19,21),(20,20),(27,30),(6,10)] := splitPiece (transfer piece588 (by decide) (by decide)) (transfer piece589 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece591 : checked node312 8 none ![(22,24),(20,20),(27,30),(6,10)] := by decide

private theorem piece592 : checked node647 8 none ![(19,24),(20,20),(27,30),(6,10)] := splitPiece (transfer piece590 (by decide) (by decide)) (transfer piece591 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece593 : checked node648 8 none ![(19,21),(20,20),(31,34),(6,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece594 : checked node649 8 none ![(19,21),(20,20),(31,34),(9,10)] := by decide

private theorem piece595 : checked node650 8 none ![(19,21),(20,20),(31,34),(6,10)] := splitPiece (transfer piece593 (by decide) (by decide)) (transfer piece594 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece596 : checked node325 8 none ![(22,24),(20,20),(31,34),(6,10)] := by decide

private theorem piece597 : checked node651 8 none ![(19,24),(20,20),(31,34),(6,10)] := splitPiece (transfer piece595 (by decide) (by decide)) (transfer piece596 (by decide) (by decide))

private theorem piece598 : checked node652 8 none ![(19,24),(20,20),(27,34),(6,10)] := splitPiece (transfer piece592 (by decide) (by decide)) (transfer piece597 (by decide) (by decide))

private theorem piece599 : checked node653 8 none ![(19,24),(20,20),(27,34),(0,10)] := splitPiece (transfer piece587 (by decide) (by decide)) (transfer piece598 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece600 : checked node658 8 none ![(25,29),(20,20),(27,34),(0,10)] := by decide

private theorem piece601 : checked node659 8 none ![(19,29),(20,20),(27,34),(0,10)] := splitPiece (transfer piece599 (by decide) (by decide)) (transfer piece600 (by decide) (by decide))

private theorem piece602 : checked node660 8 none ![(19,29),(20,20),(19,34),(0,10)] := splitPiece (transfer piece578 (by decide) (by decide)) (transfer piece601 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece603 : checked node661 8 none ![(19,29),(20,20),(19,26),(11,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece604 : checked node664 8 none ![(19,24),(20,20),(27,30),(11,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece605 : checked node667 8 none ![(19,24),(20,20),(31,34),(11,16)] := by decide

private theorem piece606 : checked node668 8 none ![(19,24),(20,20),(27,34),(11,16)] := splitPiece (transfer piece604 (by decide) (by decide)) (transfer piece605 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece607 : checked node1 8 none ![(19,24),(20,20),(27,34),(17,21)] := by decide

private theorem piece608 : checked node669 8 none ![(19,24),(20,20),(27,34),(11,21)] := splitPiece (transfer piece606 (by decide) (by decide)) (transfer piece607 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece609 : checked node670 8 none ![(25,29),(20,20),(27,34),(11,21)] := by decide

private theorem piece610 : checked node671 8 none ![(19,29),(20,20),(27,34),(11,21)] := splitPiece (transfer piece608 (by decide) (by decide)) (transfer piece609 (by decide) (by decide))

private theorem piece611 : checked node672 8 none ![(19,29),(20,20),(19,34),(11,21)] := splitPiece (transfer piece603 (by decide) (by decide)) (transfer piece610 (by decide) (by decide))

private theorem piece612 : checked node673 8 none ![(19,29),(20,20),(19,34),(0,21)] := splitPiece (transfer piece602 (by decide) (by decide)) (transfer piece611 (by decide) (by decide))

private theorem piece613 : checked node674 8 (some (0,![(21,27),(13,25),(23,34),(0,15)])) ![(19,29),(20,20),(19,34),(0,21)] := endPiece (transfer piece612 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece614 : checked node679 8 (some (0,![(21,27),(13,25),(23,34),(0,15)])) ![(19,29),(9,29),(20,20),(0,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece615 : checked node14 8 (some (0,![(21,27),(13,25),(23,34),(0,15)])) ![(19,29),(9,29),(19,34),(20,20)] := by decide

private theorem piece616 : checked node680 9 none ![(22,25),(17,21),(27,34),(5,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece577 (by decide) (by decide)
  · exact transfer piece613 (by decide) (by decide)
  · exact transfer piece614 (by decide) (by decide)
  · exact transfer piece615 (by decide) (by decide)

private theorem piece617 : checked node681 9 none ![(18,25),(17,21),(27,34),(5,8)] := splitPiece (transfer piece576 (by decide) (by decide)) (transfer piece616 (by decide) (by decide))

private theorem piece618 : checked node682 9 none ![(18,25),(17,21),(27,34),(0,8)] := splitPiece (transfer piece575 (by decide) (by decide)) (transfer piece617 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece619 : checked node239 9 none ![(18,25),(22,25),(27,34),(0,8)] := by decide

private theorem piece620 : checked node683 9 none ![(18,25),(17,25),(27,34),(0,8)] := splitPiece (transfer piece618 (by decide) (by decide)) (transfer piece619 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece621 : checked node693 9 none ![(26,33),(17,25),(27,34),(0,8)] := by decide

private theorem piece622 : checked node694 9 none ![(18,33),(17,25),(27,34),(0,8)] := splitPiece (transfer piece620 (by decide) (by decide)) (transfer piece621 (by decide) (by decide))

private theorem piece623 : checked node695 9 none ![(18,33),(17,25),(18,34),(0,8)] := splitPiece (transfer piece528 (by decide) (by decide)) (transfer piece622 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece624 : checked node700 9 none ![(18,33),(26,33),(18,34),(0,8)] := by decide

private theorem piece625 : checked node701 9 none ![(18,33),(17,33),(18,34),(0,8)] := splitPiece (transfer piece623 (by decide) (by decide)) (transfer piece624 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece626 : checked node0 9 none ![(18,33),(17,25),(18,26),(9,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece627 : checked node702 9 none ![(18,21),(17,21),(27,34),(9,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece628 : checked node638 8 (some (0,![(21,27),(13,25),(23,34),(1,21)])) ![(20,20),(9,29),(19,34),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece629 : checked node0 8 none ![(19,29),(20,20),(19,26),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece630 : checked node251 8 none ![(19,21),(20,20),(27,28),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece631 : checked node251 8 none ![(19,21),(20,20),(29,30),(0,3)] := by decide

private theorem piece632 : checked node252 8 none ![(19,21),(20,20),(27,30),(0,3)] := splitPiece (transfer piece630 (by decide) (by decide)) (transfer piece631 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece633 : checked node264 8 none ![(22,24),(20,20),(27,30),(0,3)] := by decide

private theorem piece634 : checked node265 8 none ![(19,24),(20,20),(27,30),(0,3)] := splitPiece (transfer piece632 (by decide) (by decide)) (transfer piece633 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece635 : checked node279 8 none ![(19,24),(20,20),(27,30),(4,6)] := by decide

private theorem piece636 : checked node280 8 none ![(19,24),(20,20),(27,30),(0,6)] := splitPiece (transfer piece634 (by decide) (by decide)) (transfer piece635 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece637 : checked node251 8 none ![(19,21),(20,20),(31,32),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece638 : checked node251 8 none ![(19,21),(20,20),(33,34),(0,3)] := by decide

private theorem piece639 : checked node281 8 none ![(19,21),(20,20),(31,34),(0,3)] := splitPiece (transfer piece637 (by decide) (by decide)) (transfer piece638 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece640 : checked node283 8 none ![(22,24),(20,20),(31,34),(0,3)] := by decide

private theorem piece641 : checked node284 8 none ![(19,24),(20,20),(31,34),(0,3)] := splitPiece (transfer piece639 (by decide) (by decide)) (transfer piece640 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece642 : checked node287 8 none ![(19,24),(20,20),(31,34),(4,6)] := by decide

private theorem piece643 : checked node288 8 none ![(19,24),(20,20),(31,34),(0,6)] := splitPiece (transfer piece641 (by decide) (by decide)) (transfer piece642 (by decide) (by decide))

private theorem piece644 : checked node289 8 none ![(19,24),(20,20),(27,34),(0,6)] := splitPiece (transfer piece636 (by decide) (by decide)) (transfer piece643 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece645 : checked node278 8 none ![(25,29),(20,20),(27,34),(0,6)] := by decide

private theorem piece646 : checked node290 8 none ![(19,29),(20,20),(27,34),(0,6)] := splitPiece (transfer piece644 (by decide) (by decide)) (transfer piece645 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece647 : checked node307 8 none ![(19,21),(20,20),(27,28),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece648 : checked node307 8 none ![(19,21),(20,20),(29,30),(7,10)] := by decide

private theorem piece649 : checked node308 8 none ![(19,21),(20,20),(27,30),(7,10)] := splitPiece (transfer piece647 (by decide) (by decide)) (transfer piece648 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece650 : checked node312 8 none ![(22,24),(20,20),(27,30),(7,10)] := by decide

private theorem piece651 : checked node313 8 none ![(19,24),(20,20),(27,30),(7,10)] := splitPiece (transfer piece649 (by decide) (by decide)) (transfer piece650 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece652 : checked node322 8 none ![(19,24),(20,20),(27,30),(11,13)] := by decide

private theorem piece653 : checked node323 8 none ![(19,24),(20,20),(27,30),(7,13)] := splitPiece (transfer piece651 (by decide) (by decide)) (transfer piece652 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece654 : checked node307 8 none ![(19,21),(20,20),(31,32),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece655 : checked node307 8 none ![(19,21),(20,20),(33,34),(7,10)] := by decide

private theorem piece656 : checked node324 8 none ![(19,21),(20,20),(31,34),(7,10)] := splitPiece (transfer piece654 (by decide) (by decide)) (transfer piece655 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece657 : checked node325 8 none ![(22,24),(20,20),(31,34),(7,10)] := by decide

private theorem piece658 : checked node326 8 none ![(19,24),(20,20),(31,34),(7,10)] := splitPiece (transfer piece656 (by decide) (by decide)) (transfer piece657 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece659 : checked node329 8 none ![(19,24),(20,20),(31,34),(11,13)] := by decide

private theorem piece660 : checked node330 8 none ![(19,24),(20,20),(31,34),(7,13)] := splitPiece (transfer piece658 (by decide) (by decide)) (transfer piece659 (by decide) (by decide))

private theorem piece661 : checked node331 8 none ![(19,24),(20,20),(27,34),(7,13)] := splitPiece (transfer piece653 (by decide) (by decide)) (transfer piece660 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece662 : checked node321 8 none ![(25,29),(20,20),(27,34),(7,13)] := by decide

private theorem piece663 : checked node332 8 none ![(19,29),(20,20),(27,34),(7,13)] := splitPiece (transfer piece661 (by decide) (by decide)) (transfer piece662 (by decide) (by decide))

private theorem piece664 : checked node333 8 none ![(19,29),(20,20),(27,34),(0,13)] := splitPiece (transfer piece646 (by decide) (by decide)) (transfer piece663 (by decide) (by decide))

private theorem piece665 : checked node334 8 none ![(19,29),(20,20),(19,34),(0,13)] := splitPiece (transfer piece629 (by decide) (by decide)) (transfer piece664 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece666 : checked node1 8 none ![(19,29),(20,20),(19,34),(14,27)] := by decide

private theorem piece667 : checked node703 8 none ![(19,29),(20,20),(19,34),(0,27)] := splitPiece (transfer piece665 (by decide) (by decide)) (transfer piece666 (by decide) (by decide))

private theorem piece668 : checked node704 8 (some (0,![(21,27),(13,25),(23,34),(1,21)])) ![(19,29),(20,20),(19,34),(0,27)] := endPiece (transfer piece667 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece669 : checked node267 8 (some (0,![(21,27),(13,25),(23,34),(1,21)])) ![(19,29),(9,29),(20,20),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece670 : checked node14 8 (some (0,![(21,27),(13,25),(23,34),(1,21)])) ![(19,29),(9,29),(19,34),(20,20)] := by decide

private theorem piece671 : checked node705 9 none ![(22,25),(17,21),(27,34),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece628 (by decide) (by decide)
  · exact transfer piece668 (by decide) (by decide)
  · exact transfer piece669 (by decide) (by decide)
  · exact transfer piece670 (by decide) (by decide)

private theorem piece672 : checked node706 9 none ![(18,25),(17,21),(27,34),(9,13)] := splitPiece (transfer piece627 (by decide) (by decide)) (transfer piece671 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece673 : checked node1 9 none ![(18,25),(17,21),(27,34),(14,17)] := by decide

private theorem piece674 : checked node707 9 none ![(18,25),(17,21),(27,34),(9,17)] := splitPiece (transfer piece672 (by decide) (by decide)) (transfer piece673 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece675 : checked node239 9 none ![(18,25),(22,25),(27,34),(9,17)] := by decide

private theorem piece676 : checked node708 9 none ![(18,25),(17,25),(27,34),(9,17)] := splitPiece (transfer piece674 (by decide) (by decide)) (transfer piece675 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece677 : checked node709 9 none ![(26,33),(17,25),(27,34),(9,17)] := by decide

private theorem piece678 : checked node710 9 none ![(18,33),(17,25),(27,34),(9,17)] := splitPiece (transfer piece676 (by decide) (by decide)) (transfer piece677 (by decide) (by decide))

private theorem piece679 : checked node711 9 none ![(18,33),(17,25),(18,34),(9,17)] := splitPiece (transfer piece626 (by decide) (by decide)) (transfer piece678 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece680 : checked node262 9 none ![(18,33),(26,33),(18,34),(9,17)] := by decide

private theorem piece681 : checked node712 9 none ![(18,33),(17,33),(18,34),(9,17)] := splitPiece (transfer piece679 (by decide) (by decide)) (transfer piece680 (by decide) (by decide))

private theorem piece682 : checked node713 9 none ![(18,33),(17,33),(18,34),(0,17)] := splitPiece (transfer piece625 (by decide) (by decide)) (transfer piece681 (by decide) (by decide))

private theorem piece683 : checked node714 9 none ![(1,33),(17,33),(18,34),(0,17)] := splitPiece (transfer piece527 (by decide) (by decide)) (transfer piece682 (by decide) (by decide))

private theorem piece684 : checked node715 9 none ![(1,33),(17,33),(1,34),(0,17)] := splitPiece (transfer piece526 (by decide) (by decide)) (transfer piece683 (by decide) (by decide))

private theorem piece685 : checked node716 9 none ![(1,33),(0,33),(1,34),(0,17)] := splitPiece (transfer piece525 (by decide) (by decide)) (transfer piece684 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece686 : checked node719 9 none ![(1,9),(0,16),(1,17),(18,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece687 : checked node722 9 none ![(10,17),(0,8),(1,9),(18,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece688 : checked node723 9 none ![(10,13),(0,4),(10,13),(18,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece689 : checked node0 9 none ![(10,13),(0,2),(14,17),(18,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece690 : checked node725 8 (some (0,![(9,13),(0,5),(11,21),(13,29)])) ![(14,14),(0,9),(7,25),(7,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece691 : checked node0 8 none ![(7,15),(0,9),(14,14),(7,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece692 : checked node41 8 none ![(7,11),(0,4),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece693 : checked node47 8 none ![(12,15),(0,4),(14,14),(21,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece694 : checked node59 8 none ![(12,15),(0,4),(14,14),(25,27)] := by decide

private theorem piece695 : checked node60 8 none ![(12,15),(0,4),(14,14),(21,27)] := splitPiece (transfer piece693 (by decide) (by decide)) (transfer piece694 (by decide) (by decide))

private theorem piece696 : checked node61 8 none ![(7,15),(0,4),(14,14),(21,27)] := splitPiece (transfer piece692 (by decide) (by decide)) (transfer piece695 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece697 : checked node66 8 none ![(7,15),(5,9),(14,14),(21,27)] := by decide

private theorem piece698 : checked node67 8 none ![(7,15),(0,9),(14,14),(21,27)] := splitPiece (transfer piece696 (by decide) (by decide)) (transfer piece697 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece699 : checked node71 8 none ![(7,11),(0,4),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece700 : checked node77 8 none ![(12,15),(0,4),(14,14),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece701 : checked node87 8 none ![(12,15),(0,4),(14,14),(32,34)] := by decide

private theorem piece702 : checked node88 8 none ![(12,15),(0,4),(14,14),(28,34)] := splitPiece (transfer piece700 (by decide) (by decide)) (transfer piece701 (by decide) (by decide))

private theorem piece703 : checked node89 8 none ![(7,15),(0,4),(14,14),(28,34)] := splitPiece (transfer piece699 (by decide) (by decide)) (transfer piece702 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece704 : checked node94 8 none ![(7,15),(5,9),(14,14),(28,34)] := by decide

private theorem piece705 : checked node95 8 none ![(7,15),(0,9),(14,14),(28,34)] := splitPiece (transfer piece703 (by decide) (by decide)) (transfer piece704 (by decide) (by decide))

private theorem piece706 : checked node96 8 none ![(7,15),(0,9),(14,14),(21,34)] := splitPiece (transfer piece698 (by decide) (by decide)) (transfer piece705 (by decide) (by decide))

private theorem piece707 : checked node726 8 none ![(7,15),(0,9),(14,14),(7,34)] := splitPiece (transfer piece691 (by decide) (by decide)) (transfer piece706 (by decide) (by decide))

private theorem piece708 : checked node727 8 (some (0,![(9,13),(0,5),(11,21),(13,29)])) ![(7,15),(0,9),(14,14),(7,34)] := endPiece (transfer piece707 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece709 : checked node10 8 (some (0,![(9,13),(0,5),(11,21),(13,29)])) ![(7,15),(0,9),(7,25),(14,14)] := by decide

private theorem piece710 : checked node728 9 none ![(10,11),(0,2),(14,17),(21,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece690 (by decide) (by decide)
  · trivial
  · exact transfer piece708 (by decide) (by decide)
  · exact transfer piece709 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece711 : checked node729 9 none ![(12,13),(0,2),(14,17),(21,22)] := by decide

private theorem piece712 : checked node730 9 none ![(10,13),(0,2),(14,17),(21,22)] := splitPiece (transfer piece710 (by decide) (by decide)) (transfer piece711 (by decide) (by decide))

private theorem piece713 : checked node731 9 none ![(10,13),(0,2),(14,17),(18,22)] := splitPiece (transfer piece689 (by decide) (by decide)) (transfer piece712 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece714 : checked node0 9 none ![(10,13),(3,4),(14,17),(18,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece715 : checked node725 8 (some (0,![(9,13),(0,7),(11,21),(13,29)])) ![(14,14),(0,11),(7,25),(7,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece716 : checked node0 8 none ![(7,15),(0,11),(14,14),(7,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece717 : checked node62 8 none ![(7,11),(0,5),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece718 : checked node47 8 none ![(12,15),(0,5),(14,14),(21,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece719 : checked node59 8 none ![(12,15),(0,5),(14,14),(25,27)] := by decide

private theorem piece720 : checked node60 8 none ![(12,15),(0,5),(14,14),(21,27)] := splitPiece (transfer piece718 (by decide) (by decide)) (transfer piece719 (by decide) (by decide))

private theorem piece721 : checked node106 8 none ![(7,15),(0,5),(14,14),(21,27)] := splitPiece (transfer piece717 (by decide) (by decide)) (transfer piece720 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece722 : checked node110 8 none ![(7,15),(6,11),(14,14),(21,27)] := by decide

private theorem piece723 : checked node111 8 none ![(7,15),(0,11),(14,14),(21,27)] := splitPiece (transfer piece721 (by decide) (by decide)) (transfer piece722 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece724 : checked node90 8 none ![(7,11),(0,5),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece725 : checked node77 8 none ![(12,15),(0,5),(14,14),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece726 : checked node87 8 none ![(12,15),(0,5),(14,14),(32,34)] := by decide

private theorem piece727 : checked node88 8 none ![(12,15),(0,5),(14,14),(28,34)] := splitPiece (transfer piece725 (by decide) (by decide)) (transfer piece726 (by decide) (by decide))

private theorem piece728 : checked node112 8 none ![(7,15),(0,5),(14,14),(28,34)] := splitPiece (transfer piece724 (by decide) (by decide)) (transfer piece727 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece729 : checked node116 8 none ![(7,15),(6,11),(14,14),(28,34)] := by decide

private theorem piece730 : checked node117 8 none ![(7,15),(0,11),(14,14),(28,34)] := splitPiece (transfer piece728 (by decide) (by decide)) (transfer piece729 (by decide) (by decide))

private theorem piece731 : checked node118 8 none ![(7,15),(0,11),(14,14),(21,34)] := splitPiece (transfer piece723 (by decide) (by decide)) (transfer piece730 (by decide) (by decide))

private theorem piece732 : checked node732 8 none ![(7,15),(0,11),(14,14),(7,34)] := splitPiece (transfer piece716 (by decide) (by decide)) (transfer piece731 (by decide) (by decide))

private theorem piece733 : checked node733 8 (some (0,![(9,13),(0,7),(11,21),(13,29)])) ![(7,15),(0,11),(14,14),(7,34)] := endPiece (transfer piece732 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece734 : checked node10 8 (some (0,![(9,13),(0,7),(11,21),(13,29)])) ![(7,15),(0,11),(7,25),(14,14)] := by decide

private theorem piece735 : checked node734 9 none ![(10,11),(3,4),(14,17),(21,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece715 (by decide) (by decide)
  · trivial
  · exact transfer piece733 (by decide) (by decide)
  · exact transfer piece734 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece736 : checked node729 9 none ![(12,13),(3,4),(14,17),(21,22)] := by decide

private theorem piece737 : checked node735 9 none ![(10,13),(3,4),(14,17),(21,22)] := splitPiece (transfer piece735 (by decide) (by decide)) (transfer piece736 (by decide) (by decide))

private theorem piece738 : checked node736 9 none ![(10,13),(3,4),(14,17),(18,22)] := splitPiece (transfer piece714 (by decide) (by decide)) (transfer piece737 (by decide) (by decide))

private theorem piece739 : checked node737 9 none ![(10,13),(0,4),(14,17),(18,22)] := splitPiece (transfer piece713 (by decide) (by decide)) (transfer piece738 (by decide) (by decide))

private theorem piece740 : checked node738 9 none ![(10,13),(0,4),(10,17),(18,22)] := splitPiece (transfer piece688 (by decide) (by decide)) (transfer piece739 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece741 : checked node741 9 none ![(14,17),(0,4),(10,17),(18,22)] := by decide

private theorem piece742 : checked node742 9 none ![(10,17),(0,4),(10,17),(18,22)] := splitPiece (transfer piece740 (by decide) (by decide)) (transfer piece741 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece743 : checked node747 9 none ![(10,13),(0,4),(10,13),(23,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece744 : checked node725 8 (some (0,![(9,13),(0,5),(11,21),(15,33)])) ![(14,14),(0,9),(7,25),(9,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece745 : checked node39 8 none ![(7,15),(0,9),(14,14),(9,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece746 : checked node753 8 none ![(7,15),(0,4),(14,14),(16,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece747 : checked node757 8 none ![(7,15),(5,9),(14,14),(16,21)] := by decide

private theorem piece748 : checked node758 8 none ![(7,15),(0,9),(14,14),(16,21)] := splitPiece (transfer piece746 (by decide) (by decide)) (transfer piece747 (by decide) (by decide))

private theorem piece749 : checked node759 8 none ![(7,15),(0,9),(14,14),(9,21)] := splitPiece (transfer piece745 (by decide) (by decide)) (transfer piece748 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece750 : checked node764 8 none ![(7,11),(0,4),(14,14),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece751 : checked node770 8 none ![(12,15),(0,4),(14,14),(22,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece752 : checked node779 8 none ![(12,15),(0,4),(14,14),(26,28)] := by decide

private theorem piece753 : checked node780 8 none ![(12,15),(0,4),(14,14),(22,28)] := splitPiece (transfer piece751 (by decide) (by decide)) (transfer piece752 (by decide) (by decide))

private theorem piece754 : checked node781 8 none ![(7,15),(0,4),(14,14),(22,28)] := splitPiece (transfer piece750 (by decide) (by decide)) (transfer piece753 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece755 : checked node782 8 none ![(7,11),(5,9),(14,14),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece756 : checked node785 8 none ![(12,15),(5,9),(14,14),(22,28)] := by decide

private theorem piece757 : checked node786 8 none ![(7,15),(5,9),(14,14),(22,28)] := splitPiece (transfer piece755 (by decide) (by decide)) (transfer piece756 (by decide) (by decide))

private theorem piece758 : checked node787 8 none ![(7,15),(0,9),(14,14),(22,28)] := splitPiece (transfer piece754 (by decide) (by decide)) (transfer piece757 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece759 : checked node71 8 none ![(7,11),(0,4),(14,14),(29,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece760 : checked node77 8 none ![(12,15),(0,4),(14,14),(29,31)] := by decide

private theorem piece761 : checked node88 8 none ![(12,15),(0,4),(14,14),(29,34)] := splitPiece (transfer piece760 (by decide) (by decide)) (transfer piece701 (by decide) (by decide))

private theorem piece762 : checked node89 8 none ![(7,15),(0,4),(14,14),(29,34)] := splitPiece (transfer piece759 (by decide) (by decide)) (transfer piece761 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece763 : checked node94 8 none ![(7,15),(5,9),(14,14),(29,34)] := by decide

private theorem piece764 : checked node95 8 none ![(7,15),(0,9),(14,14),(29,34)] := splitPiece (transfer piece762 (by decide) (by decide)) (transfer piece763 (by decide) (by decide))

private theorem piece765 : checked node788 8 none ![(7,15),(0,9),(14,14),(22,34)] := splitPiece (transfer piece758 (by decide) (by decide)) (transfer piece764 (by decide) (by decide))

private theorem piece766 : checked node789 8 none ![(7,15),(0,9),(14,14),(9,34)] := splitPiece (transfer piece749 (by decide) (by decide)) (transfer piece765 (by decide) (by decide))

private theorem piece767 : checked node790 8 (some (0,![(9,13),(0,5),(11,21),(15,33)])) ![(7,15),(0,9),(14,14),(9,34)] := endPiece (transfer piece766 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece768 : checked node10 8 (some (0,![(9,13),(0,5),(11,21),(15,33)])) ![(7,15),(0,9),(7,25),(14,14)] := by decide

private theorem piece769 : checked node791 9 none ![(10,11),(0,2),(14,17),(23,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece744 (by decide) (by decide)
  · trivial
  · exact transfer piece767 (by decide) (by decide)
  · exact transfer piece768 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece770 : checked node795 9 none ![(12,13),(0,2),(14,17),(23,26)] := by decide

private theorem piece771 : checked node796 9 none ![(10,13),(0,2),(14,17),(23,26)] := splitPiece (transfer piece769 (by decide) (by decide)) (transfer piece770 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece772 : checked node725 8 (some (0,![(9,13),(0,7),(11,21),(15,33)])) ![(14,14),(0,11),(7,25),(9,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece773 : checked node39 8 none ![(7,15),(0,11),(14,14),(9,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece774 : checked node799 8 none ![(7,15),(0,5),(14,14),(16,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece775 : checked node801 8 none ![(7,15),(6,11),(14,14),(16,21)] := by decide

private theorem piece776 : checked node802 8 none ![(7,15),(0,11),(14,14),(16,21)] := splitPiece (transfer piece774 (by decide) (by decide)) (transfer piece775 (by decide) (by decide))

private theorem piece777 : checked node803 8 none ![(7,15),(0,11),(14,14),(9,21)] := splitPiece (transfer piece773 (by decide) (by decide)) (transfer piece776 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece778 : checked node782 8 none ![(7,11),(0,5),(14,14),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece779 : checked node770 8 none ![(12,15),(0,5),(14,14),(22,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece780 : checked node779 8 none ![(12,15),(0,5),(14,14),(26,28)] := by decide

private theorem piece781 : checked node780 8 none ![(12,15),(0,5),(14,14),(22,28)] := splitPiece (transfer piece779 (by decide) (by decide)) (transfer piece780 (by decide) (by decide))

private theorem piece782 : checked node804 8 none ![(7,15),(0,5),(14,14),(22,28)] := splitPiece (transfer piece778 (by decide) (by decide)) (transfer piece781 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece783 : checked node782 8 none ![(7,11),(6,11),(14,14),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece784 : checked node807 8 none ![(12,15),(6,11),(14,14),(22,28)] := by decide

private theorem piece785 : checked node808 8 none ![(7,15),(6,11),(14,14),(22,28)] := splitPiece (transfer piece783 (by decide) (by decide)) (transfer piece784 (by decide) (by decide))

private theorem piece786 : checked node809 8 none ![(7,15),(0,11),(14,14),(22,28)] := splitPiece (transfer piece782 (by decide) (by decide)) (transfer piece785 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece787 : checked node90 8 none ![(7,11),(0,5),(14,14),(29,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece788 : checked node144 8 none ![(12,15),(0,2),(14,14),(29,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece789 : checked node144 8 none ![(12,15),(3,5),(14,14),(29,34)] := by decide

private theorem piece790 : checked node810 8 none ![(12,15),(0,5),(14,14),(29,34)] := splitPiece (transfer piece788 (by decide) (by decide)) (transfer piece789 (by decide) (by decide))

private theorem piece791 : checked node811 8 none ![(7,15),(0,5),(14,14),(29,34)] := splitPiece (transfer piece787 (by decide) (by decide)) (transfer piece790 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece792 : checked node813 8 none ![(7,15),(6,11),(14,14),(29,34)] := by decide

private theorem piece793 : checked node814 8 none ![(7,15),(0,11),(14,14),(29,34)] := splitPiece (transfer piece791 (by decide) (by decide)) (transfer piece792 (by decide) (by decide))

private theorem piece794 : checked node815 8 none ![(7,15),(0,11),(14,14),(22,34)] := splitPiece (transfer piece786 (by decide) (by decide)) (transfer piece793 (by decide) (by decide))

private theorem piece795 : checked node816 8 none ![(7,15),(0,11),(14,14),(9,34)] := splitPiece (transfer piece777 (by decide) (by decide)) (transfer piece794 (by decide) (by decide))

private theorem piece796 : checked node817 8 (some (0,![(9,13),(0,7),(11,21),(15,33)])) ![(7,15),(0,11),(14,14),(9,34)] := endPiece (transfer piece795 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece797 : checked node10 8 (some (0,![(9,13),(0,7),(11,21),(15,33)])) ![(7,15),(0,11),(7,25),(14,14)] := by decide

private theorem piece798 : checked node818 9 none ![(10,11),(3,4),(14,17),(23,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece772 (by decide) (by decide)
  · trivial
  · exact transfer piece796 (by decide) (by decide)
  · exact transfer piece797 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece799 : checked node795 9 none ![(12,13),(3,4),(14,17),(23,26)] := by decide

private theorem piece800 : checked node819 9 none ![(10,13),(3,4),(14,17),(23,26)] := splitPiece (transfer piece798 (by decide) (by decide)) (transfer piece799 (by decide) (by decide))

private theorem piece801 : checked node820 9 none ![(10,13),(0,4),(14,17),(23,26)] := splitPiece (transfer piece771 (by decide) (by decide)) (transfer piece800 (by decide) (by decide))

private theorem piece802 : checked node821 9 none ![(10,13),(0,4),(10,17),(23,26)] := splitPiece (transfer piece743 (by decide) (by decide)) (transfer piece801 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece803 : checked node825 9 none ![(14,17),(0,4),(10,17),(23,26)] := by decide

private theorem piece804 : checked node826 9 none ![(10,17),(0,4),(10,17),(23,26)] := splitPiece (transfer piece802 (by decide) (by decide)) (transfer piece803 (by decide) (by decide))

private theorem piece805 : checked node827 9 none ![(10,17),(0,4),(10,17),(18,26)] := splitPiece (transfer piece742 (by decide) (by decide)) (transfer piece804 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece806 : checked node723 9 none ![(10,13),(5,8),(10,13),(18,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece807 : checked node0 9 none ![(10,13),(5,8),(14,17),(18,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece808 : checked node829 8 (some (0,![(9,13),(1,11),(11,21),(13,29)])) ![(14,14),(0,15),(7,25),(7,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece809 : checked node25 8 (some (0,![(9,13),(1,11),(11,21),(13,29)])) ![(7,15),(14,14),(7,25),(7,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece810 : checked node0 8 none ![(7,15),(0,15),(14,14),(7,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece811 : checked node62 8 none ![(7,11),(0,7),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece812 : checked node141 8 none ![(12,15),(0,3),(14,14),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece813 : checked node141 8 none ![(12,15),(4,7),(14,14),(21,27)] := by decide

private theorem piece814 : checked node142 8 none ![(12,15),(0,7),(14,14),(21,27)] := splitPiece (transfer piece812 (by decide) (by decide)) (transfer piece813 (by decide) (by decide))

private theorem piece815 : checked node143 8 none ![(7,15),(0,7),(14,14),(21,27)] := splitPiece (transfer piece811 (by decide) (by decide)) (transfer piece814 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece816 : checked node90 8 none ![(7,11),(0,7),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece817 : checked node144 8 none ![(12,15),(0,3),(14,14),(28,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece818 : checked node144 8 none ![(12,15),(4,7),(14,14),(28,34)] := by decide

private theorem piece819 : checked node145 8 none ![(12,15),(0,7),(14,14),(28,34)] := splitPiece (transfer piece817 (by decide) (by decide)) (transfer piece818 (by decide) (by decide))

private theorem piece820 : checked node146 8 none ![(7,15),(0,7),(14,14),(28,34)] := splitPiece (transfer piece816 (by decide) (by decide)) (transfer piece819 (by decide) (by decide))

private theorem piece821 : checked node147 8 none ![(7,15),(0,7),(14,14),(21,34)] := splitPiece (transfer piece815 (by decide) (by decide)) (transfer piece820 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece822 : checked node1 8 none ![(7,15),(8,15),(14,14),(21,34)] := by decide

private theorem piece823 : checked node182 8 none ![(7,15),(0,15),(14,14),(21,34)] := splitPiece (transfer piece821 (by decide) (by decide)) (transfer piece822 (by decide) (by decide))

private theorem piece824 : checked node830 8 none ![(7,15),(0,15),(14,14),(7,34)] := splitPiece (transfer piece810 (by decide) (by decide)) (transfer piece823 (by decide) (by decide))

private theorem piece825 : checked node831 8 (some (0,![(9,13),(1,11),(11,21),(13,29)])) ![(7,15),(0,15),(14,14),(7,34)] := endPiece (transfer piece824 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece826 : checked node10 8 (some (0,![(9,13),(1,11),(11,21),(13,29)])) ![(7,15),(0,15),(7,25),(14,14)] := by decide

private theorem piece827 : checked node832 9 none ![(10,11),(5,8),(14,17),(21,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece808 (by decide) (by decide)
  · exact transfer piece809 (by decide) (by decide)
  · exact transfer piece825 (by decide) (by decide)
  · exact transfer piece826 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece828 : checked node729 9 none ![(12,13),(5,8),(14,17),(21,22)] := by decide

private theorem piece829 : checked node833 9 none ![(10,13),(5,8),(14,17),(21,22)] := splitPiece (transfer piece827 (by decide) (by decide)) (transfer piece828 (by decide) (by decide))

private theorem piece830 : checked node834 9 none ![(10,13),(5,8),(14,17),(18,22)] := splitPiece (transfer piece807 (by decide) (by decide)) (transfer piece829 (by decide) (by decide))

private theorem piece831 : checked node835 9 none ![(10,13),(5,8),(10,17),(18,22)] := splitPiece (transfer piece806 (by decide) (by decide)) (transfer piece830 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece832 : checked node838 9 none ![(14,17),(5,8),(10,17),(18,22)] := by decide

private theorem piece833 : checked node839 9 none ![(10,17),(5,8),(10,17),(18,22)] := splitPiece (transfer piece831 (by decide) (by decide)) (transfer piece832 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece834 : checked node747 9 none ![(10,13),(5,8),(10,13),(23,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece835 : checked node829 8 (some (0,![(9,13),(1,11),(11,21),(15,33)])) ![(14,14),(0,15),(7,25),(9,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece836 : checked node794 8 (some (0,![(9,13),(1,11),(11,21),(15,33)])) ![(7,15),(14,14),(7,25),(9,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece837 : checked node843 8 none ![(7,15),(0,15),(14,14),(9,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece838 : checked node782 8 none ![(7,11),(0,7),(14,14),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece839 : checked node844 8 none ![(12,15),(0,3),(14,14),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece840 : checked node844 8 none ![(12,15),(4,7),(14,14),(22,28)] := by decide

private theorem piece841 : checked node845 8 none ![(12,15),(0,7),(14,14),(22,28)] := splitPiece (transfer piece839 (by decide) (by decide)) (transfer piece840 (by decide) (by decide))

private theorem piece842 : checked node846 8 none ![(7,15),(0,7),(14,14),(22,28)] := splitPiece (transfer piece838 (by decide) (by decide)) (transfer piece841 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece843 : checked node90 8 none ![(7,11),(0,7),(14,14),(29,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece844 : checked node144 8 none ![(12,15),(0,3),(14,14),(29,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece845 : checked node144 8 none ![(12,15),(4,7),(14,14),(29,34)] := by decide

private theorem piece846 : checked node145 8 none ![(12,15),(0,7),(14,14),(29,34)] := splitPiece (transfer piece844 (by decide) (by decide)) (transfer piece845 (by decide) (by decide))

private theorem piece847 : checked node146 8 none ![(7,15),(0,7),(14,14),(29,34)] := splitPiece (transfer piece843 (by decide) (by decide)) (transfer piece846 (by decide) (by decide))

private theorem piece848 : checked node847 8 none ![(7,15),(0,7),(14,14),(22,34)] := splitPiece (transfer piece842 (by decide) (by decide)) (transfer piece847 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece849 : checked node1 8 none ![(7,15),(8,15),(14,14),(22,34)] := by decide

private theorem piece850 : checked node848 8 none ![(7,15),(0,15),(14,14),(22,34)] := splitPiece (transfer piece848 (by decide) (by decide)) (transfer piece849 (by decide) (by decide))

private theorem piece851 : checked node849 8 none ![(7,15),(0,15),(14,14),(9,34)] := splitPiece (transfer piece837 (by decide) (by decide)) (transfer piece850 (by decide) (by decide))

private theorem piece852 : checked node850 8 (some (0,![(9,13),(1,11),(11,21),(15,33)])) ![(7,15),(0,15),(14,14),(9,34)] := endPiece (transfer piece851 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece853 : checked node10 8 (some (0,![(9,13),(1,11),(11,21),(15,33)])) ![(7,15),(0,15),(7,25),(14,14)] := by decide

private theorem piece854 : checked node851 9 none ![(10,11),(5,8),(14,17),(23,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece835 (by decide) (by decide)
  · exact transfer piece836 (by decide) (by decide)
  · exact transfer piece852 (by decide) (by decide)
  · exact transfer piece853 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece855 : checked node795 9 none ![(12,13),(5,8),(14,17),(23,26)] := by decide

private theorem piece856 : checked node852 9 none ![(10,13),(5,8),(14,17),(23,26)] := splitPiece (transfer piece854 (by decide) (by decide)) (transfer piece855 (by decide) (by decide))

private theorem piece857 : checked node853 9 none ![(10,13),(5,8),(10,17),(23,26)] := splitPiece (transfer piece834 (by decide) (by decide)) (transfer piece856 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece858 : checked node854 9 none ![(14,17),(5,8),(10,17),(23,26)] := by decide

private theorem piece859 : checked node855 9 none ![(10,17),(5,8),(10,17),(23,26)] := splitPiece (transfer piece857 (by decide) (by decide)) (transfer piece858 (by decide) (by decide))

private theorem piece860 : checked node856 9 none ![(10,17),(5,8),(10,17),(18,26)] := splitPiece (transfer piece833 (by decide) (by decide)) (transfer piece859 (by decide) (by decide))

private theorem piece861 : checked node857 9 none ![(10,17),(0,8),(10,17),(18,26)] := splitPiece (transfer piece805 (by decide) (by decide)) (transfer piece860 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece862 : checked node865 9 none ![(10,13),(0,4),(10,13),(27,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece863 : checked node725 8 (some (0,![(9,13),(0,5),(11,21),(19,34)])) ![(14,14),(0,9),(7,25),(13,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece864 : checked node7 8 none ![(7,15),(0,9),(14,14),(13,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece865 : checked node866 8 none ![(7,11),(0,4),(14,14),(19,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece866 : checked node867 8 none ![(12,15),(0,2),(14,14),(19,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece867 : checked node867 8 none ![(12,15),(3,4),(14,14),(19,23)] := by decide

private theorem piece868 : checked node868 8 none ![(12,15),(0,4),(14,14),(19,23)] := splitPiece (transfer piece866 (by decide) (by decide)) (transfer piece867 (by decide) (by decide))

private theorem piece869 : checked node869 8 none ![(7,15),(0,4),(14,14),(19,23)] := splitPiece (transfer piece865 (by decide) (by decide)) (transfer piece868 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece870 : checked node872 8 none ![(7,15),(5,9),(14,14),(19,23)] := by decide

private theorem piece871 : checked node873 8 none ![(7,15),(0,9),(14,14),(19,23)] := splitPiece (transfer piece869 (by decide) (by decide)) (transfer piece870 (by decide) (by decide))

private theorem piece872 : checked node874 8 none ![(7,15),(0,9),(14,14),(13,23)] := splitPiece (transfer piece864 (by decide) (by decide)) (transfer piece871 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece873 : checked node879 8 none ![(7,11),(0,4),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece874 : checked node59 8 none ![(12,15),(0,4),(14,14),(24,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece875 : checked node779 8 none ![(12,15),(0,4),(14,14),(27,29)] := by decide

private theorem piece876 : checked node880 8 none ![(12,15),(0,4),(14,14),(24,29)] := splitPiece (transfer piece874 (by decide) (by decide)) (transfer piece875 (by decide) (by decide))

private theorem piece877 : checked node881 8 none ![(7,15),(0,4),(14,14),(24,29)] := splitPiece (transfer piece873 (by decide) (by decide)) (transfer piece876 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece878 : checked node882 8 none ![(7,11),(5,9),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece879 : checked node883 8 none ![(12,15),(5,9),(14,14),(24,29)] := by decide

private theorem piece880 : checked node884 8 none ![(7,15),(5,9),(14,14),(24,29)] := splitPiece (transfer piece878 (by decide) (by decide)) (transfer piece879 (by decide) (by decide))

private theorem piece881 : checked node885 8 none ![(7,15),(0,9),(14,14),(24,29)] := splitPiece (transfer piece877 (by decide) (by decide)) (transfer piece880 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece882 : checked node889 8 none ![(7,11),(0,4),(14,14),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece883 : checked node899 8 none ![(12,15),(0,2),(14,14),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece884 : checked node899 8 none ![(12,15),(3,4),(14,14),(30,34)] := by decide

private theorem piece885 : checked node900 8 none ![(12,15),(0,4),(14,14),(30,34)] := splitPiece (transfer piece883 (by decide) (by decide)) (transfer piece884 (by decide) (by decide))

private theorem piece886 : checked node901 8 none ![(7,15),(0,4),(14,14),(30,34)] := splitPiece (transfer piece882 (by decide) (by decide)) (transfer piece885 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece887 : checked node905 8 none ![(7,15),(5,9),(14,14),(30,34)] := by decide

private theorem piece888 : checked node906 8 none ![(7,15),(0,9),(14,14),(30,34)] := splitPiece (transfer piece886 (by decide) (by decide)) (transfer piece887 (by decide) (by decide))

private theorem piece889 : checked node907 8 none ![(7,15),(0,9),(14,14),(24,34)] := splitPiece (transfer piece881 (by decide) (by decide)) (transfer piece888 (by decide) (by decide))

private theorem piece890 : checked node908 8 none ![(7,15),(0,9),(14,14),(13,34)] := splitPiece (transfer piece872 (by decide) (by decide)) (transfer piece889 (by decide) (by decide))

private theorem piece891 : checked node909 8 (some (0,![(9,13),(0,5),(11,21),(19,34)])) ![(7,15),(0,9),(14,14),(13,34)] := endPiece (transfer piece890 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece892 : checked node10 8 (some (0,![(9,13),(0,5),(11,21),(19,34)])) ![(7,15),(0,9),(7,25),(14,14)] := by decide

private theorem piece893 : checked node910 9 none ![(10,11),(0,2),(14,17),(27,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece863 (by decide) (by decide)
  · trivial
  · exact transfer piece891 (by decide) (by decide)
  · exact transfer piece892 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece894 : checked node914 9 none ![(12,13),(0,2),(14,17),(27,30)] := by decide

private theorem piece895 : checked node915 9 none ![(10,13),(0,2),(14,17),(27,30)] := splitPiece (transfer piece893 (by decide) (by decide)) (transfer piece894 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece896 : checked node725 8 (some (0,![(9,13),(0,7),(11,21),(19,34)])) ![(14,14),(0,11),(7,25),(13,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece897 : checked node7 8 none ![(7,15),(0,5),(14,14),(13,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece898 : checked node870 8 none ![(7,11),(0,5),(14,14),(19,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece899 : checked node867 8 none ![(12,15),(3,5),(14,14),(19,23)] := by decide

private theorem piece900 : checked node868 8 none ![(12,15),(0,5),(14,14),(19,23)] := splitPiece (transfer piece866 (by decide) (by decide)) (transfer piece899 (by decide) (by decide))

private theorem piece901 : checked node916 8 none ![(7,15),(0,5),(14,14),(19,23)] := splitPiece (transfer piece898 (by decide) (by decide)) (transfer piece900 (by decide) (by decide))

private theorem piece902 : checked node917 8 none ![(7,15),(0,5),(14,14),(13,23)] := splitPiece (transfer piece897 (by decide) (by decide)) (transfer piece901 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece903 : checked node920 8 none ![(7,15),(6,11),(14,14),(13,23)] := by decide

private theorem piece904 : checked node921 8 none ![(7,15),(0,11),(14,14),(13,23)] := splitPiece (transfer piece902 (by decide) (by decide)) (transfer piece903 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece905 : checked node882 8 none ![(7,11),(0,5),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece906 : checked node922 8 none ![(12,15),(0,2),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece907 : checked node922 8 none ![(12,15),(3,5),(14,14),(24,29)] := by decide

private theorem piece908 : checked node923 8 none ![(12,15),(0,5),(14,14),(24,29)] := splitPiece (transfer piece906 (by decide) (by decide)) (transfer piece907 (by decide) (by decide))

private theorem piece909 : checked node924 8 none ![(7,15),(0,5),(14,14),(24,29)] := splitPiece (transfer piece905 (by decide) (by decide)) (transfer piece908 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece910 : checked node903 8 none ![(7,11),(0,5),(14,14),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece911 : checked node899 8 none ![(12,15),(3,5),(14,14),(30,34)] := by decide

private theorem piece912 : checked node900 8 none ![(12,15),(0,5),(14,14),(30,34)] := splitPiece (transfer piece883 (by decide) (by decide)) (transfer piece911 (by decide) (by decide))

private theorem piece913 : checked node925 8 none ![(7,15),(0,5),(14,14),(30,34)] := splitPiece (transfer piece910 (by decide) (by decide)) (transfer piece912 (by decide) (by decide))

private theorem piece914 : checked node926 8 none ![(7,15),(0,5),(14,14),(24,34)] := splitPiece (transfer piece909 (by decide) (by decide)) (transfer piece913 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece915 : checked node882 8 none ![(7,11),(6,11),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece916 : checked node927 8 none ![(12,15),(6,11),(14,14),(24,29)] := by decide

private theorem piece917 : checked node928 8 none ![(7,15),(6,11),(14,14),(24,29)] := splitPiece (transfer piece915 (by decide) (by decide)) (transfer piece916 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece918 : checked node930 8 none ![(7,15),(6,11),(14,14),(30,34)] := by decide

private theorem piece919 : checked node931 8 none ![(7,15),(6,11),(14,14),(24,34)] := splitPiece (transfer piece917 (by decide) (by decide)) (transfer piece918 (by decide) (by decide))

private theorem piece920 : checked node932 8 none ![(7,15),(0,11),(14,14),(24,34)] := splitPiece (transfer piece914 (by decide) (by decide)) (transfer piece919 (by decide) (by decide))

private theorem piece921 : checked node933 8 none ![(7,15),(0,11),(14,14),(13,34)] := splitPiece (transfer piece904 (by decide) (by decide)) (transfer piece920 (by decide) (by decide))

private theorem piece922 : checked node934 8 (some (0,![(9,13),(0,7),(11,21),(19,34)])) ![(7,15),(0,11),(14,14),(13,34)] := endPiece (transfer piece921 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece923 : checked node10 8 (some (0,![(9,13),(0,7),(11,21),(19,34)])) ![(7,15),(0,11),(7,25),(14,14)] := by decide

private theorem piece924 : checked node935 9 none ![(10,11),(3,4),(14,17),(27,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece896 (by decide) (by decide)
  · trivial
  · exact transfer piece922 (by decide) (by decide)
  · exact transfer piece923 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece925 : checked node914 9 none ![(12,13),(3,4),(14,17),(27,30)] := by decide

private theorem piece926 : checked node936 9 none ![(10,13),(3,4),(14,17),(27,30)] := splitPiece (transfer piece924 (by decide) (by decide)) (transfer piece925 (by decide) (by decide))

private theorem piece927 : checked node937 9 none ![(10,13),(0,4),(14,17),(27,30)] := splitPiece (transfer piece895 (by decide) (by decide)) (transfer piece926 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece928 : checked node37 8 (some (0,![(9,13),(0,5),(11,21),(23,34)])) ![(14,14),(0,9),(7,25),(17,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece929 : checked node748 8 none ![(7,11),(0,4),(14,14),(17,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece930 : checked node939 8 none ![(12,15),(0,4),(14,14),(17,21)] := by decide

private theorem piece931 : checked node940 8 none ![(12,15),(0,4),(14,14),(17,25)] := splitPiece (transfer piece930 (by decide) (by decide)) (transfer piece751 (by decide) (by decide))

private theorem piece932 : checked node941 8 none ![(7,15),(0,4),(14,14),(17,25)] := splitPiece (transfer piece929 (by decide) (by decide)) (transfer piece931 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece933 : checked node944 8 none ![(7,15),(5,9),(14,14),(17,25)] := by decide

private theorem piece934 : checked node945 8 none ![(7,15),(0,9),(14,14),(17,25)] := splitPiece (transfer piece932 (by decide) (by decide)) (transfer piece933 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece935 : checked node950 8 none ![(7,11),(0,4),(14,14),(26,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece936 : checked node952 8 none ![(12,15),(0,4),(14,14),(26,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece937 : checked node953 8 none ![(12,15),(0,4),(14,14),(31,34)] := by decide

private theorem piece938 : checked node954 8 none ![(12,15),(0,4),(14,14),(26,34)] := splitPiece (transfer piece936 (by decide) (by decide)) (transfer piece937 (by decide) (by decide))

private theorem piece939 : checked node955 8 none ![(7,15),(0,4),(14,14),(26,34)] := splitPiece (transfer piece935 (by decide) (by decide)) (transfer piece938 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece940 : checked node956 8 none ![(7,11),(5,9),(14,14),(26,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece941 : checked node959 8 none ![(12,15),(5,9),(14,14),(26,34)] := by decide

private theorem piece942 : checked node960 8 none ![(7,15),(5,9),(14,14),(26,34)] := splitPiece (transfer piece940 (by decide) (by decide)) (transfer piece941 (by decide) (by decide))

private theorem piece943 : checked node961 8 none ![(7,15),(0,9),(14,14),(26,34)] := splitPiece (transfer piece939 (by decide) (by decide)) (transfer piece942 (by decide) (by decide))

private theorem piece944 : checked node962 8 none ![(7,15),(0,9),(14,14),(17,34)] := splitPiece (transfer piece934 (by decide) (by decide)) (transfer piece943 (by decide) (by decide))

private theorem piece945 : checked node963 8 (some (0,![(9,13),(0,5),(11,21),(23,34)])) ![(7,15),(0,9),(14,14),(17,34)] := endPiece (transfer piece944 (by decide) (by decide))

private theorem piece946 : checked node964 9 none ![(10,11),(0,2),(14,17),(31,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece928 (by decide) (by decide)
  · trivial
  · exact transfer piece945 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece947 : checked node72 9 none ![(12,13),(0,2),(14,17),(31,34)] := by decide

private theorem piece948 : checked node965 9 none ![(10,13),(0,2),(14,17),(31,34)] := splitPiece (transfer piece946 (by decide) (by decide)) (transfer piece947 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece949 : checked node37 8 (some (0,![(9,13),(0,7),(11,21),(23,34)])) ![(14,14),(0,11),(7,25),(17,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece950 : checked node754 8 none ![(7,11),(0,5),(14,14),(17,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece951 : checked node939 8 none ![(12,15),(0,5),(14,14),(17,21)] := by decide

private theorem piece952 : checked node940 8 none ![(12,15),(0,5),(14,14),(17,25)] := splitPiece (transfer piece951 (by decide) (by decide)) (transfer piece779 (by decide) (by decide))

private theorem piece953 : checked node966 8 none ![(7,15),(0,5),(14,14),(17,25)] := splitPiece (transfer piece950 (by decide) (by decide)) (transfer piece952 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece954 : checked node969 8 none ![(7,15),(6,11),(14,14),(17,25)] := by decide

private theorem piece955 : checked node970 8 none ![(7,15),(0,11),(14,14),(17,25)] := splitPiece (transfer piece953 (by decide) (by decide)) (transfer piece954 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece956 : checked node956 8 none ![(7,11),(0,5),(14,14),(26,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece957 : checked node952 8 none ![(12,15),(0,5),(14,14),(26,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece958 : checked node953 8 none ![(12,15),(0,5),(14,14),(31,34)] := by decide

private theorem piece959 : checked node954 8 none ![(12,15),(0,5),(14,14),(26,34)] := splitPiece (transfer piece957 (by decide) (by decide)) (transfer piece958 (by decide) (by decide))

private theorem piece960 : checked node971 8 none ![(7,15),(0,5),(14,14),(26,34)] := splitPiece (transfer piece956 (by decide) (by decide)) (transfer piece959 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece961 : checked node956 8 none ![(7,11),(6,11),(14,14),(26,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece962 : checked node974 8 none ![(12,15),(6,11),(14,14),(26,34)] := by decide

private theorem piece963 : checked node975 8 none ![(7,15),(6,11),(14,14),(26,34)] := splitPiece (transfer piece961 (by decide) (by decide)) (transfer piece962 (by decide) (by decide))

private theorem piece964 : checked node976 8 none ![(7,15),(0,11),(14,14),(26,34)] := splitPiece (transfer piece960 (by decide) (by decide)) (transfer piece963 (by decide) (by decide))

private theorem piece965 : checked node977 8 none ![(7,15),(0,11),(14,14),(17,34)] := splitPiece (transfer piece955 (by decide) (by decide)) (transfer piece964 (by decide) (by decide))

private theorem piece966 : checked node978 8 (some (0,![(9,13),(0,7),(11,21),(23,34)])) ![(7,15),(0,11),(14,14),(17,34)] := endPiece (transfer piece965 (by decide) (by decide))

private theorem piece967 : checked node979 9 none ![(10,11),(3,4),(14,17),(31,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece949 (by decide) (by decide)
  · trivial
  · exact transfer piece966 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece968 : checked node72 9 none ![(12,13),(3,4),(14,17),(31,34)] := by decide

private theorem piece969 : checked node980 9 none ![(10,13),(3,4),(14,17),(31,34)] := splitPiece (transfer piece967 (by decide) (by decide)) (transfer piece968 (by decide) (by decide))

private theorem piece970 : checked node981 9 none ![(10,13),(0,4),(14,17),(31,34)] := splitPiece (transfer piece948 (by decide) (by decide)) (transfer piece969 (by decide) (by decide))

private theorem piece971 : checked node982 9 none ![(10,13),(0,4),(14,17),(27,34)] := splitPiece (transfer piece927 (by decide) (by decide)) (transfer piece970 (by decide) (by decide))

private theorem piece972 : checked node983 9 none ![(10,13),(0,4),(10,17),(27,34)] := splitPiece (transfer piece862 (by decide) (by decide)) (transfer piece971 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece973 : checked node992 9 none ![(14,17),(0,4),(10,17),(27,34)] := by decide

private theorem piece974 : checked node993 9 none ![(10,17),(0,4),(10,17),(27,34)] := splitPiece (transfer piece972 (by decide) (by decide)) (transfer piece973 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece975 : checked node865 9 none ![(10,13),(5,8),(10,13),(27,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece976 : checked node829 8 (some (0,![(9,13),(1,11),(11,21),(19,34)])) ![(14,14),(0,15),(7,25),(13,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece977 : checked node913 8 (some (0,![(9,13),(1,11),(11,21),(19,34)])) ![(7,15),(14,14),(7,25),(13,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece978 : checked node7 8 none ![(7,15),(0,7),(14,14),(13,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece979 : checked node870 8 none ![(7,11),(0,7),(14,14),(19,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece980 : checked node867 8 none ![(12,15),(0,3),(14,14),(19,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece981 : checked node867 8 none ![(12,15),(4,7),(14,14),(19,23)] := by decide

private theorem piece982 : checked node994 8 none ![(12,15),(0,7),(14,14),(19,23)] := splitPiece (transfer piece980 (by decide) (by decide)) (transfer piece981 (by decide) (by decide))

private theorem piece983 : checked node995 8 none ![(7,15),(0,7),(14,14),(19,23)] := splitPiece (transfer piece979 (by decide) (by decide)) (transfer piece982 (by decide) (by decide))

private theorem piece984 : checked node996 8 none ![(7,15),(0,7),(14,14),(13,23)] := splitPiece (transfer piece978 (by decide) (by decide)) (transfer piece983 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece985 : checked node150 8 none ![(7,15),(8,15),(14,14),(13,23)] := by decide

private theorem piece986 : checked node997 8 none ![(7,15),(0,15),(14,14),(13,23)] := splitPiece (transfer piece984 (by decide) (by decide)) (transfer piece985 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece987 : checked node882 8 none ![(7,11),(0,7),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece988 : checked node922 8 none ![(12,15),(0,3),(14,14),(24,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece989 : checked node922 8 none ![(12,15),(4,7),(14,14),(24,29)] := by decide

private theorem piece990 : checked node998 8 none ![(12,15),(0,7),(14,14),(24,29)] := splitPiece (transfer piece988 (by decide) (by decide)) (transfer piece989 (by decide) (by decide))

private theorem piece991 : checked node999 8 none ![(7,15),(0,7),(14,14),(24,29)] := splitPiece (transfer piece987 (by decide) (by decide)) (transfer piece990 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece992 : checked node903 8 none ![(7,11),(0,7),(14,14),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece993 : checked node899 8 none ![(12,15),(0,3),(14,14),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece994 : checked node899 8 none ![(12,15),(4,7),(14,14),(30,34)] := by decide

private theorem piece995 : checked node1000 8 none ![(12,15),(0,7),(14,14),(30,34)] := splitPiece (transfer piece993 (by decide) (by decide)) (transfer piece994 (by decide) (by decide))

private theorem piece996 : checked node1001 8 none ![(7,15),(0,7),(14,14),(30,34)] := splitPiece (transfer piece992 (by decide) (by decide)) (transfer piece995 (by decide) (by decide))

private theorem piece997 : checked node1002 8 none ![(7,15),(0,7),(14,14),(24,34)] := splitPiece (transfer piece991 (by decide) (by decide)) (transfer piece996 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece998 : checked node1 8 none ![(7,15),(8,15),(14,14),(24,34)] := by decide

private theorem piece999 : checked node1003 8 none ![(7,15),(0,15),(14,14),(24,34)] := splitPiece (transfer piece997 (by decide) (by decide)) (transfer piece998 (by decide) (by decide))

private theorem piece1000 : checked node1004 8 none ![(7,15),(0,15),(14,14),(13,34)] := splitPiece (transfer piece986 (by decide) (by decide)) (transfer piece999 (by decide) (by decide))

private theorem piece1001 : checked node1005 8 (some (0,![(9,13),(1,11),(11,21),(19,34)])) ![(7,15),(0,15),(14,14),(13,34)] := endPiece (transfer piece1000 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1002 : checked node10 8 (some (0,![(9,13),(1,11),(11,21),(19,34)])) ![(7,15),(0,15),(7,25),(14,14)] := by decide

private theorem piece1003 : checked node1006 9 none ![(10,11),(5,8),(14,17),(27,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece976 (by decide) (by decide)
  · exact transfer piece977 (by decide) (by decide)
  · exact transfer piece1001 (by decide) (by decide)
  · exact transfer piece1002 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece1004 : checked node914 9 none ![(12,13),(5,8),(14,17),(27,30)] := by decide

private theorem piece1005 : checked node1007 9 none ![(10,13),(5,8),(14,17),(27,30)] := splitPiece (transfer piece1003 (by decide) (by decide)) (transfer piece1004 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1006 : checked node1009 8 (some (0,![(9,13),(1,11),(11,21),(23,34)])) ![(14,14),(0,15),(7,25),(17,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1007 : checked node14 8 (some (0,![(9,13),(1,11),(11,21),(23,34)])) ![(7,15),(14,14),(7,25),(17,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1008 : checked node754 8 none ![(7,11),(0,7),(14,14),(17,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1009 : checked node1010 8 none ![(12,15),(0,7),(14,14),(17,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1010 : checked node1011 8 none ![(12,15),(0,7),(14,14),(22,25)] := by decide

private theorem piece1011 : checked node1012 8 none ![(12,15),(0,7),(14,14),(17,25)] := splitPiece (transfer piece1009 (by decide) (by decide)) (transfer piece1010 (by decide) (by decide))

private theorem piece1012 : checked node1013 8 none ![(7,15),(0,7),(14,14),(17,25)] := splitPiece (transfer piece1008 (by decide) (by decide)) (transfer piece1011 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1013 : checked node1 8 none ![(7,15),(8,15),(14,14),(17,25)] := by decide

private theorem piece1014 : checked node1014 8 none ![(7,15),(0,15),(14,14),(17,25)] := splitPiece (transfer piece1012 (by decide) (by decide)) (transfer piece1013 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1015 : checked node956 8 none ![(7,11),(0,7),(14,14),(26,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1016 : checked node1015 8 none ![(12,15),(0,7),(14,14),(26,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1017 : checked node1016 8 none ![(12,15),(0,7),(14,14),(31,34)] := by decide

private theorem piece1018 : checked node1017 8 none ![(12,15),(0,7),(14,14),(26,34)] := splitPiece (transfer piece1016 (by decide) (by decide)) (transfer piece1017 (by decide) (by decide))

private theorem piece1019 : checked node1018 8 none ![(7,15),(0,7),(14,14),(26,34)] := splitPiece (transfer piece1015 (by decide) (by decide)) (transfer piece1018 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1020 : checked node1 8 none ![(7,15),(8,15),(14,14),(26,34)] := by decide

private theorem piece1021 : checked node1019 8 none ![(7,15),(0,15),(14,14),(26,34)] := splitPiece (transfer piece1019 (by decide) (by decide)) (transfer piece1020 (by decide) (by decide))

private theorem piece1022 : checked node1020 8 none ![(7,15),(0,15),(14,14),(17,34)] := splitPiece (transfer piece1014 (by decide) (by decide)) (transfer piece1021 (by decide) (by decide))

private theorem piece1023 : checked node1021 8 (some (0,![(9,13),(1,11),(11,21),(23,34)])) ![(7,15),(0,15),(14,14),(17,34)] := endPiece (transfer piece1022 (by decide) (by decide))

private theorem piece1024 : checked node1022 9 none ![(10,11),(5,8),(14,17),(31,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1006 (by decide) (by decide)
  · exact transfer piece1007 (by decide) (by decide)
  · exact transfer piece1023 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece1025 : checked node72 9 none ![(12,13),(5,8),(14,17),(31,34)] := by decide

private theorem piece1026 : checked node1023 9 none ![(10,13),(5,8),(14,17),(31,34)] := splitPiece (transfer piece1024 (by decide) (by decide)) (transfer piece1025 (by decide) (by decide))

private theorem piece1027 : checked node1024 9 none ![(10,13),(5,8),(14,17),(27,34)] := splitPiece (transfer piece1005 (by decide) (by decide)) (transfer piece1026 (by decide) (by decide))

private theorem piece1028 : checked node1025 9 none ![(10,13),(5,8),(10,17),(27,34)] := splitPiece (transfer piece975 (by decide) (by decide)) (transfer piece1027 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1029 : checked node1026 9 none ![(14,17),(5,8),(10,17),(27,34)] := by decide

private theorem piece1030 : checked node1027 9 none ![(10,17),(5,8),(10,17),(27,34)] := splitPiece (transfer piece1028 (by decide) (by decide)) (transfer piece1029 (by decide) (by decide))

private theorem piece1031 : checked node1028 9 none ![(10,17),(0,8),(10,17),(27,34)] := splitPiece (transfer piece974 (by decide) (by decide)) (transfer piece1030 (by decide) (by decide))

private theorem piece1032 : checked node1029 9 none ![(10,17),(0,8),(10,17),(18,34)] := splitPiece (transfer piece861 (by decide) (by decide)) (transfer piece1031 (by decide) (by decide))

private theorem piece1033 : checked node1030 9 none ![(10,17),(0,8),(1,17),(18,34)] := splitPiece (transfer piece687 (by decide) (by decide)) (transfer piece1032 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1034 : checked node1 9 none ![(10,17),(9,16),(1,17),(18,34)] := by decide

private theorem piece1035 : checked node1031 9 none ![(10,17),(0,16),(1,17),(18,34)] := splitPiece (transfer piece1033 (by decide) (by decide)) (transfer piece1034 (by decide) (by decide))

private theorem piece1036 : checked node1032 9 none ![(1,17),(0,16),(1,17),(18,34)] := splitPiece (transfer piece686 (by decide) (by decide)) (transfer piece1035 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1037 : checked node1033 9 none ![(18,33),(0,16),(1,17),(18,34)] := by decide

private theorem piece1038 : checked node1034 9 none ![(1,33),(0,16),(1,17),(18,34)] := splitPiece (transfer piece1036 (by decide) (by decide)) (transfer piece1037 (by decide) (by decide))

private theorem piece1039 : checked node214 8 none ![(8,8),(0,23),(11,34),(5,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece133 (by decide) (by decide)

private theorem piece1040 : checked node215 8 (some (0,![(1,19),(0,19),(15,34),(11,34)])) ![(8,8),(0,23),(11,34),(5,34)] := endPiece (transfer piece1039 (by decide) (by decide))

private theorem piece1041 : checked node381 8 none ![(1,21),(8,8),(11,34),(5,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece230 (by decide) (by decide)

private theorem piece1042 : checked node382 8 (some (0,![(1,19),(0,19),(15,34),(11,34)])) ![(1,21),(8,8),(11,34),(5,34)] := endPiece (transfer piece1041 (by decide) (by decide))

private theorem piece1043 : checked node460 8 (some (0,![(1,19),(0,19),(15,34),(11,34)])) ![(1,21),(0,23),(11,34),(8,8)] := endPiece (transfer piece297 (by decide) (by decide))

private theorem piece1044 : checked node461 9 none ![(1,17),(0,16),(18,34),(18,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1040 (by decide) (by decide)
  · exact transfer piece1042 (by decide) (by decide)
  · trivial
  · exact transfer piece1043 (by decide) (by decide)

private theorem piece1045 : checked node523 8 none ![(26,26),(0,23),(11,34),(5,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece300 (by decide) (by decide)
  · exact transfer piece301 (by decide) (by decide)
  · exact transfer piece399 (by decide) (by decide)

private theorem piece1046 : checked node524 8 (some (0,![(17,33),(0,19),(15,34),(11,34)])) ![(26,26),(0,23),(11,34),(5,34)] := endPiece (transfer piece1045 (by decide) (by decide))

private theorem piece1047 : checked node548 8 none ![(15,33),(0,23),(26,26),(5,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece418 (by decide) (by decide)

private theorem piece1048 : checked node549 8 (some (0,![(17,33),(0,19),(15,34),(11,34)])) ![(15,33),(0,23),(26,26),(5,34)] := endPiece (transfer piece1047 (by decide) (by decide))

private theorem piece1049 : checked node570 8 (some (0,![(17,33),(0,19),(15,34),(11,34)])) ![(15,33),(0,23),(11,34),(26,26)] := endPiece (transfer piece521 (by decide) (by decide))

private theorem piece1050 : checked node571 9 none ![(18,33),(0,16),(18,34),(18,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1046 (by decide) (by decide)
  · trivial
  · exact transfer piece1048 (by decide) (by decide)
  · exact transfer piece1049 (by decide) (by decide)

private theorem piece1051 : checked node572 9 none ![(1,33),(0,16),(18,34),(18,34)] := splitPiece (transfer piece1044 (by decide) (by decide)) (transfer piece1050 (by decide) (by decide))

private theorem piece1052 : checked node1035 9 none ![(1,33),(0,16),(1,34),(18,34)] := splitPiece (transfer piece1038 (by decide) (by decide)) (transfer piece1051 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1053 : checked node1 9 none ![(1,33),(17,33),(1,34),(18,34)] := by decide

private theorem piece1054 : checked node1036 9 none ![(1,33),(0,33),(1,34),(18,34)] := splitPiece (transfer piece1052 (by decide) (by decide)) (transfer piece1053 (by decide) (by decide))

private theorem piece1055 : checked node1037 9 none ![(1,33),(0,33),(1,34),(0,34)] := splitPiece (transfer piece685 (by decide) (by decide)) (transfer piece1054 (by decide) (by decide))

private theorem dead : checked node1037 9 none (cap) := transfer piece1055 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![4,8,8,14] : Fin 4 → ℝ) i) : 2*L ≤ 34*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<17) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node1037 9 dead T (h.shift n0)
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
    U<(17/4:ℝ)*a ∨ U<(17/8:ℝ)*c ∨ U<(17/14:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/34) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric17

end Patrolling
