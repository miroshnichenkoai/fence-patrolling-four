import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace CrossOffset

private def cap : CenteredBox 4 := ![(0,27),(1,27),(1,28),(0,28)]

def pos (i : Fin 1) (j : Fin 15) : ℕ :=
  (#[#[0,60,120,215,290,370,445,525,601,680,756,831,911,990,1066]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[60,150,310,500]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25],
    #[0,0,0,0,0,0,0,0,0,0,3,3,5,5,7,7,9,9,11,11,13,13,13,13,17,17,19,19,21],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28],
    #[5,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28],
    #[9,9,9,11,11,13,13,15,15,17,17,19,19,23,23,23,23,25,25,27,27,28,28,28,28,28,28,28,28],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28,28,28,28,28,28,28,28,28,28,28]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[30,75,155,250]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,1,1,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,17,17,21,21,23,23,25],
    #[0,0,0,0,0,0,0,0,1,1,5,5,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28],
    #[3,5,5,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28],
    #[5,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,23,23,23,23,25,25,27,27,28,28,28,28],
    #[7,9,9,9,9,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28,28,28,28,28]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 14 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 14 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 14 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 9 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 7 ![.empty, node6, node3, node4]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .endState node0

private def node10 : MidTree 4 := .ask 9 ![.empty, .empty, node9, .empty]

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node11]

private def node13 : MidTree 4 := .endState node12

private def node14 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, .empty]

private def node15 : MidTree 4 := .midState node0

private def node16 : MidTree 4 := .ask 8 ![.empty, .empty, node15, .empty]

private def node17 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node18 : MidTree 4 := .split 3 13 node0 node1

private def node19 : MidTree 4 := .split 1 2 node18 node18

private def node20 : MidTree 4 := .split 0 10 node19 node19

private def node21 : MidTree 4 := .split 0 10 node18 node18

private def node22 : MidTree 4 := .split 1 4 node20 node21

private def node23 : MidTree 4 := .split 1 4 node19 node18

private def node24 : MidTree 4 := .split 0 12 node22 node23

private def node25 : MidTree 4 := .split 3 11 node17 node24

private def node26 : MidTree 4 := .split 1 10 node21 node21

private def node27 : MidTree 4 := .split 1 10 node18 node18

private def node28 : MidTree 4 := .split 0 12 node26 node27

private def node29 : MidTree 4 := .split 3 11 node17 node28

private def node30 : MidTree 4 := .split 1 7 node25 node29

private def node31 : MidTree 4 := .split 3 7 node14 node30

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .ask 8 ![.empty, .empty, node32, .empty]

private def node34 : MidTree 4 := .split 0 14 node18 node18

private def node35 : MidTree 4 := .split 1 3 node34 node34

private def node36 : MidTree 4 := .split 1 3 node18 node18

private def node37 : MidTree 4 := .split 0 16 node35 node36

private def node38 : MidTree 4 := .split 3 11 node0 node37

private def node39 : MidTree 4 := .split 1 7 node18 node18

private def node40 : MidTree 4 := .split 0 14 node39 node39

private def node41 : MidTree 4 := .split 0 16 node40 node39

private def node42 : MidTree 4 := .split 3 11 node0 node41

private def node43 : MidTree 4 := .split 1 5 node38 node42

private def node44 : MidTree 4 := .split 3 7 node0 node43

private def node45 : MidTree 4 := .endState node44

private def node46 : MidTree 4 := .ask 10 ![.empty, .empty, node45, .empty]

private def node47 : MidTree 4 := .split 0 19 node36 node36

private def node48 : MidTree 4 := .split 3 11 node17 node47

private def node49 : MidTree 4 := .split 0 19 node39 node39

private def node50 : MidTree 4 := .split 3 11 node17 node49

private def node51 : MidTree 4 := .split 1 5 node48 node50

private def node52 : MidTree 4 := .split 3 7 node14 node51

private def node53 : MidTree 4 := .endState node52

private def node54 : MidTree 4 := .ask 8 ![.empty, .empty, node53, .empty]

private def node55 : MidTree 4 := .split 0 17 node46 node54

private def node56 : MidTree 4 := .split 2 19 node0 node55

private def node57 : MidTree 4 := .split 1 5 node34 node34

private def node58 : MidTree 4 := .split 1 5 node18 node18

private def node59 : MidTree 4 := .split 0 16 node57 node58

private def node60 : MidTree 4 := .split 3 11 node0 node59

private def node61 : MidTree 4 := .split 1 11 node34 node34

private def node62 : MidTree 4 := .split 1 11 node18 node18

private def node63 : MidTree 4 := .split 0 16 node61 node62

private def node64 : MidTree 4 := .split 3 11 node0 node63

private def node65 : MidTree 4 := .split 1 8 node60 node64

private def node66 : MidTree 4 := .split 3 7 node0 node65

private def node67 : MidTree 4 := .endState node66

private def node68 : MidTree 4 := .ask 10 ![.empty, .empty, node67, .empty]

private def node69 : MidTree 4 := .split 0 19 node18 node18

private def node70 : MidTree 4 := .split 1 5 node69 node69

private def node71 : MidTree 4 := .split 3 11 node17 node70

private def node72 : MidTree 4 := .split 0 19 node62 node62

private def node73 : MidTree 4 := .split 3 11 node17 node72

private def node74 : MidTree 4 := .split 1 8 node71 node73

private def node75 : MidTree 4 := .split 3 7 node14 node74

private def node76 : MidTree 4 := .endState node75

private def node77 : MidTree 4 := .ask 8 ![.empty, .empty, node76, .empty]

private def node78 : MidTree 4 := .split 0 17 node68 node77

private def node79 : MidTree 4 := .split 2 19 node0 node78

private def node80 : MidTree 4 := .split 1 6 node56 node79

private def node81 : MidTree 4 := .split 0 14 node33 node80

private def node82 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node83 : MidTree 4 := .split 0 17 node46 node82

private def node84 : MidTree 4 := .split 2 25 node55 node83

private def node85 : MidTree 4 := .split 0 17 node68 node82

private def node86 : MidTree 4 := .split 2 25 node78 node85

private def node87 : MidTree 4 := .split 1 6 node84 node86

private def node88 : MidTree 4 := .split 0 14 node33 node87

private def node89 : MidTree 4 := .split 2 22 node81 node88

private def node90 : MidTree 4 := .split 0 9 node16 node89

private def node91 : MidTree 4 := .split 2 16 node14 node90

private def node92 : MidTree 4 := .endState node91

private def node93 : MidTree 4 := .ask 1 ![node13, .empty, .empty, node92]

private def node94 : MidTree 4 := .endState node93

private def node95 : MidTree 4 := .ask 3 ![node8, node94, .empty, .empty]

private def node96 : MidTree 4 := .endState node95

private def node97 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, node96]

private def node98 : MidTree 4 := .ask 1 ![node3, .empty, .empty, node9]

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .endState node14

private def node101 : MidTree 4 := .endState node17

private def node102 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node15]

private def node103 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, .empty]

private def node104 : MidTree 4 := .split 0 1 node103 node1

private def node105 : MidTree 4 := .split 1 15 node104 node104

private def node106 : MidTree 4 := .split 2 15 node105 node105

private def node107 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node108 : MidTree 4 := .split 2 15 node105 node107

private def node109 : MidTree 4 := .split 3 22 node106 node108

private def node110 : MidTree 4 := .split 2 21 node104 node104

private def node111 : MidTree 4 := .split 1 15 node110 node110

private def node112 : MidTree 4 := .split 3 22 node111 node107

private def node113 : MidTree 4 := .split 2 18 node109 node112

private def node114 : MidTree 4 := .midState node113

private def node115 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node114]

private def node116 : MidTree 4 := .split 2 16 node102 node115

private def node117 : MidTree 4 := .split 1 17 node104 node104

private def node118 : MidTree 4 := .split 2 15 node117 node117

private def node119 : MidTree 4 := .split 2 15 node117 node107

private def node120 : MidTree 4 := .split 3 22 node118 node119

private def node121 : MidTree 4 := .split 1 17 node110 node110

private def node122 : MidTree 4 := .split 3 22 node121 node107

private def node123 : MidTree 4 := .split 2 18 node120 node122

private def node124 : MidTree 4 := .midState node123

private def node125 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node124]

private def node126 : MidTree 4 := .split 2 16 node102 node125

private def node127 : MidTree 4 := .split 1 16 node116 node126

private def node128 : MidTree 4 := .split 0 1 node127 node1

private def node129 : MidTree 4 := .midState node107

private def node130 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node129]

private def node131 : MidTree 4 := .split 2 17 node128 node130

private def node132 : MidTree 4 := .split 3 14 node0 node131

private def node133 : MidTree 4 := .split 0 2 node132 node2

private def node134 : MidTree 4 := .split 3 11 node0 node133

private def node135 : MidTree 4 := .midState node134

private def node136 : MidTree 4 := .split 2 18 node101 node135

private def node137 : MidTree 4 := .split 2 12 node100 node136

private def node138 : MidTree 4 := .ask 5 ![.empty, .empty, node99, node137]

private def node139 : MidTree 4 := .split 2 16 node104 node104

private def node140 : MidTree 4 := .split 2 16 node104 node107

private def node141 : MidTree 4 := .split 1 12 node139 node140

private def node142 : MidTree 4 := .split 0 3 node141 node1

private def node143 : MidTree 4 := .split 2 24 node104 node104

private def node144 : MidTree 4 := .split 1 12 node143 node107

private def node145 : MidTree 4 := .split 0 3 node144 node1

private def node146 : MidTree 4 := .split 2 20 node142 node145

private def node147 : MidTree 4 := .split 1 20 node104 node104

private def node148 : MidTree 4 := .split 2 16 node147 node107

private def node149 : MidTree 4 := .split 0 3 node148 node1

private def node150 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node151 : MidTree 4 := .split 2 20 node149 node150

private def node152 : MidTree 4 := .split 1 16 node146 node151

private def node153 : MidTree 4 := .endState node152

private def node154 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node153]

private def node155 : MidTree 4 := .endState node154

private def node156 : MidTree 4 := .split 3 21 node104 node104

private def node157 : MidTree 4 := .split 3 21 node104 node107

private def node158 : MidTree 4 := .split 2 15 node156 node157

private def node159 : MidTree 4 := .split 1 16 node158 node158

private def node160 : MidTree 4 := .split 2 21 node157 node157

private def node161 : MidTree 4 := .split 1 16 node160 node160

private def node162 : MidTree 4 := .split 2 18 node159 node161

private def node163 : MidTree 4 := .midState node162

private def node164 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node163]

private def node165 : MidTree 4 := .split 2 15 node102 node164

private def node166 : MidTree 4 := .split 2 15 node104 node104

private def node167 : MidTree 4 := .split 2 15 node104 node107

private def node168 : MidTree 4 := .split 3 22 node166 node167

private def node169 : MidTree 4 := .split 1 16 node168 node168

private def node170 : MidTree 4 := .split 3 22 node110 node107

private def node171 : MidTree 4 := .split 1 16 node170 node170

private def node172 : MidTree 4 := .split 2 18 node169 node171

private def node173 : MidTree 4 := .midState node172

private def node174 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node173]

private def node175 : MidTree 4 := .split 2 15 node102 node174

private def node176 : MidTree 4 := .split 3 15 node165 node175

private def node177 : MidTree 4 := .split 2 14 node2 node2

private def node178 : MidTree 4 := .split 1 16 node177 node177

private def node179 : MidTree 4 := .split 0 4 node178 node178

private def node180 : MidTree 4 := .split 1 16 node2 node2

private def node181 : MidTree 4 := .split 0 4 node180 node180

private def node182 : MidTree 4 := .split 2 15 node179 node181

private def node183 : MidTree 4 := .split 3 15 node182 node1

private def node184 : MidTree 4 := .split 0 2 node176 node183

private def node185 : MidTree 4 := .split 0 2 node103 node1

private def node186 : MidTree 4 := .split 3 18 node184 node185

private def node187 : MidTree 4 := .midState node186

private def node188 : MidTree 4 := .split 1 16 node185 node185

private def node189 : MidTree 4 := .endState node188

private def node190 : MidTree 4 := .split 2 13 node187 node189

private def node191 : MidTree 4 := .split 2 23 node188 node188

private def node192 : MidTree 4 := .endState node191

private def node193 : MidTree 4 := .split 2 18 node190 node192

private def node194 : MidTree 4 := .ask 10 ![.empty, .empty, node155, node193]

private def node195 : MidTree 4 := .split 2 16 node138 node194

private def node196 : MidTree 4 := .endState node195

private def node197 : MidTree 4 := .ask 8 ![.empty, node196, node15, .empty]

private def node198 : MidTree 4 := .endState node197

private def node199 : MidTree 4 := .ask 1 ![.empty, .empty, .empty, node198]

private def node200 : MidTree 4 := .endState node199

private def node201 : MidTree 4 := .ask 10 ![.empty, .empty, node3, node4]

private def node202 : MidTree 4 := .endState node201

private def node203 : MidTree 4 := .endState node18

private def node204 : MidTree 4 := .ask 8 ![.empty, node202, node203, node4]

private def node205 : MidTree 4 := .endState node204

private def node206 : MidTree 4 := .split 2 19 node185 node185

private def node207 : MidTree 4 := .split 3 23 node206 node206

private def node208 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node209 : MidTree 4 := .split 2 19 node185 node208

private def node210 : MidTree 4 := .split 3 23 node206 node209

private def node211 : MidTree 4 := .split 1 14 node207 node210

private def node212 : MidTree 4 := .split 0 5 node211 node1

private def node213 : MidTree 4 := .midState node212

private def node214 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node213]

private def node215 : MidTree 4 := .endState node214

private def node216 : MidTree 4 := .split 1 14 node185 node185

private def node217 : MidTree 4 := .split 2 16 node216 node216

private def node218 : MidTree 4 := .split 0 4 node217 node1

private def node219 : MidTree 4 := .split 2 24 node216 node216

private def node220 : MidTree 4 := .split 0 4 node219 node1

private def node221 : MidTree 4 := .split 2 20 node218 node220

private def node222 : MidTree 4 := .endState node221

private def node223 : MidTree 4 := .ask 9 ![.empty, .empty, node215, node222]

private def node224 : MidTree 4 := .split 2 20 node0 node223

private def node225 : MidTree 4 := .ask 10 ![.empty, .empty, node203, node4]

private def node226 : MidTree 4 := .split 0 8 node224 node225

private def node227 : MidTree 4 := .endState node226

private def node228 : MidTree 4 := .ask 7 ![node205, node227, node9, .empty]

private def node229 : MidTree 4 := .endState node228

private def node230 : MidTree 4 := .ask 0 ![node200, .empty, .empty, node229]

private def node231 : MidTree 4 := .split 1 14 node97 node230

private def node232 : MidTree 4 := .ask 8 ![.empty, node202, node3, node4]

private def node233 : MidTree 4 := .endState node232

private def node234 : MidTree 4 := .ask 7 ![.empty, .empty, node3, node4]

private def node235 : MidTree 4 := .endState node234

private def node236 : MidTree 4 := .ask 10 ![.empty, node235, node3, node4]

private def node237 : MidTree 4 := .endState node236

private def node238 : MidTree 4 := .ask 9 ![node237, .empty, node3, node4]

private def node239 : MidTree 4 := .endState node238

private def node240 : MidTree 4 := .ask 7 ![node233, node239, .empty, node4]

private def node241 : MidTree 4 := .split 0 13 node231 node240

private def node242 : MidTree 4 := .ask 0 ![node200, .empty, .empty, .empty]

private def node243 : MidTree 4 := .split 1 14 node97 node242

private def node244 : MidTree 4 := .split 0 13 node243 node1

private def node245 : MidTree 4 := .split 3 14 node241 node244

private def node246 : MidTree 4 := .endState node245

private def node247 : MidTree 4 := .ask 7 ![node3, .empty, .empty, node9]

private def node248 : MidTree 4 := .endState node247

private def node249 : MidTree 4 := .split 0 14 node19 node19

private def node250 : MidTree 4 := .split 1 4 node249 node34

private def node251 : MidTree 4 := .split 0 16 node250 node23

private def node252 : MidTree 4 := .split 3 11 node0 node251

private def node253 : MidTree 4 := .split 1 10 node34 node34

private def node254 : MidTree 4 := .split 0 16 node253 node27

private def node255 : MidTree 4 := .split 3 11 node0 node254

private def node256 : MidTree 4 := .split 1 7 node252 node255

private def node257 : MidTree 4 := .split 3 7 node0 node256

private def node258 : MidTree 4 := .endState node257

private def node259 : MidTree 4 := .ask 10 ![.empty, .empty, node258, .empty]

private def node260 : MidTree 4 := .split 0 19 node19 node19

private def node261 : MidTree 4 := .split 1 4 node260 node69

private def node262 : MidTree 4 := .split 3 11 node17 node261

private def node263 : MidTree 4 := .split 1 10 node69 node69

private def node264 : MidTree 4 := .split 3 11 node17 node263

private def node265 : MidTree 4 := .split 1 7 node262 node264

private def node266 : MidTree 4 := .split 3 7 node14 node265

private def node267 : MidTree 4 := .endState node266

private def node268 : MidTree 4 := .ask 8 ![.empty, .empty, node267, .empty]

private def node269 : MidTree 4 := .split 0 17 node259 node268

private def node270 : MidTree 4 := .split 2 21 node269 node269

private def node271 : MidTree 4 := .split 0 21 node19 node19

private def node272 : MidTree 4 := .split 0 21 node18 node18

private def node273 : MidTree 4 := .split 1 4 node271 node272

private def node274 : MidTree 4 := .split 3 11 node17 node273

private def node275 : MidTree 4 := .split 0 25 node19 node19

private def node276 : MidTree 4 := .split 0 25 node18 node18

private def node277 : MidTree 4 := .split 1 4 node275 node276

private def node278 : MidTree 4 := .split 3 11 node0 node277

private def node279 : MidTree 4 := .split 0 23 node274 node278

private def node280 : MidTree 4 := .split 1 10 node272 node272

private def node281 : MidTree 4 := .split 3 11 node17 node280

private def node282 : MidTree 4 := .split 1 10 node276 node276

private def node283 : MidTree 4 := .split 3 11 node0 node282

private def node284 : MidTree 4 := .split 0 23 node281 node283

private def node285 : MidTree 4 := .split 1 7 node279 node284

private def node286 : MidTree 4 := .split 3 7 node0 node285

private def node287 : MidTree 4 := .endState node286

private def node288 : MidTree 4 := .ask 8 ![.empty, .empty, node287, .empty]

private def node289 : MidTree 4 := .split 0 20 node270 node288

private def node290 : MidTree 4 := .split 2 14 node0 node289

private def node291 : MidTree 4 := .split 0 13 node16 node290

private def node292 : MidTree 4 := .endState node291

private def node293 : MidTree 4 := .ask 1 ![node13, .empty, node248, node292]

private def node294 : MidTree 4 := .endState node293

private def node295 : MidTree 4 := .midState node2

private def node296 : MidTree 4 := .split 1 13 node104 node104

private def node297 : MidTree 4 := .split 2 15 node296 node296

private def node298 : MidTree 4 := .split 2 15 node296 node107

private def node299 : MidTree 4 := .split 3 22 node297 node298

private def node300 : MidTree 4 := .split 1 13 node110 node110

private def node301 : MidTree 4 := .split 3 22 node300 node107

private def node302 : MidTree 4 := .split 2 18 node299 node301

private def node303 : MidTree 4 := .midState node302

private def node304 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node303]

private def node305 : MidTree 4 := .split 2 16 node102 node304

private def node306 : MidTree 4 := .split 1 14 node305 node116

private def node307 : MidTree 4 := .split 0 1 node306 node1

private def node308 : MidTree 4 := .split 3 14 node0 node307

private def node309 : MidTree 4 := .split 0 3 node308 node2

private def node310 : MidTree 4 := .split 3 11 node17 node309

private def node311 : MidTree 4 := .midState node310

private def node312 : MidTree 4 := .split 2 18 node101 node311

private def node313 : MidTree 4 := .split 0 7 node2 node2

private def node314 : MidTree 4 := .split 2 13 node313 node313

private def node315 : MidTree 4 := .split 2 13 node2 node2

private def node316 : MidTree 4 := .split 0 10 node314 node315

private def node317 : MidTree 4 := .split 3 11 node17 node316

private def node318 : MidTree 4 := .midState node317

private def node319 : MidTree 4 := .split 0 6 node312 node318

private def node320 : MidTree 4 := .split 2 12 node100 node319

private def node321 : MidTree 4 := .split 0 16 node2 node2

private def node322 : MidTree 4 := .split 2 5 node321 node321

private def node323 : MidTree 4 := .split 3 11 node17 node322

private def node324 : MidTree 4 := .split 0 24 node2 node2

private def node325 : MidTree 4 := .split 2 5 node324 node324

private def node326 : MidTree 4 := .split 3 11 node0 node325

private def node327 : MidTree 4 := .split 0 20 node323 node326

private def node328 : MidTree 4 := .split 0 16 node315 node315

private def node329 : MidTree 4 := .split 3 11 node17 node328

private def node330 : MidTree 4 := .split 2 13 node324 node324

private def node331 : MidTree 4 := .split 3 11 node0 node330

private def node332 : MidTree 4 := .split 0 20 node329 node331

private def node333 : MidTree 4 := .split 2 9 node327 node332

private def node334 : MidTree 4 := .midState node333

private def node335 : MidTree 4 := .split 0 13 node320 node334

private def node336 : MidTree 4 := .ask 5 ![node295, .empty, node99, node335]

private def node337 : MidTree 4 := .endState node336

private def node338 : MidTree 4 := .ask 7 ![node3, node337, .empty, node9]

private def node339 : MidTree 4 := .endState node338

private def node340 : MidTree 4 := .ask 3 ![node4, node294, node339, .empty]

private def node341 : MidTree 4 := .endState node340

private def node342 : MidTree 4 := .ask 14 ![.empty, .empty, node246, node341]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 14 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 14)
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
private theorem piece0 : checked node8 4 (some (0,![(0,17),(1,19),(17,28),(13,27)])) ![(6,6),(1,21),(13,28),(7,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node13 3 (some (0,![(0,19),(5,7),(9,28),(0,28)])) ![(2,2),(3,9),(5,28),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node14 3 none ![(0,19),(3,9),(5,16),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node16 3 none ![(0,9),(3,9),(17,28),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node33 3 none ![(10,14),(3,9),(17,22),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node56 3 none ![(15,19),(3,6),(17,22),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node79 3 none ![(15,19),(7,9),(17,22),(2,2)] := by decide

private theorem piece7 : checked node80 3 none ![(15,19),(3,9),(17,22),(2,2)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

private theorem piece8 : checked node81 3 none ![(10,19),(3,9),(17,22),(2,2)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece9 : checked node33 3 none ![(10,14),(3,9),(23,28),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece10 : checked node55 3 none ![(15,19),(3,6),(23,25),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece11 : checked node83 3 none ![(15,19),(3,6),(26,28),(2,2)] := by decide

private theorem piece12 : checked node84 3 none ![(15,19),(3,6),(23,28),(2,2)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node78 3 none ![(15,19),(7,9),(23,25),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node85 3 none ![(15,19),(7,9),(26,28),(2,2)] := by decide

private theorem piece15 : checked node86 3 none ![(15,19),(7,9),(23,28),(2,2)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece14 (by decide) (by decide))

private theorem piece16 : checked node87 3 none ![(15,19),(3,9),(23,28),(2,2)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

private theorem piece17 : checked node88 3 none ![(10,19),(3,9),(23,28),(2,2)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

private theorem piece18 : checked node89 3 none ![(10,19),(3,9),(17,28),(2,2)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece17 (by decide) (by decide))

private theorem piece19 : checked node90 3 none ![(0,19),(3,9),(17,28),(2,2)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node91 3 none ![(0,19),(3,9),(5,28),(2,2)] := splitPiece (transfer piece2 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node92 3 (some (0,![(0,19),(5,7),(9,28),(0,28)])) ![(0,19),(3,9),(5,28),(2,2)] := endPiece (transfer piece20 (by decide) (by decide))

private theorem piece22 : checked node93 4 none ![(0,17),(6,6),(13,28),(7,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece21 (by decide) (by decide)

private theorem piece23 : checked node94 4 (some (0,![(0,17),(1,19),(17,28),(13,27)])) ![(0,17),(6,6),(13,28),(7,28)] := endPiece (transfer piece22 (by decide) (by decide))

private theorem piece24 : checked node95 5 none ![(0,15),(1,17),(21,28),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece23 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece25 : checked node96 5 (some (0,![(0,15),(1,15),(25,28),(0,21)])) ![(0,15),(1,17),(21,28),(20,20)] := endPiece (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node97 6 none ![(0,13),(1,14),(28,28),(0,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece25 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece27 : checked node99 2 (some (0,![(0,5),(15,17),(1,19),(0,23)])) ![(0,5),(13,19),(10,10),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece28 : checked node100 2 (some (0,![(0,5),(15,17),(1,19),(0,23)])) ![(0,5),(13,19),(1,12),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node101 2 (some (0,![(0,5),(15,17),(1,19),(0,23)])) ![(0,5),(13,19),(13,18),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece30 : checked node0 2 none ![(0,5),(15,17),(15,19),(5,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece31 : checked node0 2 none ![(0,2),(15,17),(15,19),(12,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece32 : checked node127 2 none ![(0,1),(15,17),(15,17),(15,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece33 : checked node1 2 none ![(2,2),(15,17),(15,17),(15,17)] := by decide

private theorem piece34 : checked node128 2 none ![(0,2),(15,17),(15,17),(15,17)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece35 : checked node130 2 none ![(0,2),(15,17),(18,19),(15,17)] := by decide

private theorem piece36 : checked node131 2 none ![(0,2),(15,17),(15,19),(15,17)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

private theorem piece37 : checked node132 2 none ![(0,2),(15,17),(15,19),(12,17)] := splitPiece (transfer piece31 (by decide) (by decide)) (transfer piece36 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece38 : checked node2 2 none ![(3,5),(15,17),(15,19),(12,17)] := by decide

private theorem piece39 : checked node133 2 none ![(0,5),(15,17),(15,19),(12,17)] := splitPiece (transfer piece37 (by decide) (by decide)) (transfer piece38 (by decide) (by decide))

private theorem piece40 : checked node134 2 none ![(0,5),(15,17),(15,19),(5,17)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

private theorem piece41 : checked node135 2 (some (0,![(0,5),(15,17),(1,19),(0,23)])) ![(0,5),(13,19),(19,23),(10,10)] := midPiece (transfer piece40 (by decide) (by decide))

private theorem piece42 : checked node136 2 (some (0,![(0,5),(15,17),(1,19),(0,23)])) ![(0,5),(13,19),(13,23),(10,10)] := splitPiece (transfer piece29 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

private theorem piece43 : checked node137 2 (some (0,![(0,5),(15,17),(1,19),(0,23)])) ![(0,5),(13,19),(1,23),(10,10)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node138 3 none ![(0,3),(16,16),(5,16),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece27 (by decide) (by decide)
  · exact transfer piece43 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece45 : checked node155 2 (some (0,![(0,5),(15,17),(13,28),(0,23)])) ![(0,5),(13,19),(20,20),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece46 : checked node165 2 none ![(0,2),(15,17),(13,17),(13,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece47 : checked node175 2 none ![(0,2),(15,17),(13,17),(16,18)] := by decide

private theorem piece48 : checked node176 2 none ![(0,2),(15,17),(13,17),(13,18)] := splitPiece (transfer piece46 (by decide) (by decide)) (transfer piece47 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece49 : checked node183 2 none ![(3,5),(15,17),(13,17),(13,18)] := by decide

private theorem piece50 : checked node184 2 none ![(0,5),(15,17),(13,17),(13,18)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece49 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece51 : checked node185 2 none ![(0,5),(15,17),(13,17),(19,23)] := by decide

private theorem piece52 : checked node186 2 none ![(0,5),(15,17),(13,17),(13,23)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

private theorem piece53 : checked node187 2 (some (0,![(0,5),(15,17),(13,28),(0,23)])) ![(0,5),(13,19),(9,13),(20,20)] := midPiece (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece54 : checked node189 2 (some (0,![(0,5),(15,17),(13,28),(0,23)])) ![(0,5),(13,19),(14,18),(20,20)] := by decide

private theorem piece55 : checked node190 2 (some (0,![(0,5),(15,17),(13,28),(0,23)])) ![(0,5),(13,19),(9,18),(20,20)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece56 : checked node192 2 (some (0,![(0,5),(15,17),(13,28),(0,23)])) ![(0,5),(13,19),(19,28),(20,20)] := by decide

private theorem piece57 : checked node193 2 (some (0,![(0,5),(15,17),(13,28),(0,23)])) ![(0,5),(13,19),(9,28),(20,20)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

private theorem piece58 : checked node194 3 none ![(0,3),(16,16),(17,28),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece45 (by decide) (by decide)
  · exact transfer piece57 (by decide) (by decide)

private theorem piece59 : checked node195 3 none ![(0,3),(16,16),(5,28),(0,15)] := splitPiece (transfer piece44 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

private theorem piece60 : checked node196 3 (some (0,![(0,3),(5,27),(9,28),(0,9)])) ![(0,3),(16,16),(5,28),(0,15)] := endPiece (transfer piece59 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece61 : checked node15 3 (some (0,![(0,3),(5,27),(9,28),(0,9)])) ![(0,3),(3,27),(16,16),(0,15)] := by decide

private theorem piece62 : checked node197 4 none ![(0,1),(7,27),(13,28),(2,2)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece60 (by decide) (by decide)
  · exact transfer piece61 (by decide) (by decide)
  · trivial

private theorem piece63 : checked node198 4 (some (0,![(0,1),(9,27),(17,28),(0,28)])) ![(0,1),(7,27),(13,28),(2,2)] := endPiece (transfer piece62 (by decide) (by decide))

private theorem piece64 : checked node199 5 none ![(0,0),(11,27),(21,28),(0,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece63 (by decide) (by decide)

private theorem piece65 : checked node200 5 (some (0,![(0,15),(13,27),(25,28),(0,21)])) ![(0,0),(11,27),(21,28),(0,27)] := endPiece (transfer piece64 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece66 : checked node205 4 (some (0,![(0,17),(9,27),(17,28),(0,7)])) ![(14,14),(7,27),(13,28),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece67 : checked node227 4 (some (0,![(0,17),(9,27),(17,28),(0,7)])) ![(0,17),(14,14),(13,28),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece68 : checked node9 4 (some (0,![(0,17),(9,27),(17,28),(0,7)])) ![(0,17),(7,27),(14,14),(0,13)] := by decide

private theorem piece69 : checked node228 5 none ![(0,15),(11,27),(21,28),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece66 (by decide) (by decide)
  · exact transfer piece67 (by decide) (by decide)
  · exact transfer piece68 (by decide) (by decide)
  · trivial

private theorem piece70 : checked node229 5 (some (0,![(0,15),(13,27),(25,28),(0,21)])) ![(0,15),(11,27),(21,28),(0,0)] := endPiece (transfer piece69 (by decide) (by decide))

private theorem piece71 : checked node230 6 none ![(0,13),(15,27),(28,28),(0,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece65 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece70 (by decide) (by decide)

private theorem piece72 : checked node231 6 none ![(0,13),(1,27),(28,28),(0,14)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece73 : checked node240 6 none ![(14,27),(1,27),(28,28),(0,14)] := by decide

private theorem piece74 : checked node241 6 none ![(0,27),(1,27),(28,28),(0,14)] := splitPiece (transfer piece72 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

private theorem piece75 : checked node96 5 (some (0,![(0,15),(1,15),(25,28),(7,28)])) ![(0,15),(1,17),(21,28),(20,20)] := endPiece (transfer piece24 (by decide) (by decide))

private theorem piece76 : checked node97 6 none ![(0,13),(1,14),(28,28),(15,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece75 (by decide) (by decide)

private theorem piece77 : checked node199 5 none ![(0,0),(11,27),(21,28),(1,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece63 (by decide) (by decide)

private theorem piece78 : checked node200 5 (some (0,![(0,15),(13,27),(25,28),(7,28)])) ![(0,0),(11,27),(21,28),(1,28)] := endPiece (transfer piece77 (by decide) (by decide))

private theorem piece79 : checked node242 6 none ![(0,13),(15,27),(28,28),(15,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece78 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

private theorem piece80 : checked node243 6 none ![(0,13),(1,27),(28,28),(15,28)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece81 : checked node1 6 none ![(14,27),(1,27),(28,28),(15,28)] := by decide

private theorem piece82 : checked node244 6 none ![(0,27),(1,27),(28,28),(15,28)] := splitPiece (transfer piece80 (by decide) (by decide)) (transfer piece81 (by decide) (by decide))

private theorem piece83 : checked node245 6 none ![(0,27),(1,27),(28,28),(0,28)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

private theorem piece84 : checked node246 6 (some (0,![(0,27),(1,27),(1,28),(0,28)])) ![(0,27),(1,27),(28,28),(0,28)] := endPiece (transfer piece83 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece85 : checked node4 5 (some (0,![(0,27),(1,27),(1,28),(21,28)])) ![(6,6),(1,27),(1,28),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece86 : checked node13 4 (some (0,![(0,27),(5,7),(1,28),(7,28)])) ![(2,2),(3,9),(1,28),(1,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece87 : checked node248 4 (some (0,![(0,27),(5,7),(1,28),(7,28)])) ![(0,27),(3,9),(2,2),(1,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece88 : checked node16 4 none ![(0,13),(3,9),(1,28),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece89 : checked node0 4 none ![(14,27),(3,9),(1,14),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece90 : checked node259 4 none ![(14,17),(3,9),(15,21),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece91 : checked node268 4 none ![(18,20),(3,9),(15,21),(2,2)] := by decide

private theorem piece92 : checked node269 4 none ![(14,20),(3,9),(15,21),(2,2)] := splitPiece (transfer piece90 (by decide) (by decide)) (transfer piece91 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece93 : checked node259 4 none ![(14,17),(3,9),(22,28),(2,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece94 : checked node268 4 none ![(18,20),(3,9),(22,28),(2,2)] := by decide

private theorem piece95 : checked node269 4 none ![(14,20),(3,9),(22,28),(2,2)] := splitPiece (transfer piece93 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

private theorem piece96 : checked node270 4 none ![(14,20),(3,9),(15,28),(2,2)] := splitPiece (transfer piece92 (by decide) (by decide)) (transfer piece95 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece97 : checked node288 4 none ![(21,27),(3,9),(15,28),(2,2)] := by decide

private theorem piece98 : checked node289 4 none ![(14,27),(3,9),(15,28),(2,2)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node290 4 none ![(14,27),(3,9),(1,28),(2,2)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

private theorem piece100 : checked node291 4 none ![(0,27),(3,9),(1,28),(2,2)] := splitPiece (transfer piece88 (by decide) (by decide)) (transfer piece99 (by decide) (by decide))

private theorem piece101 : checked node292 4 (some (0,![(0,27),(5,7),(1,28),(7,28)])) ![(0,27),(3,9),(1,28),(2,2)] := endPiece (transfer piece100 (by decide) (by decide))

private theorem piece102 : checked node293 5 none ![(0,27),(6,6),(1,28),(15,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece86 (by decide) (by decide)
  · trivial
  · exact transfer piece87 (by decide) (by decide)
  · exact transfer piece101 (by decide) (by decide)

private theorem piece103 : checked node294 5 (some (0,![(0,27),(1,27),(1,28),(21,28)])) ![(0,27),(6,6),(1,28),(15,28)] := endPiece (transfer piece102 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece104 : checked node3 4 (some (0,![(0,27),(1,27),(3,9),(7,28)])) ![(14,14),(1,27),(1,13),(1,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece105 : checked node295 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(10,10),(11,17),(1,23),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece106 : checked node99 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,27),(11,17),(10,10),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece107 : checked node100 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,13),(11,17),(1,12),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece108 : checked node101 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,6),(11,17),(13,18),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece109 : checked node17 3 none ![(0,7),(13,15),(15,17),(5,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece110 : checked node0 3 none ![(0,3),(13,15),(15,17),(12,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece111 : checked node306 3 none ![(0,1),(13,15),(15,17),(15,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece112 : checked node1 3 none ![(2,3),(13,15),(15,17),(15,17)] := by decide

private theorem piece113 : checked node307 3 none ![(0,3),(13,15),(15,17),(15,17)] := splitPiece (transfer piece111 (by decide) (by decide)) (transfer piece112 (by decide) (by decide))

private theorem piece114 : checked node308 3 none ![(0,3),(13,15),(15,17),(12,17)] := splitPiece (transfer piece110 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece115 : checked node2 3 none ![(4,7),(13,15),(15,17),(12,17)] := by decide

private theorem piece116 : checked node309 3 none ![(0,7),(13,15),(15,17),(12,17)] := splitPiece (transfer piece114 (by decide) (by decide)) (transfer piece115 (by decide) (by decide))

private theorem piece117 : checked node310 3 none ![(0,7),(13,15),(15,17),(5,17)] := splitPiece (transfer piece109 (by decide) (by decide)) (transfer piece116 (by decide) (by decide))

private theorem piece118 : checked node311 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,6),(11,17),(19,23),(10,10)] := midPiece (transfer piece117 (by decide) (by decide))

private theorem piece119 : checked node312 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,6),(11,17),(13,23),(10,10)] := splitPiece (transfer piece108 (by decide) (by decide)) (transfer piece118 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece120 : checked node318 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(7,13),(11,17),(13,23),(10,10)] := by decide

private theorem piece121 : checked node319 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,13),(11,17),(13,23),(10,10)] := splitPiece (transfer piece119 (by decide) (by decide)) (transfer piece120 (by decide) (by decide))

private theorem piece122 : checked node320 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,13),(11,17),(1,23),(10,10)] := splitPiece (transfer piece107 (by decide) (by decide)) (transfer piece121 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece123 : checked node334 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(14,27),(11,17),(1,23),(10,10)] := by decide

private theorem piece124 : checked node335 3 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,27),(11,17),(1,23),(10,10)] := splitPiece (transfer piece122 (by decide) (by decide)) (transfer piece123 (by decide) (by decide))

private theorem piece125 : checked node336 4 none ![(0,27),(14,14),(1,13),(1,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece105 (by decide) (by decide)
  · trivial
  · exact transfer piece106 (by decide) (by decide)
  · exact transfer piece124 (by decide) (by decide)

private theorem piece126 : checked node337 4 (some (0,![(0,27),(1,27),(3,9),(7,28)])) ![(0,27),(14,14),(1,13),(1,28)] := endPiece (transfer piece125 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece127 : checked node9 4 (some (0,![(0,27),(1,27),(3,9),(7,28)])) ![(0,27),(1,27),(1,13),(14,14)] := by decide

private theorem piece128 : checked node338 5 none ![(0,27),(1,27),(6,6),(15,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece104 (by decide) (by decide)
  · exact transfer piece126 (by decide) (by decide)
  · trivial
  · exact transfer piece127 (by decide) (by decide)

private theorem piece129 : checked node339 5 (some (0,![(0,27),(1,27),(1,28),(21,28)])) ![(0,27),(1,27),(6,6),(15,28)] := endPiece (transfer piece128 (by decide) (by decide))

private theorem piece130 : checked node340 6 none ![(0,27),(1,27),(1,28),(28,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece85 (by decide) (by decide)
  · exact transfer piece103 (by decide) (by decide)
  · exact transfer piece129 (by decide) (by decide)
  · trivial

private theorem piece131 : checked node341 6 (some (0,![(0,27),(1,27),(1,28),(0,28)])) ![(0,27),(1,27),(1,28),(28,28)] := endPiece (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node342 7 none ![(0,27),(1,27),(1,28),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece84 (by decide) (by decide)
  · exact transfer piece131 (by decide) (by decide)

private theorem dead : checked node342 7 none (cap) := transfer piece132 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![60,150,310,500] : Fin 4 → ℝ) i) : 2*L ≤ 1066*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<14) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node342 7 dead T (h.shift n0)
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
    U<(533/60:ℝ)*a ∨ U<(533/150:ℝ)*b ∨ U<(533/310:ℝ)*c ∨ U<(533/500:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/1066) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossOffset

end Patrolling
