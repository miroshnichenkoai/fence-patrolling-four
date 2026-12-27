import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace CrossMetric25

private def cap : CenteredBox 4 := ![(0,49),(1,49),(1,50),(0,50)]

def pos (i : Fin 1) (j : Fin 26) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,8,14,24]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50,50,50],
    #[23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,4,7,12]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 25 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 25 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .endState node1

private def node3 : MidTree 4 := .endState node0

private def node4 : MidTree 4 := .ask 18 ![.empty, .empty, node3, .empty]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node5]

private def node7 : MidTree 4 := .endState node6

private def node8 : MidTree 4 := .split 3 25 node0 node1

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 13 ![node9, .empty, .empty, node3]

private def node11 : MidTree 4 := .midState node10

private def node12 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, .empty]

private def node13 : MidTree 4 := .midState node0

private def node14 : MidTree 4 := .ask 14 ![.empty, .empty, node13, .empty]

private def node15 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, .empty]

private def node16 : MidTree 4 := .split 3 24 node15 node1

private def node17 : MidTree 4 := .split 1 4 node16 node16

private def node18 : MidTree 4 := .split 0 21 node17 node17

private def node19 : MidTree 4 := .split 3 20 node15 node18

private def node20 : MidTree 4 := .split 1 11 node16 node16

private def node21 : MidTree 4 := .split 0 21 node20 node20

private def node22 : MidTree 4 := .split 3 20 node15 node21

private def node23 : MidTree 4 := .split 1 7 node19 node22

private def node24 : MidTree 4 := .split 0 29 node17 node17

private def node25 : MidTree 4 := .split 3 20 node15 node24

private def node26 : MidTree 4 := .split 0 29 node20 node20

private def node27 : MidTree 4 := .split 3 20 node15 node26

private def node28 : MidTree 4 := .split 1 7 node25 node27

private def node29 : MidTree 4 := .split 0 25 node23 node28

private def node30 : MidTree 4 := .split 1 18 node16 node16

private def node31 : MidTree 4 := .split 0 21 node30 node30

private def node32 : MidTree 4 := .split 0 21 node16 node16

private def node33 : MidTree 4 := .split 1 21 node31 node32

private def node34 : MidTree 4 := .split 3 20 node15 node33

private def node35 : MidTree 4 := .split 0 29 node30 node30

private def node36 : MidTree 4 := .split 0 29 node16 node16

private def node37 : MidTree 4 := .split 1 21 node35 node36

private def node38 : MidTree 4 := .split 3 20 node15 node37

private def node39 : MidTree 4 := .split 0 25 node34 node38

private def node40 : MidTree 4 := .split 1 14 node29 node39

private def node41 : MidTree 4 := .split 3 13 node15 node40

private def node42 : MidTree 4 := .endState node41

private def node43 : MidTree 4 := .ask 17 ![.empty, .empty, node42, .empty]

private def node44 : MidTree 4 := .split 0 31 node16 node16

private def node45 : MidTree 4 := .split 1 5 node44 node44

private def node46 : MidTree 4 := .split 3 20 node12 node45

private def node47 : MidTree 4 := .split 0 39 node16 node16

private def node48 : MidTree 4 := .split 1 5 node47 node47

private def node49 : MidTree 4 := .split 3 20 node15 node48

private def node50 : MidTree 4 := .split 0 35 node46 node49

private def node51 : MidTree 4 := .split 1 15 node16 node16

private def node52 : MidTree 4 := .split 0 31 node51 node51

private def node53 : MidTree 4 := .split 3 20 node12 node52

private def node54 : MidTree 4 := .split 1 15 node47 node47

private def node55 : MidTree 4 := .split 3 20 node15 node54

private def node56 : MidTree 4 := .split 0 35 node53 node55

private def node57 : MidTree 4 := .split 1 10 node50 node56

private def node58 : MidTree 4 := .split 3 13 node15 node57

private def node59 : MidTree 4 := .endState node58

private def node60 : MidTree 4 := .ask 12 ![.empty, .empty, node59, node2]

private def node61 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, .empty]

private def node62 : MidTree 4 := .ask 21 ![.empty, .empty, .empty, .empty]

private def node63 : MidTree 4 := .split 1 9 node16 node16

private def node64 : MidTree 4 := .split 0 32 node63 node63

private def node65 : MidTree 4 := .split 3 20 node12 node64

private def node66 : MidTree 4 := .split 1 19 node16 node16

private def node67 : MidTree 4 := .split 0 32 node66 node66

private def node68 : MidTree 4 := .split 3 20 node12 node67

private def node69 : MidTree 4 := .split 1 14 node65 node68

private def node70 : MidTree 4 := .split 3 13 node62 node69

private def node71 : MidTree 4 := .endState node70

private def node72 : MidTree 4 := .ask 12 ![.empty, .empty, node71, node2]

private def node73 : MidTree 4 := .split 3 24 node0 node1

private def node74 : MidTree 4 := .split 0 31 node73 node73

private def node75 : MidTree 4 := .split 1 13 node74 node74

private def node76 : MidTree 4 := .split 3 20 node0 node75

private def node77 : MidTree 4 := .split 1 23 node73 node73

private def node78 : MidTree 4 := .split 0 31 node77 node77

private def node79 : MidTree 4 := .split 3 20 node0 node78

private def node80 : MidTree 4 := .split 1 18 node76 node79

private def node81 : MidTree 4 := .split 3 13 node0 node80

private def node82 : MidTree 4 := .endState node81

private def node83 : MidTree 4 := .ask 18 ![.empty, .empty, node82, .empty]

private def node84 : MidTree 4 := .split 0 33 node16 node16

private def node85 : MidTree 4 := .split 1 13 node84 node84

private def node86 : MidTree 4 := .split 3 20 node12 node85

private def node87 : MidTree 4 := .split 1 23 node16 node16

private def node88 : MidTree 4 := .split 0 33 node87 node87

private def node89 : MidTree 4 := .split 3 20 node12 node88

private def node90 : MidTree 4 := .split 1 18 node86 node89

private def node91 : MidTree 4 := .split 3 13 node62 node90

private def node92 : MidTree 4 := .endState node91

private def node93 : MidTree 4 := .ask 14 ![.empty, .empty, node92, .empty]

private def node94 : MidTree 4 := .split 0 32 node83 node93

private def node95 : MidTree 4 := .split 2 35 node0 node94

private def node96 : MidTree 4 := .split 1 16 node72 node95

private def node97 : MidTree 4 := .split 0 34 node16 node16

private def node98 : MidTree 4 := .split 1 10 node97 node97

private def node99 : MidTree 4 := .split 1 10 node16 node16

private def node100 : MidTree 4 := .split 0 37 node98 node99

private def node101 : MidTree 4 := .split 3 20 node15 node100

private def node102 : MidTree 4 := .split 1 22 node97 node97

private def node103 : MidTree 4 := .split 1 22 node16 node16

private def node104 : MidTree 4 := .split 0 37 node102 node103

private def node105 : MidTree 4 := .split 3 20 node15 node104

private def node106 : MidTree 4 := .split 1 16 node101 node105

private def node107 : MidTree 4 := .split 3 13 node15 node106

private def node108 : MidTree 4 := .endState node107

private def node109 : MidTree 4 := .ask 14 ![.empty, .empty, node108, .empty]

private def node110 : MidTree 4 := .split 0 34 node96 node109

private def node111 : MidTree 4 := .split 2 32 node61 node110

private def node112 : MidTree 4 := .split 1 12 node60 node111

private def node113 : MidTree 4 := .split 0 29 node43 node112

private def node114 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, node2]

private def node115 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node116 : MidTree 4 := .split 0 32 node83 node115

private def node117 : MidTree 4 := .split 2 41 node94 node116

private def node118 : MidTree 4 := .split 1 16 node114 node117

private def node119 : MidTree 4 := .split 0 34 node118 node109

private def node120 : MidTree 4 := .split 2 47 node116 node116

private def node121 : MidTree 4 := .split 1 16 node114 node120

private def node122 : MidTree 4 := .split 0 34 node121 node115

private def node123 : MidTree 4 := .split 2 44 node119 node122

private def node124 : MidTree 4 := .split 1 12 node114 node123

private def node125 : MidTree 4 := .split 0 29 node43 node124

private def node126 : MidTree 4 := .split 2 38 node113 node125

private def node127 : MidTree 4 := .split 0 19 node14 node126

private def node128 : MidTree 4 := .split 2 25 node12 node127

private def node129 : MidTree 4 := .endState node128

private def node130 : MidTree 4 := .ask 2 ![node7, .empty, node11, node129]

private def node131 : MidTree 4 := .endState node130

private def node132 : MidTree 4 := .split 3 26 node0 node1

private def node133 : MidTree 4 := .split 1 25 node132 node132

private def node134 : MidTree 4 := .endState node133

private def node135 : MidTree 4 := .endState node132

private def node136 : MidTree 4 := .ask 2 ![node9, .empty, .empty, node3]

private def node137 : MidTree 4 := .endState node136

private def node138 : MidTree 4 := .endState node62

private def node139 : MidTree 4 := .ask 9 ![node135, .empty, node137, node138]

private def node140 : MidTree 4 := .endState node15

private def node141 : MidTree 4 := .ask 9 ![.empty, .empty, node137, node140]

private def node142 : MidTree 4 := .split 3 23 node15 node1

private def node143 : MidTree 4 := .split 2 23 node142 node142

private def node144 : MidTree 4 := .split 3 32 node143 node1

private def node145 : MidTree 4 := .midState node144

private def node146 : MidTree 4 := .midState node15

private def node147 : MidTree 4 := .ask 3 ![node145, .empty, .empty, node146]

private def node148 : MidTree 4 := .split 2 19 node141 node147

private def node149 : MidTree 4 := .split 0 9 node148 node1

private def node150 : MidTree 4 := .midState node1

private def node151 : MidTree 4 := .ask 3 ![node150, .empty, .empty, .empty]

private def node152 : MidTree 4 := .split 2 19 node141 node151

private def node153 : MidTree 4 := .split 0 9 node152 node1

private def node154 : MidTree 4 := .split 3 38 node149 node153

private def node155 : MidTree 4 := .split 2 13 node139 node154

private def node156 : MidTree 4 := .split 0 19 node155 node1

private def node157 : MidTree 4 := .split 3 26 node0 node156

private def node158 : MidTree 4 := .endState node157

private def node159 : MidTree 4 := .ask 13 ![node134, node158, .empty, node3]

private def node160 : MidTree 4 := .endState node159

private def node161 : MidTree 4 := .ask 6 ![node2, node131, node160, .empty]

private def node162 : MidTree 4 := .endState node161

private def node163 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, node162]

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, .empty]

private def node166 : MidTree 4 := .split 0 18 node17 node17

private def node167 : MidTree 4 := .split 3 20 node12 node166

private def node168 : MidTree 4 := .split 0 18 node20 node20

private def node169 : MidTree 4 := .split 3 20 node12 node168

private def node170 : MidTree 4 := .split 1 7 node167 node169

private def node171 : MidTree 4 := .split 0 26 node17 node17

private def node172 : MidTree 4 := .split 3 20 node12 node171

private def node173 : MidTree 4 := .split 0 26 node20 node20

private def node174 : MidTree 4 := .split 3 20 node12 node173

private def node175 : MidTree 4 := .split 1 7 node172 node174

private def node176 : MidTree 4 := .split 0 22 node170 node175

private def node177 : MidTree 4 := .split 0 18 node30 node30

private def node178 : MidTree 4 := .split 0 18 node16 node16

private def node179 : MidTree 4 := .split 1 21 node177 node178

private def node180 : MidTree 4 := .split 3 20 node12 node179

private def node181 : MidTree 4 := .split 0 26 node30 node30

private def node182 : MidTree 4 := .split 0 26 node16 node16

private def node183 : MidTree 4 := .split 1 21 node181 node182

private def node184 : MidTree 4 := .split 3 20 node12 node183

private def node185 : MidTree 4 := .split 0 22 node180 node184

private def node186 : MidTree 4 := .split 1 14 node176 node185

private def node187 : MidTree 4 := .split 3 13 node12 node186

private def node188 : MidTree 4 := .endState node187

private def node189 : MidTree 4 := .ask 15 ![.empty, .empty, node188, .empty]

private def node190 : MidTree 4 := .split 0 26 node73 node73

private def node191 : MidTree 4 := .split 1 5 node190 node190

private def node192 : MidTree 4 := .split 1 5 node73 node73

private def node193 : MidTree 4 := .split 0 29 node191 node192

private def node194 : MidTree 4 := .split 3 20 node0 node193

private def node195 : MidTree 4 := .split 1 15 node190 node190

private def node196 : MidTree 4 := .split 1 15 node73 node73

private def node197 : MidTree 4 := .split 0 29 node195 node196

private def node198 : MidTree 4 := .split 3 20 node0 node197

private def node199 : MidTree 4 := .split 1 10 node194 node198

private def node200 : MidTree 4 := .split 3 13 node0 node199

private def node201 : MidTree 4 := .endState node200

private def node202 : MidTree 4 := .ask 18 ![.empty, .empty, node201, .empty]

private def node203 : MidTree 4 := .split 1 5 node16 node16

private def node204 : MidTree 4 := .split 0 34 node203 node203

private def node205 : MidTree 4 := .split 3 20 node12 node204

private def node206 : MidTree 4 := .split 0 34 node51 node51

private def node207 : MidTree 4 := .split 3 20 node12 node206

private def node208 : MidTree 4 := .split 1 10 node205 node207

private def node209 : MidTree 4 := .split 3 13 node12 node208

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .ask 14 ![.empty, .empty, node210, .empty]

private def node212 : MidTree 4 := .split 0 31 node202 node211

private def node213 : MidTree 4 := .split 2 32 node61 node212

private def node214 : MidTree 4 := .split 1 10 node190 node190

private def node215 : MidTree 4 := .split 1 10 node73 node73

private def node216 : MidTree 4 := .split 0 29 node214 node215

private def node217 : MidTree 4 := .split 3 20 node0 node216

private def node218 : MidTree 4 := .split 1 22 node190 node190

private def node219 : MidTree 4 := .split 1 22 node73 node73

private def node220 : MidTree 4 := .split 0 29 node218 node219

private def node221 : MidTree 4 := .split 3 20 node0 node220

private def node222 : MidTree 4 := .split 1 16 node217 node221

private def node223 : MidTree 4 := .split 3 13 node0 node222

private def node224 : MidTree 4 := .endState node223

private def node225 : MidTree 4 := .ask 18 ![.empty, .empty, node224, .empty]

private def node226 : MidTree 4 := .split 3 20 node12 node98

private def node227 : MidTree 4 := .split 0 34 node103 node103

private def node228 : MidTree 4 := .split 3 20 node12 node227

private def node229 : MidTree 4 := .split 1 16 node226 node228

private def node230 : MidTree 4 := .split 3 13 node12 node229

private def node231 : MidTree 4 := .endState node230

private def node232 : MidTree 4 := .ask 14 ![.empty, .empty, node231, .empty]

private def node233 : MidTree 4 := .split 0 31 node225 node232

private def node234 : MidTree 4 := .split 2 32 node61 node233

private def node235 : MidTree 4 := .split 1 12 node213 node234

private def node236 : MidTree 4 := .split 0 26 node189 node235

private def node237 : MidTree 4 := .split 0 31 node202 node114

private def node238 : MidTree 4 := .split 0 31 node202 node115

private def node239 : MidTree 4 := .split 2 44 node237 node238

private def node240 : MidTree 4 := .split 0 31 node225 node115

private def node241 : MidTree 4 := .split 2 44 node233 node240

private def node242 : MidTree 4 := .split 1 12 node239 node241

private def node243 : MidTree 4 := .split 0 26 node189 node242

private def node244 : MidTree 4 := .split 2 38 node236 node243

private def node245 : MidTree 4 := .split 0 17 node14 node244

private def node246 : MidTree 4 := .split 2 25 node165 node245

private def node247 : MidTree 4 := .endState node246

private def node248 : MidTree 4 := .ask 2 ![node7, .empty, node11, node247]

private def node249 : MidTree 4 := .endState node248

private def node250 : MidTree 4 := .split 1 26 node132 node132

private def node251 : MidTree 4 := .split 2 18 node250 node250

private def node252 : MidTree 4 := .split 3 22 node61 node251

private def node253 : MidTree 4 := .split 2 28 node250 node250

private def node254 : MidTree 4 := .split 3 22 node15 node253

private def node255 : MidTree 4 := .split 2 23 node252 node254

private def node256 : MidTree 4 := .split 3 29 node255 node1

private def node257 : MidTree 4 := .midState node256

private def node258 : MidTree 4 := .ask 3 ![node257, .empty, .empty, node146]

private def node259 : MidTree 4 := .split 2 19 node141 node258

private def node260 : MidTree 4 := .split 2 18 node16 node16

private def node261 : MidTree 4 := .split 3 28 node260 node1

private def node262 : MidTree 4 := .split 2 28 node16 node16

private def node263 : MidTree 4 := .split 3 28 node262 node1

private def node264 : MidTree 4 := .split 2 23 node261 node263

private def node265 : MidTree 4 := .split 3 35 node264 node1

private def node266 : MidTree 4 := .midState node265

private def node267 : MidTree 4 := .ask 3 ![node266, .empty, .empty, .empty]

private def node268 : MidTree 4 := .split 2 19 node141 node267

private def node269 : MidTree 4 := .split 3 32 node259 node268

private def node270 : MidTree 4 := .split 0 8 node269 node1

private def node271 : MidTree 4 := .split 0 8 node152 node1

private def node272 : MidTree 4 := .split 3 38 node270 node271

private def node273 : MidTree 4 := .split 2 13 node139 node272

private def node274 : MidTree 4 := .split 0 17 node273 node1

private def node275 : MidTree 4 := .split 3 25 node0 node274

private def node276 : MidTree 4 := .endState node275

private def node277 : MidTree 4 := .ask 13 ![node9, node276, .empty, node3]

private def node278 : MidTree 4 := .endState node277

private def node279 : MidTree 4 := .ask 6 ![node150, node249, node278, .empty]

private def node280 : MidTree 4 := .endState node279

private def node281 : MidTree 4 := .ask 18 ![.empty, .empty, node164, node280]

private def node282 : MidTree 4 := .ask 2 ![node135, .empty, .empty, node3]

private def node283 : MidTree 4 := .split 2 19 node132 node132

private def node284 : MidTree 4 := .split 1 16 node283 node283

private def node285 : MidTree 4 := .split 3 22 node61 node284

private def node286 : MidTree 4 := .split 2 29 node132 node132

private def node287 : MidTree 4 := .split 1 16 node286 node286

private def node288 : MidTree 4 := .split 3 22 node15 node287

private def node289 : MidTree 4 := .split 2 24 node285 node288

private def node290 : MidTree 4 := .split 3 29 node289 node1

private def node291 : MidTree 4 := .midState node290

private def node292 : MidTree 4 := .ask 3 ![node291, .empty, .empty, node146]

private def node293 : MidTree 4 := .split 2 22 node282 node292

private def node294 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node146]

private def node295 : MidTree 4 := .split 2 22 node282 node294

private def node296 : MidTree 4 := .split 1 18 node293 node295

private def node297 : MidTree 4 := .split 0 4 node296 node1

private def node298 : MidTree 4 := .split 2 12 node20 node20

private def node299 : MidTree 4 := .split 2 12 node16 node16

private def node300 : MidTree 4 := .split 1 16 node298 node299

private def node301 : MidTree 4 := .split 3 19 node12 node300

private def node302 : MidTree 4 := .split 1 11 node73 node73

private def node303 : MidTree 4 := .split 2 28 node20 node302

private def node304 : MidTree 4 := .split 2 28 node16 node73

private def node305 : MidTree 4 := .split 1 16 node303 node304

private def node306 : MidTree 4 := .split 3 19 node0 node305

private def node307 : MidTree 4 := .split 2 20 node301 node306

private def node308 : MidTree 4 := .split 3 29 node307 node1

private def node309 : MidTree 4 := .endState node308

private def node310 : MidTree 4 := .ask 2 ![node309, .empty, .empty, .empty]

private def node311 : MidTree 4 := .split 2 19 node16 node16

private def node312 : MidTree 4 := .split 1 16 node311 node311

private def node313 : MidTree 4 := .split 3 28 node312 node1

private def node314 : MidTree 4 := .split 2 29 node16 node16

private def node315 : MidTree 4 := .split 1 16 node314 node314

private def node316 : MidTree 4 := .split 3 28 node315 node1

private def node317 : MidTree 4 := .split 2 24 node313 node316

private def node318 : MidTree 4 := .split 3 35 node317 node1

private def node319 : MidTree 4 := .midState node318

private def node320 : MidTree 4 := .ask 3 ![node319, .empty, .empty, .empty]

private def node321 : MidTree 4 := .split 2 22 node310 node320

private def node322 : MidTree 4 := .split 2 12 node51 node51

private def node323 : MidTree 4 := .split 1 20 node322 node299

private def node324 : MidTree 4 := .split 3 19 node12 node323

private def node325 : MidTree 4 := .split 2 28 node51 node196

private def node326 : MidTree 4 := .split 1 20 node325 node304

private def node327 : MidTree 4 := .split 3 19 node0 node326

private def node328 : MidTree 4 := .split 2 20 node324 node327

private def node329 : MidTree 4 := .split 3 29 node328 node1

private def node330 : MidTree 4 := .endState node329

private def node331 : MidTree 4 := .ask 2 ![node330, .empty, .empty, .empty]

private def node332 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node333 : MidTree 4 := .split 2 22 node331 node332

private def node334 : MidTree 4 := .split 1 18 node321 node333

private def node335 : MidTree 4 := .split 0 4 node334 node1

private def node336 : MidTree 4 := .split 3 32 node297 node335

private def node337 : MidTree 4 := .split 1 16 node142 node142

private def node338 : MidTree 4 := .split 3 23 node0 node1

private def node339 : MidTree 4 := .split 1 16 node338 node338

private def node340 : MidTree 4 := .split 2 20 node337 node339

private def node341 : MidTree 4 := .split 3 32 node340 node1

private def node342 : MidTree 4 := .endState node341

private def node343 : MidTree 4 := .ask 2 ![node342, .empty, .empty, .empty]

private def node344 : MidTree 4 := .split 2 22 node343 node151

private def node345 : MidTree 4 := .split 1 20 node142 node142

private def node346 : MidTree 4 := .split 1 20 node338 node338

private def node347 : MidTree 4 := .split 2 20 node345 node346

private def node348 : MidTree 4 := .split 3 32 node347 node1

private def node349 : MidTree 4 := .endState node348

private def node350 : MidTree 4 := .ask 2 ![node349, .empty, .empty, .empty]

private def node351 : MidTree 4 := .split 2 22 node350 node332

private def node352 : MidTree 4 := .split 1 18 node344 node351

private def node353 : MidTree 4 := .split 0 4 node352 node1

private def node354 : MidTree 4 := .split 2 8 node16 node16

private def node355 : MidTree 4 := .split 1 11 node354 node354

private def node356 : MidTree 4 := .split 3 28 node355 node1

private def node357 : MidTree 4 := .split 2 16 node16 node16

private def node358 : MidTree 4 := .split 1 11 node357 node357

private def node359 : MidTree 4 := .split 3 28 node358 node1

private def node360 : MidTree 4 := .split 2 12 node356 node359

private def node361 : MidTree 4 := .split 1 21 node354 node354

private def node362 : MidTree 4 := .split 3 28 node361 node1

private def node363 : MidTree 4 := .split 1 21 node357 node357

private def node364 : MidTree 4 := .split 3 28 node363 node1

private def node365 : MidTree 4 := .split 2 12 node362 node364

private def node366 : MidTree 4 := .split 1 16 node360 node365

private def node367 : MidTree 4 := .split 3 35 node366 node1

private def node368 : MidTree 4 := .split 2 24 node16 node16

private def node369 : MidTree 4 := .split 1 11 node368 node368

private def node370 : MidTree 4 := .split 3 28 node369 node1

private def node371 : MidTree 4 := .split 3 28 node302 node1

private def node372 : MidTree 4 := .split 2 28 node370 node371

private def node373 : MidTree 4 := .split 1 21 node368 node368

private def node374 : MidTree 4 := .split 3 28 node373 node1

private def node375 : MidTree 4 := .split 1 21 node73 node73

private def node376 : MidTree 4 := .split 3 28 node375 node1

private def node377 : MidTree 4 := .split 2 28 node374 node376

private def node378 : MidTree 4 := .split 1 16 node372 node377

private def node379 : MidTree 4 := .split 3 35 node378 node1

private def node380 : MidTree 4 := .split 2 20 node367 node379

private def node381 : MidTree 4 := .endState node380

private def node382 : MidTree 4 := .ask 2 ![node381, .empty, .empty, .empty]

private def node383 : MidTree 4 := .split 2 22 node382 node151

private def node384 : MidTree 4 := .split 1 15 node354 node354

private def node385 : MidTree 4 := .split 3 28 node384 node1

private def node386 : MidTree 4 := .split 1 15 node357 node357

private def node387 : MidTree 4 := .split 3 28 node386 node1

private def node388 : MidTree 4 := .split 2 12 node385 node387

private def node389 : MidTree 4 := .split 1 25 node354 node354

private def node390 : MidTree 4 := .split 3 28 node389 node1

private def node391 : MidTree 4 := .split 1 25 node357 node357

private def node392 : MidTree 4 := .split 3 28 node391 node1

private def node393 : MidTree 4 := .split 2 12 node390 node392

private def node394 : MidTree 4 := .split 1 20 node388 node393

private def node395 : MidTree 4 := .split 3 35 node394 node1

private def node396 : MidTree 4 := .split 1 15 node368 node368

private def node397 : MidTree 4 := .split 3 28 node396 node1

private def node398 : MidTree 4 := .split 3 28 node196 node1

private def node399 : MidTree 4 := .split 2 28 node397 node398

private def node400 : MidTree 4 := .split 1 25 node368 node368

private def node401 : MidTree 4 := .split 3 28 node400 node1

private def node402 : MidTree 4 := .split 1 25 node73 node73

private def node403 : MidTree 4 := .split 3 28 node402 node1

private def node404 : MidTree 4 := .split 2 28 node401 node403

private def node405 : MidTree 4 := .split 1 20 node399 node404

private def node406 : MidTree 4 := .split 3 35 node405 node1

private def node407 : MidTree 4 := .split 2 20 node395 node406

private def node408 : MidTree 4 := .endState node407

private def node409 : MidTree 4 := .ask 2 ![node408, .empty, .empty, .empty]

private def node410 : MidTree 4 := .split 2 22 node409 node332

private def node411 : MidTree 4 := .split 1 18 node383 node410

private def node412 : MidTree 4 := .split 0 4 node411 node1

private def node413 : MidTree 4 := .split 3 44 node353 node412

private def node414 : MidTree 4 := .split 3 38 node336 node413

private def node415 : MidTree 4 := .split 3 25 node0 node414

private def node416 : MidTree 4 := .midState node415

private def node417 : MidTree 4 := .ask 13 ![.empty, .empty, node416, node3]

private def node418 : MidTree 4 := .endState node417

private def node419 : MidTree 4 := .ask 9 ![.empty, node418, .empty, node3]

private def node420 : MidTree 4 := .endState node419

private def node421 : MidTree 4 := .endState node12

private def node422 : MidTree 4 := .ask 9 ![.empty, .empty, node137, node421]

private def node423 : MidTree 4 := .midState node16

private def node424 : MidTree 4 := .ask 3 ![node423, .empty, .empty, node146]

private def node425 : MidTree 4 := .split 2 19 node141 node424

private def node426 : MidTree 4 := .split 3 20 node12 node425

private def node427 : MidTree 4 := .split 2 13 node422 node426

private def node428 : MidTree 4 := .split 3 13 node165 node427

private def node429 : MidTree 4 := .split 0 3 node332 node1

private def node430 : MidTree 4 := .split 2 32 node429 node429

private def node431 : MidTree 4 := .split 3 44 node430 node430

private def node432 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node433 : MidTree 4 := .split 1 22 node431 node432

private def node434 : MidTree 4 := .split 0 6 node433 node1

private def node435 : MidTree 4 := .split 3 44 node429 node429

private def node436 : MidTree 4 := .split 1 22 node435 node432

private def node437 : MidTree 4 := .split 0 6 node436 node1

private def node438 : MidTree 4 := .split 2 36 node434 node437

private def node439 : MidTree 4 := .split 0 6 node432 node1

private def node440 : MidTree 4 := .split 2 36 node439 node439

private def node441 : MidTree 4 := .split 1 28 node438 node440

private def node442 : MidTree 4 := .midState node441

private def node443 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, node442]

private def node444 : MidTree 4 := .endState node443

private def node445 : MidTree 4 := .midState node61

private def node446 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node445]

private def node447 : MidTree 4 := .split 2 21 node136 node446

private def node448 : MidTree 4 := .split 1 28 node447 node447

private def node449 : MidTree 4 := .split 1 19 node8 node8

private def node450 : MidTree 4 := .split 2 8 node449 node449

private def node451 : MidTree 4 := .split 1 24 node8 node8

private def node452 : MidTree 4 := .split 2 8 node451 node451

private def node453 : MidTree 4 := .split 1 21 node450 node452

private def node454 : MidTree 4 := .split 3 22 node61 node453

private def node455 : MidTree 4 := .split 2 16 node449 node449

private def node456 : MidTree 4 := .split 2 16 node451 node451

private def node457 : MidTree 4 := .split 1 21 node455 node456

private def node458 : MidTree 4 := .split 3 22 node61 node457

private def node459 : MidTree 4 := .split 2 12 node454 node458

private def node460 : MidTree 4 := .split 1 29 node8 node8

private def node461 : MidTree 4 := .split 2 8 node460 node460

private def node462 : MidTree 4 := .split 2 8 node8 node8

private def node463 : MidTree 4 := .split 1 31 node461 node462

private def node464 : MidTree 4 := .split 3 22 node61 node463

private def node465 : MidTree 4 := .split 2 16 node460 node460

private def node466 : MidTree 4 := .split 2 16 node8 node8

private def node467 : MidTree 4 := .split 1 31 node465 node466

private def node468 : MidTree 4 := .split 3 22 node61 node467

private def node469 : MidTree 4 := .split 2 12 node464 node468

private def node470 : MidTree 4 := .split 1 26 node459 node469

private def node471 : MidTree 4 := .split 3 16 node12 node470

private def node472 : MidTree 4 := .split 2 24 node449 node449

private def node473 : MidTree 4 := .split 2 24 node451 node451

private def node474 : MidTree 4 := .split 1 21 node472 node473

private def node475 : MidTree 4 := .split 3 22 node61 node474

private def node476 : MidTree 4 := .split 2 32 node449 node449

private def node477 : MidTree 4 := .split 2 32 node451 node451

private def node478 : MidTree 4 := .split 1 21 node476 node477

private def node479 : MidTree 4 := .split 3 22 node0 node478

private def node480 : MidTree 4 := .split 2 28 node475 node479

private def node481 : MidTree 4 := .split 2 24 node460 node460

private def node482 : MidTree 4 := .split 2 24 node8 node8

private def node483 : MidTree 4 := .split 1 31 node481 node482

private def node484 : MidTree 4 := .split 3 22 node61 node483

private def node485 : MidTree 4 := .split 2 32 node460 node460

private def node486 : MidTree 4 := .split 2 32 node8 node8

private def node487 : MidTree 4 := .split 1 31 node485 node486

private def node488 : MidTree 4 := .split 3 22 node0 node487

private def node489 : MidTree 4 := .split 2 28 node484 node488

private def node490 : MidTree 4 := .split 1 26 node480 node489

private def node491 : MidTree 4 := .split 3 16 node0 node490

private def node492 : MidTree 4 := .split 2 20 node471 node491

private def node493 : MidTree 4 := .split 3 27 node492 node1

private def node494 : MidTree 4 := .endState node493

private def node495 : MidTree 4 := .ask 2 ![node494, .empty, .empty, .empty]

private def node496 : MidTree 4 := .split 2 21 node495 node446

private def node497 : MidTree 4 := .split 1 23 node8 node8

private def node498 : MidTree 4 := .split 2 8 node497 node497

private def node499 : MidTree 4 := .split 1 28 node8 node8

private def node500 : MidTree 4 := .split 2 8 node499 node499

private def node501 : MidTree 4 := .split 1 25 node498 node500

private def node502 : MidTree 4 := .split 3 22 node61 node501

private def node503 : MidTree 4 := .split 2 16 node497 node497

private def node504 : MidTree 4 := .split 2 16 node499 node499

private def node505 : MidTree 4 := .split 1 25 node503 node504

private def node506 : MidTree 4 := .split 3 22 node61 node505

private def node507 : MidTree 4 := .split 2 12 node502 node506

private def node508 : MidTree 4 := .split 1 33 node8 node8

private def node509 : MidTree 4 := .split 2 8 node508 node508

private def node510 : MidTree 4 := .split 1 35 node509 node462

private def node511 : MidTree 4 := .split 3 22 node15 node510

private def node512 : MidTree 4 := .split 2 16 node508 node508

private def node513 : MidTree 4 := .split 1 35 node512 node466

private def node514 : MidTree 4 := .split 3 22 node15 node513

private def node515 : MidTree 4 := .split 2 12 node511 node514

private def node516 : MidTree 4 := .split 1 30 node507 node515

private def node517 : MidTree 4 := .split 3 16 node15 node516

private def node518 : MidTree 4 := .split 2 24 node497 node497

private def node519 : MidTree 4 := .split 2 24 node499 node499

private def node520 : MidTree 4 := .split 1 25 node518 node519

private def node521 : MidTree 4 := .split 3 22 node61 node520

private def node522 : MidTree 4 := .split 2 32 node497 node497

private def node523 : MidTree 4 := .split 2 32 node499 node499

private def node524 : MidTree 4 := .split 1 25 node522 node523

private def node525 : MidTree 4 := .split 3 22 node0 node524

private def node526 : MidTree 4 := .split 2 28 node521 node525

private def node527 : MidTree 4 := .split 2 24 node508 node508

private def node528 : MidTree 4 := .split 1 35 node527 node482

private def node529 : MidTree 4 := .split 3 22 node15 node528

private def node530 : MidTree 4 := .split 2 32 node508 node508

private def node531 : MidTree 4 := .split 1 35 node530 node486

private def node532 : MidTree 4 := .split 3 22 node0 node531

private def node533 : MidTree 4 := .split 2 28 node529 node532

private def node534 : MidTree 4 := .split 1 30 node526 node533

private def node535 : MidTree 4 := .split 3 16 node0 node534

private def node536 : MidTree 4 := .split 2 20 node517 node535

private def node537 : MidTree 4 := .split 3 27 node536 node1

private def node538 : MidTree 4 := .endState node537

private def node539 : MidTree 4 := .ask 2 ![node538, .empty, .empty, .empty]

private def node540 : MidTree 4 := .split 2 21 node539 node446

private def node541 : MidTree 4 := .split 1 28 node496 node540

private def node542 : MidTree 4 := .split 3 28 node448 node541

private def node543 : MidTree 4 := .split 0 4 node542 node1

private def node544 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, node13]

private def node545 : MidTree 4 := .split 1 23 node260 node260

private def node546 : MidTree 4 := .split 3 28 node545 node1

private def node547 : MidTree 4 := .split 1 23 node262 node262

private def node548 : MidTree 4 := .split 3 28 node547 node1

private def node549 : MidTree 4 := .split 2 23 node546 node548

private def node550 : MidTree 4 := .split 3 35 node549 node1

private def node551 : MidTree 4 := .midState node550

private def node552 : MidTree 4 := .ask 3 ![node551, .empty, .empty, .empty]

private def node553 : MidTree 4 := .split 2 25 node552 node332

private def node554 : MidTree 4 := .split 1 29 node260 node260

private def node555 : MidTree 4 := .split 3 28 node554 node1

private def node556 : MidTree 4 := .split 1 29 node262 node262

private def node557 : MidTree 4 := .split 3 28 node556 node1

private def node558 : MidTree 4 := .split 2 23 node555 node557

private def node559 : MidTree 4 := .split 3 35 node558 node1

private def node560 : MidTree 4 := .midState node559

private def node561 : MidTree 4 := .ask 3 ![node560, .empty, .empty, .empty]

private def node562 : MidTree 4 := .split 2 25 node561 node332

private def node563 : MidTree 4 := .split 1 26 node553 node562

private def node564 : MidTree 4 := .split 2 29 node563 node332

private def node565 : MidTree 4 := .midState node564

private def node566 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node565]

private def node567 : MidTree 4 := .split 2 27 node544 node566

private def node568 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node13]

private def node569 : MidTree 4 := .split 1 23 node429 node429

private def node570 : MidTree 4 := .split 3 36 node569 node432

private def node571 : MidTree 4 := .split 2 25 node552 node570

private def node572 : MidTree 4 := .split 3 36 node429 node432

private def node573 : MidTree 4 := .split 2 25 node561 node572

private def node574 : MidTree 4 := .split 1 26 node571 node573

private def node575 : MidTree 4 := .split 2 33 node570 node570

private def node576 : MidTree 4 := .split 2 33 node572 node572

private def node577 : MidTree 4 := .split 1 26 node575 node576

private def node578 : MidTree 4 := .split 2 29 node574 node577

private def node579 : MidTree 4 := .midState node578

private def node580 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node579]

private def node581 : MidTree 4 := .split 2 27 node568 node580

private def node582 : MidTree 4 := .split 0 2 node567 node581

private def node583 : MidTree 4 := .split 1 27 node260 node260

private def node584 : MidTree 4 := .split 3 28 node583 node1

private def node585 : MidTree 4 := .split 1 27 node262 node262

private def node586 : MidTree 4 := .split 3 28 node585 node1

private def node587 : MidTree 4 := .split 2 23 node584 node586

private def node588 : MidTree 4 := .split 3 35 node587 node1

private def node589 : MidTree 4 := .midState node588

private def node590 : MidTree 4 := .ask 3 ![node589, .empty, .empty, .empty]

private def node591 : MidTree 4 := .split 2 25 node590 node332

private def node592 : MidTree 4 := .split 1 33 node260 node260

private def node593 : MidTree 4 := .split 3 28 node592 node1

private def node594 : MidTree 4 := .split 1 33 node262 node262

private def node595 : MidTree 4 := .split 3 28 node594 node1

private def node596 : MidTree 4 := .split 2 23 node593 node595

private def node597 : MidTree 4 := .split 3 35 node596 node1

private def node598 : MidTree 4 := .midState node597

private def node599 : MidTree 4 := .ask 3 ![node598, .empty, .empty, .empty]

private def node600 : MidTree 4 := .split 2 25 node599 node332

private def node601 : MidTree 4 := .split 1 30 node591 node600

private def node602 : MidTree 4 := .split 2 29 node601 node332

private def node603 : MidTree 4 := .midState node602

private def node604 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node603]

private def node605 : MidTree 4 := .split 2 27 node544 node604

private def node606 : MidTree 4 := .split 1 27 node429 node429

private def node607 : MidTree 4 := .split 3 36 node606 node432

private def node608 : MidTree 4 := .split 2 25 node590 node607

private def node609 : MidTree 4 := .split 2 25 node599 node572

private def node610 : MidTree 4 := .split 1 30 node608 node609

private def node611 : MidTree 4 := .split 2 33 node607 node607

private def node612 : MidTree 4 := .split 1 30 node611 node576

private def node613 : MidTree 4 := .split 2 29 node610 node612

private def node614 : MidTree 4 := .midState node613

private def node615 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node614]

private def node616 : MidTree 4 := .split 2 27 node568 node615

private def node617 : MidTree 4 := .split 0 2 node605 node616

private def node618 : MidTree 4 := .split 1 28 node582 node617

private def node619 : MidTree 4 := .split 3 38 node553 node151

private def node620 : MidTree 4 := .split 3 38 node562 node151

private def node621 : MidTree 4 := .split 1 26 node619 node620

private def node622 : MidTree 4 := .split 2 29 node621 node332

private def node623 : MidTree 4 := .midState node622

private def node624 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node623]

private def node625 : MidTree 4 := .split 2 27 node544 node624

private def node626 : MidTree 4 := .split 3 35 node429 node432

private def node627 : MidTree 4 := .split 1 23 node626 node626

private def node628 : MidTree 4 := .split 2 25 node552 node627

private def node629 : MidTree 4 := .split 3 38 node628 node151

private def node630 : MidTree 4 := .split 2 25 node561 node626

private def node631 : MidTree 4 := .split 3 38 node630 node151

private def node632 : MidTree 4 := .split 1 26 node629 node631

private def node633 : MidTree 4 := .split 2 33 node627 node627

private def node634 : MidTree 4 := .split 3 38 node633 node432

private def node635 : MidTree 4 := .split 2 33 node626 node626

private def node636 : MidTree 4 := .split 3 38 node635 node432

private def node637 : MidTree 4 := .split 1 26 node634 node636

private def node638 : MidTree 4 := .split 2 29 node632 node637

private def node639 : MidTree 4 := .midState node638

private def node640 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node639]

private def node641 : MidTree 4 := .split 2 27 node568 node640

private def node642 : MidTree 4 := .split 0 2 node625 node641

private def node643 : MidTree 4 := .split 3 38 node591 node151

private def node644 : MidTree 4 := .split 3 38 node600 node151

private def node645 : MidTree 4 := .split 1 30 node643 node644

private def node646 : MidTree 4 := .split 2 29 node645 node332

private def node647 : MidTree 4 := .midState node646

private def node648 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node647]

private def node649 : MidTree 4 := .split 2 27 node544 node648

private def node650 : MidTree 4 := .split 1 27 node626 node626

private def node651 : MidTree 4 := .split 2 25 node590 node650

private def node652 : MidTree 4 := .split 3 38 node651 node151

private def node653 : MidTree 4 := .split 2 25 node599 node626

private def node654 : MidTree 4 := .split 3 38 node653 node151

private def node655 : MidTree 4 := .split 1 30 node652 node654

private def node656 : MidTree 4 := .split 2 33 node650 node650

private def node657 : MidTree 4 := .split 3 38 node656 node432

private def node658 : MidTree 4 := .split 1 30 node657 node636

private def node659 : MidTree 4 := .split 2 29 node655 node658

private def node660 : MidTree 4 := .midState node659

private def node661 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node660]

private def node662 : MidTree 4 := .split 2 27 node568 node661

private def node663 : MidTree 4 := .split 0 2 node649 node662

private def node664 : MidTree 4 := .split 1 28 node642 node663

private def node665 : MidTree 4 := .split 3 28 node618 node664

private def node666 : MidTree 4 := .split 0 4 node665 node1

private def node667 : MidTree 4 := .split 2 24 node543 node666

private def node668 : MidTree 4 := .split 1 21 node16 node16

private def node669 : MidTree 4 := .split 2 12 node668 node668

private def node670 : MidTree 4 := .split 1 26 node669 node299

private def node671 : MidTree 4 := .split 3 19 node12 node670

private def node672 : MidTree 4 := .split 2 28 node668 node375

private def node673 : MidTree 4 := .split 1 26 node672 node304

private def node674 : MidTree 4 := .split 3 19 node0 node673

private def node675 : MidTree 4 := .split 2 20 node671 node674

private def node676 : MidTree 4 := .split 3 29 node675 node1

private def node677 : MidTree 4 := .endState node676

private def node678 : MidTree 4 := .ask 2 ![node677, .empty, .empty, .empty]

private def node679 : MidTree 4 := .split 2 21 node678 node332

private def node680 : MidTree 4 := .split 3 27 node450 node1

private def node681 : MidTree 4 := .split 3 27 node452 node1

private def node682 : MidTree 4 := .split 1 21 node680 node681

private def node683 : MidTree 4 := .split 3 27 node455 node1

private def node684 : MidTree 4 := .split 3 27 node456 node1

private def node685 : MidTree 4 := .split 1 21 node683 node684

private def node686 : MidTree 4 := .split 2 12 node682 node685

private def node687 : MidTree 4 := .split 3 22 node61 node686

private def node688 : MidTree 4 := .split 3 27 node461 node1

private def node689 : MidTree 4 := .split 3 27 node462 node1

private def node690 : MidTree 4 := .split 1 31 node688 node689

private def node691 : MidTree 4 := .split 3 27 node465 node1

private def node692 : MidTree 4 := .split 3 27 node466 node1

private def node693 : MidTree 4 := .split 1 31 node691 node692

private def node694 : MidTree 4 := .split 2 12 node690 node693

private def node695 : MidTree 4 := .split 3 22 node61 node694

private def node696 : MidTree 4 := .split 1 26 node687 node695

private def node697 : MidTree 4 := .split 3 27 node472 node1

private def node698 : MidTree 4 := .split 3 27 node473 node1

private def node699 : MidTree 4 := .split 1 21 node697 node698

private def node700 : MidTree 4 := .split 3 27 node476 node1

private def node701 : MidTree 4 := .split 3 27 node477 node1

private def node702 : MidTree 4 := .split 1 21 node700 node701

private def node703 : MidTree 4 := .split 2 28 node699 node702

private def node704 : MidTree 4 := .split 3 22 node0 node703

private def node705 : MidTree 4 := .split 3 27 node481 node1

private def node706 : MidTree 4 := .split 3 27 node482 node1

private def node707 : MidTree 4 := .split 1 31 node705 node706

private def node708 : MidTree 4 := .split 3 27 node485 node1

private def node709 : MidTree 4 := .split 3 27 node486 node1

private def node710 : MidTree 4 := .split 1 31 node708 node709

private def node711 : MidTree 4 := .split 2 28 node707 node710

private def node712 : MidTree 4 := .split 3 22 node0 node711

private def node713 : MidTree 4 := .split 1 26 node704 node712

private def node714 : MidTree 4 := .split 2 20 node696 node713

private def node715 : MidTree 4 := .split 3 31 node714 node1

private def node716 : MidTree 4 := .endState node715

private def node717 : MidTree 4 := .ask 2 ![node716, .empty, .empty, .empty]

private def node718 : MidTree 4 := .split 2 21 node717 node332

private def node719 : MidTree 4 := .split 3 36 node679 node718

private def node720 : MidTree 4 := .split 1 25 node16 node16

private def node721 : MidTree 4 := .split 2 12 node720 node720

private def node722 : MidTree 4 := .split 1 30 node721 node299

private def node723 : MidTree 4 := .split 3 19 node15 node722

private def node724 : MidTree 4 := .split 2 28 node720 node402

private def node725 : MidTree 4 := .split 1 30 node724 node304

private def node726 : MidTree 4 := .split 3 19 node0 node725

private def node727 : MidTree 4 := .split 2 20 node723 node726

private def node728 : MidTree 4 := .split 3 29 node727 node1

private def node729 : MidTree 4 := .endState node728

private def node730 : MidTree 4 := .ask 2 ![node729, .empty, .empty, .empty]

private def node731 : MidTree 4 := .split 2 21 node730 node332

private def node732 : MidTree 4 := .split 3 27 node498 node1

private def node733 : MidTree 4 := .split 3 27 node500 node1

private def node734 : MidTree 4 := .split 1 25 node732 node733

private def node735 : MidTree 4 := .split 3 27 node503 node1

private def node736 : MidTree 4 := .split 3 27 node504 node1

private def node737 : MidTree 4 := .split 1 25 node735 node736

private def node738 : MidTree 4 := .split 2 12 node734 node737

private def node739 : MidTree 4 := .split 3 22 node61 node738

private def node740 : MidTree 4 := .split 3 27 node509 node1

private def node741 : MidTree 4 := .split 1 35 node740 node689

private def node742 : MidTree 4 := .split 3 27 node512 node1

private def node743 : MidTree 4 := .split 1 35 node742 node692

private def node744 : MidTree 4 := .split 2 12 node741 node743

private def node745 : MidTree 4 := .split 3 22 node15 node744

private def node746 : MidTree 4 := .split 1 30 node739 node745

private def node747 : MidTree 4 := .split 3 27 node518 node1

private def node748 : MidTree 4 := .split 3 27 node519 node1

private def node749 : MidTree 4 := .split 1 25 node747 node748

private def node750 : MidTree 4 := .split 3 27 node522 node1

private def node751 : MidTree 4 := .split 3 27 node523 node1

private def node752 : MidTree 4 := .split 1 25 node750 node751

private def node753 : MidTree 4 := .split 2 28 node749 node752

private def node754 : MidTree 4 := .split 3 22 node0 node753

private def node755 : MidTree 4 := .split 3 27 node527 node1

private def node756 : MidTree 4 := .split 1 35 node755 node706

private def node757 : MidTree 4 := .split 3 27 node530 node1

private def node758 : MidTree 4 := .split 1 35 node757 node709

private def node759 : MidTree 4 := .split 2 28 node756 node758

private def node760 : MidTree 4 := .split 3 22 node0 node759

private def node761 : MidTree 4 := .split 1 30 node754 node760

private def node762 : MidTree 4 := .split 2 20 node746 node761

private def node763 : MidTree 4 := .split 3 31 node762 node1

private def node764 : MidTree 4 := .endState node763

private def node765 : MidTree 4 := .ask 2 ![node764, .empty, .empty, .empty]

private def node766 : MidTree 4 := .split 2 21 node765 node332

private def node767 : MidTree 4 := .split 3 36 node731 node766

private def node768 : MidTree 4 := .split 1 28 node719 node767

private def node769 : MidTree 4 := .split 0 4 node768 node1

private def node770 : MidTree 4 := .split 0 4 node332 node1

private def node771 : MidTree 4 := .split 2 24 node769 node770

private def node772 : MidTree 4 := .split 3 32 node667 node771

private def node773 : MidTree 4 := .midState node772

private def node774 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node775 : MidTree 4 := .split 1 22 node770 node770

private def node776 : MidTree 4 := .split 2 25 node775 node432

private def node777 : MidTree 4 := .split 0 2 node774 node776

private def node778 : MidTree 4 := .split 1 26 node770 node770

private def node779 : MidTree 4 := .split 2 25 node778 node432

private def node780 : MidTree 4 := .split 0 2 node774 node779

private def node781 : MidTree 4 := .split 1 24 node777 node780

private def node782 : MidTree 4 := .split 2 27 node781 node432

private def node783 : MidTree 4 := .split 0 5 node782 node1

private def node784 : MidTree 4 := .split 1 30 node770 node770

private def node785 : MidTree 4 := .split 2 25 node784 node432

private def node786 : MidTree 4 := .split 0 2 node774 node785

private def node787 : MidTree 4 := .split 2 25 node770 node432

private def node788 : MidTree 4 := .split 0 2 node774 node787

private def node789 : MidTree 4 := .split 1 32 node786 node788

private def node790 : MidTree 4 := .split 2 27 node789 node432

private def node791 : MidTree 4 := .split 0 5 node790 node1

private def node792 : MidTree 4 := .split 1 28 node783 node791

private def node793 : MidTree 4 := .endState node792

private def node794 : MidTree 4 := .split 2 22 node773 node793

private def node795 : MidTree 4 := .split 0 5 node432 node1

private def node796 : MidTree 4 := .split 1 28 node795 node795

private def node797 : MidTree 4 := .split 2 41 node796 node796

private def node798 : MidTree 4 := .endState node797

private def node799 : MidTree 4 := .split 2 31 node794 node798

private def node800 : MidTree 4 := .ask 18 ![.empty, .empty, node444, node799]

private def node801 : MidTree 4 := .split 2 25 node428 node800

private def node802 : MidTree 4 := .endState node801

private def node803 : MidTree 4 := .ask 14 ![.empty, node802, node13, .empty]

private def node804 : MidTree 4 := .endState node803

private def node805 : MidTree 4 := .ask 2 ![.empty, .empty, node420, node804]

private def node806 : MidTree 4 := .endState node805

private def node807 : MidTree 4 := .ask 18 ![.empty, .empty, node9, node2]

private def node808 : MidTree 4 := .endState node807

private def node809 : MidTree 4 := .endState node338

private def node810 : MidTree 4 := .ask 12 ![.empty, node808, node809, node2]

private def node811 : MidTree 4 := .endState node810

private def node812 : MidTree 4 := .split 3 44 node770 node770

private def node813 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, .empty]

private def node814 : MidTree 4 := .split 1 22 node812 node813

private def node815 : MidTree 4 := .split 2 36 node814 node814

private def node816 : MidTree 4 := .split 0 9 node815 node1

private def node817 : MidTree 4 := .split 0 9 node813 node1

private def node818 : MidTree 4 := .split 1 28 node816 node817

private def node819 : MidTree 4 := .split 0 18 node818 node1

private def node820 : MidTree 4 := .midState node819

private def node821 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, node820]

private def node822 : MidTree 4 := .endState node821

private def node823 : MidTree 4 := .split 0 4 node448 node1

private def node824 : MidTree 4 := .split 2 12 node142 node142

private def node825 : MidTree 4 := .split 1 26 node824 node824

private def node826 : MidTree 4 := .split 3 17 node12 node825

private def node827 : MidTree 4 := .split 2 28 node142 node338

private def node828 : MidTree 4 := .split 1 26 node827 node827

private def node829 : MidTree 4 := .split 3 17 node0 node828

private def node830 : MidTree 4 := .split 2 20 node826 node829

private def node831 : MidTree 4 := .split 3 28 node830 node1

private def node832 : MidTree 4 := .endState node831

private def node833 : MidTree 4 := .ask 2 ![node832, .empty, .empty, .empty]

private def node834 : MidTree 4 := .split 2 23 node132 node132

private def node835 : MidTree 4 := .split 3 33 node834 node1

private def node836 : MidTree 4 := .midState node835

private def node837 : MidTree 4 := .ask 3 ![node836, .empty, .empty, .empty]

private def node838 : MidTree 4 := .split 2 21 node833 node837

private def node839 : MidTree 4 := .split 1 30 node824 node824

private def node840 : MidTree 4 := .split 3 17 node15 node839

private def node841 : MidTree 4 := .split 1 30 node827 node827

private def node842 : MidTree 4 := .split 3 17 node0 node841

private def node843 : MidTree 4 := .split 2 20 node840 node842

private def node844 : MidTree 4 := .split 3 28 node843 node1

private def node845 : MidTree 4 := .endState node844

private def node846 : MidTree 4 := .ask 2 ![node845, .empty, .empty, .empty]

private def node847 : MidTree 4 := .split 2 21 node846 node837

private def node848 : MidTree 4 := .split 1 28 node838 node847

private def node849 : MidTree 4 := .split 0 4 node848 node1

private def node850 : MidTree 4 := .split 3 30 node823 node849

private def node851 : MidTree 4 := .split 3 37 node569 node432

private def node852 : MidTree 4 := .split 2 25 node552 node851

private def node853 : MidTree 4 := .split 3 37 node429 node432

private def node854 : MidTree 4 := .split 2 25 node561 node853

private def node855 : MidTree 4 := .split 1 26 node852 node854

private def node856 : MidTree 4 := .split 2 33 node569 node569

private def node857 : MidTree 4 := .split 3 37 node856 node432

private def node858 : MidTree 4 := .split 2 33 node429 node429

private def node859 : MidTree 4 := .split 3 37 node858 node432

private def node860 : MidTree 4 := .split 1 26 node857 node859

private def node861 : MidTree 4 := .split 2 29 node855 node860

private def node862 : MidTree 4 := .midState node861

private def node863 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node862]

private def node864 : MidTree 4 := .split 2 27 node568 node863

private def node865 : MidTree 4 := .split 0 2 node567 node864

private def node866 : MidTree 4 := .split 3 27 node582 node865

private def node867 : MidTree 4 := .split 3 37 node606 node432

private def node868 : MidTree 4 := .split 2 25 node590 node867

private def node869 : MidTree 4 := .split 2 25 node599 node853

private def node870 : MidTree 4 := .split 1 30 node868 node869

private def node871 : MidTree 4 := .split 2 33 node606 node606

private def node872 : MidTree 4 := .split 3 37 node871 node432

private def node873 : MidTree 4 := .split 1 30 node872 node859

private def node874 : MidTree 4 := .split 2 29 node870 node873

private def node875 : MidTree 4 := .midState node874

private def node876 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node875]

private def node877 : MidTree 4 := .split 2 27 node568 node876

private def node878 : MidTree 4 := .split 0 2 node605 node877

private def node879 : MidTree 4 := .split 3 27 node617 node878

private def node880 : MidTree 4 := .split 1 28 node866 node879

private def node881 : MidTree 4 := .split 0 4 node880 node1

private def node882 : MidTree 4 := .split 2 26 node132 node132

private def node883 : MidTree 4 := .split 3 33 node882 node1

private def node884 : MidTree 4 := .midState node883

private def node885 : MidTree 4 := .ask 3 ![node884, .empty, .empty, .empty]

private def node886 : MidTree 4 := .split 3 40 node574 node151

private def node887 : MidTree 4 := .split 3 40 node577 node432

private def node888 : MidTree 4 := .split 2 29 node886 node887

private def node889 : MidTree 4 := .midState node888

private def node890 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node889]

private def node891 : MidTree 4 := .split 2 27 node885 node890

private def node892 : MidTree 4 := .split 0 2 node774 node891

private def node893 : MidTree 4 := .split 3 40 node610 node151

private def node894 : MidTree 4 := .split 3 40 node612 node432

private def node895 : MidTree 4 := .split 2 29 node893 node894

private def node896 : MidTree 4 := .midState node895

private def node897 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node896]

private def node898 : MidTree 4 := .split 2 27 node885 node897

private def node899 : MidTree 4 := .split 0 2 node774 node898

private def node900 : MidTree 4 := .split 1 28 node892 node899

private def node901 : MidTree 4 := .split 0 4 node900 node1

private def node902 : MidTree 4 := .split 3 30 node881 node901

private def node903 : MidTree 4 := .split 2 24 node850 node902

private def node904 : MidTree 4 := .split 0 9 node903 node1

private def node905 : MidTree 4 := .midState node904

private def node906 : MidTree 4 := .split 1 28 node770 node770

private def node907 : MidTree 4 := .split 0 8 node906 node1

private def node908 : MidTree 4 := .endState node907

private def node909 : MidTree 4 := .split 2 22 node905 node908

private def node910 : MidTree 4 := .split 0 17 node909 node2

private def node911 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, .empty]

private def node912 : MidTree 4 := .split 0 8 node911 node1

private def node913 : MidTree 4 := .split 2 41 node912 node912

private def node914 : MidTree 4 := .split 0 17 node913 node1

private def node915 : MidTree 4 := .endState node914

private def node916 : MidTree 4 := .split 2 31 node910 node915

private def node917 : MidTree 4 := .ask 18 ![.empty, .empty, node822, node916]

private def node918 : MidTree 4 := .split 2 25 node15 node917

private def node919 : MidTree 4 := .endState node918

private def node920 : MidTree 4 := .ask 14 ![node811, node919, node3, .empty]

private def node921 : MidTree 4 := .endState node920

private def node922 : MidTree 4 := .ask 0 ![node806, .empty, .empty, node921]

private def node923 : MidTree 4 := .split 1 25 node281 node922

private def node924 : MidTree 4 := .split 2 25 node0 node923

private def node925 : MidTree 4 := .ask 12 ![.empty, .empty, node9, node2]

private def node926 : MidTree 4 := .endState node925

private def node927 : MidTree 4 := .ask 16 ![.empty, node926, node9, node2]

private def node928 : MidTree 4 := .endState node927

private def node929 : MidTree 4 := .endState node73

private def node930 : MidTree 4 := .ask 18 ![node928, .empty, node929, node2]

private def node931 : MidTree 4 := .ask 14 ![.empty, node808, node9, node2]

private def node932 : MidTree 4 := .endState node931

private def node933 : MidTree 4 := .split 1 24 node132 node132

private def node934 : MidTree 4 := .split 0 26 node933 node933

private def node935 : MidTree 4 := .split 3 22 node61 node934

private def node936 : MidTree 4 := .split 1 34 node132 node132

private def node937 : MidTree 4 := .split 0 26 node936 node936

private def node938 : MidTree 4 := .split 3 22 node15 node937

private def node939 : MidTree 4 := .split 1 29 node935 node938

private def node940 : MidTree 4 := .split 3 14 node15 node939

private def node941 : MidTree 4 := .endState node940

private def node942 : MidTree 4 := .ask 12 ![node932, node808, node941, node2]

private def node943 : MidTree 4 := .split 0 30 node77 node77

private def node944 : MidTree 4 := .split 3 20 node0 node943

private def node945 : MidTree 4 := .split 1 31 node73 node73

private def node946 : MidTree 4 := .split 0 30 node945 node945

private def node947 : MidTree 4 := .split 3 20 node0 node946

private def node948 : MidTree 4 := .split 1 27 node944 node947

private def node949 : MidTree 4 := .split 3 13 node0 node948

private def node950 : MidTree 4 := .endState node949

private def node951 : MidTree 4 := .ask 18 ![.empty, .empty, node950, .empty]

private def node952 : MidTree 4 := .split 1 21 node338 node338

private def node953 : MidTree 4 := .split 0 29 node952 node952

private def node954 : MidTree 4 := .split 3 28 node953 node1

private def node955 : MidTree 4 := .split 0 29 node338 node338

private def node956 : MidTree 4 := .split 3 28 node955 node1

private def node957 : MidTree 4 := .split 1 26 node954 node956

private def node958 : MidTree 4 := .split 3 18 node0 node957

private def node959 : MidTree 4 := .endState node958

private def node960 : MidTree 4 := .ask 18 ![.empty, .empty, node959, node2]

private def node961 : MidTree 4 := .midState node960

private def node962 : MidTree 4 := .ask 12 ![.empty, node961, node3, node2]

private def node963 : MidTree 4 := .split 1 29 node142 node142

private def node964 : MidTree 4 := .split 0 31 node963 node963

private def node965 : MidTree 4 := .split 3 28 node964 node1

private def node966 : MidTree 4 := .split 0 31 node338 node338

private def node967 : MidTree 4 := .split 3 28 node966 node1

private def node968 : MidTree 4 := .split 1 34 node965 node967

private def node969 : MidTree 4 := .split 3 18 node0 node968

private def node970 : MidTree 4 := .endState node969

private def node971 : MidTree 4 := .ask 12 ![.empty, .empty, node970, node2]

private def node972 : MidTree 4 := .midState node971

private def node973 : MidTree 4 := .ask 18 ![.empty, node972, node3, .empty]

private def node974 : MidTree 4 := .split 0 30 node962 node973

private def node975 : MidTree 4 := .split 0 29 node375 node375

private def node976 : MidTree 4 := .split 0 29 node73 node73

private def node977 : MidTree 4 := .split 1 26 node975 node976

private def node978 : MidTree 4 := .split 3 29 node977 node1

private def node979 : MidTree 4 := .split 3 19 node0 node978

private def node980 : MidTree 4 := .endState node979

private def node981 : MidTree 4 := .ask 18 ![.empty, .empty, node980, node2]

private def node982 : MidTree 4 := .midState node981

private def node983 : MidTree 4 := .split 1 25 node36 node36

private def node984 : MidTree 4 := .split 3 20 node12 node983

private def node985 : MidTree 4 := .split 1 35 node16 node16

private def node986 : MidTree 4 := .split 0 29 node985 node985

private def node987 : MidTree 4 := .split 3 20 node15 node986

private def node988 : MidTree 4 := .split 1 30 node984 node987

private def node989 : MidTree 4 := .split 3 13 node15 node988

private def node990 : MidTree 4 := .endState node989

private def node991 : MidTree 4 := .ask 12 ![.empty, node982, node990, node2]

private def node992 : MidTree 4 := .split 1 29 node16 node16

private def node993 : MidTree 4 := .split 0 31 node992 node992

private def node994 : MidTree 4 := .split 1 34 node993 node74

private def node995 : MidTree 4 := .split 3 29 node994 node1

private def node996 : MidTree 4 := .split 3 19 node0 node995

private def node997 : MidTree 4 := .endState node996

private def node998 : MidTree 4 := .ask 12 ![.empty, .empty, node997, node2]

private def node999 : MidTree 4 := .midState node998

private def node1000 : MidTree 4 := .split 1 25 node74 node74

private def node1001 : MidTree 4 := .split 3 20 node0 node1000

private def node1002 : MidTree 4 := .split 1 35 node73 node73

private def node1003 : MidTree 4 := .split 0 31 node1002 node1002

private def node1004 : MidTree 4 := .split 3 20 node0 node1003

private def node1005 : MidTree 4 := .split 1 30 node1001 node1004

private def node1006 : MidTree 4 := .split 3 13 node0 node1005

private def node1007 : MidTree 4 := .endState node1006

private def node1008 : MidTree 4 := .ask 18 ![.empty, node999, node1007, .empty]

private def node1009 : MidTree 4 := .split 0 30 node991 node1008

private def node1010 : MidTree 4 := .split 3 1 node974 node1009

private def node1011 : MidTree 4 := .split 2 35 node0 node1010

private def node1012 : MidTree 4 := .split 1 28 node951 node1011

private def node1013 : MidTree 4 := .split 1 23 node132 node132

private def node1014 : MidTree 4 := .split 0 30 node1013 node1013

private def node1015 : MidTree 4 := .split 3 22 node0 node1014

private def node1016 : MidTree 4 := .split 1 31 node132 node132

private def node1017 : MidTree 4 := .split 0 30 node1016 node1016

private def node1018 : MidTree 4 := .split 3 22 node0 node1017

private def node1019 : MidTree 4 := .split 1 27 node1015 node1018

private def node1020 : MidTree 4 := .split 3 14 node0 node1019

private def node1021 : MidTree 4 := .endState node1020

private def node1022 : MidTree 4 := .ask 18 ![.empty, .empty, node1021, .empty]

private def node1023 : MidTree 4 := .split 0 29 node132 node132

private def node1024 : MidTree 4 := .split 1 26 node1023 node1023

private def node1025 : MidTree 4 := .split 3 31 node1024 node1

private def node1026 : MidTree 4 := .split 3 20 node0 node1025

private def node1027 : MidTree 4 := .endState node1026

private def node1028 : MidTree 4 := .ask 18 ![.empty, .empty, node1027, node2]

private def node1029 : MidTree 4 := .midState node1028

private def node1030 : MidTree 4 := .split 1 25 node1023 node1023

private def node1031 : MidTree 4 := .split 3 22 node61 node1030

private def node1032 : MidTree 4 := .split 1 35 node132 node132

private def node1033 : MidTree 4 := .split 0 29 node1032 node1032

private def node1034 : MidTree 4 := .split 3 22 node15 node1033

private def node1035 : MidTree 4 := .split 1 30 node1031 node1034

private def node1036 : MidTree 4 := .split 3 14 node15 node1035

private def node1037 : MidTree 4 := .endState node1036

private def node1038 : MidTree 4 := .ask 12 ![.empty, node1029, node1037, node2]

private def node1039 : MidTree 4 := .split 0 31 node132 node132

private def node1040 : MidTree 4 := .split 1 34 node1039 node1039

private def node1041 : MidTree 4 := .split 3 31 node1040 node1

private def node1042 : MidTree 4 := .split 3 20 node0 node1041

private def node1043 : MidTree 4 := .endState node1042

private def node1044 : MidTree 4 := .ask 12 ![.empty, .empty, node1043, node2]

private def node1045 : MidTree 4 := .midState node1044

private def node1046 : MidTree 4 := .split 1 25 node1039 node1039

private def node1047 : MidTree 4 := .split 3 22 node0 node1046

private def node1048 : MidTree 4 := .split 0 31 node1032 node1032

private def node1049 : MidTree 4 := .split 3 22 node0 node1048

private def node1050 : MidTree 4 := .split 1 30 node1047 node1049

private def node1051 : MidTree 4 := .split 3 14 node0 node1050

private def node1052 : MidTree 4 := .endState node1051

private def node1053 : MidTree 4 := .ask 18 ![.empty, node1045, node1052, .empty]

private def node1054 : MidTree 4 := .split 0 30 node1038 node1053

private def node1055 : MidTree 4 := .split 2 35 node0 node1054

private def node1056 : MidTree 4 := .split 1 28 node1022 node1055

private def node1057 : MidTree 4 := .split 3 3 node1012 node1056

private def node1058 : MidTree 4 := .split 0 28 node942 node1057

private def node1059 : MidTree 4 := .split 0 24 node132 node132

private def node1060 : MidTree 4 := .split 1 30 node1059 node1059

private def node1061 : MidTree 4 := .split 3 22 node61 node1060

private def node1062 : MidTree 4 := .split 0 32 node132 node132

private def node1063 : MidTree 4 := .split 1 30 node1062 node1062

private def node1064 : MidTree 4 := .split 3 22 node61 node1063

private def node1065 : MidTree 4 := .split 0 28 node1061 node1064

private def node1066 : MidTree 4 := .split 1 40 node1059 node1059

private def node1067 : MidTree 4 := .split 3 22 node0 node1066

private def node1068 : MidTree 4 := .split 1 40 node1062 node1062

private def node1069 : MidTree 4 := .split 3 22 node0 node1068

private def node1070 : MidTree 4 := .split 0 28 node1067 node1069

private def node1071 : MidTree 4 := .split 1 35 node1065 node1070

private def node1072 : MidTree 4 := .split 3 14 node0 node1071

private def node1073 : MidTree 4 := .endState node1072

private def node1074 : MidTree 4 := .ask 12 ![node932, .empty, node1073, node2]

private def node1075 : MidTree 4 := .split 1 31 node1058 node1074

private def node1076 : MidTree 4 := .split 1 29 node132 node132

private def node1077 : MidTree 4 := .split 3 17 node15 node1076

private def node1078 : MidTree 4 := .endState node1077

private def node1079 : MidTree 4 := .ask 12 ![node932, node808, node1078, node2]

private def node1080 : MidTree 4 := .split 3 17 node0 node132

private def node1081 : MidTree 4 := .endState node1080

private def node1082 : MidTree 4 := .ask 18 ![.empty, .empty, node1081, .empty]

private def node1083 : MidTree 4 := .split 0 26 node8 node8

private def node1084 : MidTree 4 := .split 1 21 node1083 node1083

private def node1085 : MidTree 4 := .split 3 28 node1084 node1

private def node1086 : MidTree 4 := .split 0 32 node8 node8

private def node1087 : MidTree 4 := .split 1 21 node1086 node1086

private def node1088 : MidTree 4 := .split 3 28 node1087 node1

private def node1089 : MidTree 4 := .split 0 29 node1085 node1088

private def node1090 : MidTree 4 := .split 1 31 node1083 node1083

private def node1091 : MidTree 4 := .split 3 28 node1090 node1

private def node1092 : MidTree 4 := .split 1 31 node1086 node1086

private def node1093 : MidTree 4 := .split 3 28 node1092 node1

private def node1094 : MidTree 4 := .split 0 29 node1091 node1093

private def node1095 : MidTree 4 := .split 1 26 node1089 node1094

private def node1096 : MidTree 4 := .split 3 34 node1095 node1

private def node1097 : MidTree 4 := .split 3 22 node0 node1096

private def node1098 : MidTree 4 := .endState node1097

private def node1099 : MidTree 4 := .ask 18 ![.empty, .empty, node1098, node2]

private def node1100 : MidTree 4 := .midState node1099

private def node1101 : MidTree 4 := .split 1 30 node8 node8

private def node1102 : MidTree 4 := .split 3 16 node15 node1101

private def node1103 : MidTree 4 := .endState node1102

private def node1104 : MidTree 4 := .ask 12 ![.empty, node1100, node1103, node2]

private def node1105 : MidTree 4 := .split 0 28 node8 node8

private def node1106 : MidTree 4 := .split 1 29 node1105 node1105

private def node1107 : MidTree 4 := .split 3 28 node1106 node1

private def node1108 : MidTree 4 := .split 0 34 node8 node8

private def node1109 : MidTree 4 := .split 1 29 node1108 node1108

private def node1110 : MidTree 4 := .split 3 28 node1109 node1

private def node1111 : MidTree 4 := .split 0 31 node1107 node1110

private def node1112 : MidTree 4 := .split 1 39 node1105 node1105

private def node1113 : MidTree 4 := .split 3 28 node1112 node1

private def node1114 : MidTree 4 := .split 1 39 node1108 node1108

private def node1115 : MidTree 4 := .split 3 28 node1114 node1

private def node1116 : MidTree 4 := .split 0 31 node1113 node1115

private def node1117 : MidTree 4 := .split 1 34 node1111 node1116

private def node1118 : MidTree 4 := .split 3 34 node1117 node1

private def node1119 : MidTree 4 := .split 3 22 node0 node1118

private def node1120 : MidTree 4 := .endState node1119

private def node1121 : MidTree 4 := .ask 12 ![.empty, .empty, node1120, node2]

private def node1122 : MidTree 4 := .midState node1121

private def node1123 : MidTree 4 := .split 3 16 node0 node1101

private def node1124 : MidTree 4 := .endState node1123

private def node1125 : MidTree 4 := .ask 18 ![.empty, node1122, node1124, .empty]

private def node1126 : MidTree 4 := .split 0 30 node1104 node1125

private def node1127 : MidTree 4 := .ask 18 ![.empty, .empty, node809, node2]

private def node1128 : MidTree 4 := .midState node1127

private def node1129 : MidTree 4 := .split 1 30 node132 node132

private def node1130 : MidTree 4 := .split 3 17 node15 node1129

private def node1131 : MidTree 4 := .endState node1130

private def node1132 : MidTree 4 := .ask 12 ![.empty, node1128, node1131, node2]

private def node1133 : MidTree 4 := .ask 12 ![.empty, .empty, node809, node2]

private def node1134 : MidTree 4 := .midState node1133

private def node1135 : MidTree 4 := .split 3 17 node0 node1129

private def node1136 : MidTree 4 := .endState node1135

private def node1137 : MidTree 4 := .ask 18 ![.empty, node1134, node1136, .empty]

private def node1138 : MidTree 4 := .split 0 30 node1132 node1137

private def node1139 : MidTree 4 := .split 3 9 node1126 node1138

private def node1140 : MidTree 4 := .split 2 35 node0 node1139

private def node1141 : MidTree 4 := .split 1 28 node1082 node1140

private def node1142 : MidTree 4 := .split 0 28 node1079 node1141

private def node1143 : MidTree 4 := .split 3 17 node0 node1032

private def node1144 : MidTree 4 := .endState node1143

private def node1145 : MidTree 4 := .ask 12 ![node932, .empty, node1144, node2]

private def node1146 : MidTree 4 := .split 1 31 node1142 node1145

private def node1147 : MidTree 4 := .split 3 6 node1075 node1146

private def node1148 : MidTree 4 := .split 2 32 node61 node1147

private def node1149 : MidTree 4 := .split 1 32 node132 node132

private def node1150 : MidTree 4 := .split 3 17 node0 node1149

private def node1151 : MidTree 4 := .endState node1150

private def node1152 : MidTree 4 := .ask 18 ![node928, node926, node1151, .empty]

private def node1153 : MidTree 4 := .split 0 31 node1148 node1152

private def node1154 : MidTree 4 := .split 1 40 node132 node132

private def node1155 : MidTree 4 := .split 0 31 node1154 node1154

private def node1156 : MidTree 4 := .split 3 17 node0 node1155

private def node1157 : MidTree 4 := .endState node1156

private def node1158 : MidTree 4 := .ask 15 ![node1134, .empty, node1157, node2]

private def node1159 : MidTree 4 := .split 1 37 node1153 node1158

private def node1160 : MidTree 4 := .ask 12 ![node932, node808, .empty, node2]

private def node1161 : MidTree 4 := .ask 12 ![.empty, node961, .empty, node2]

private def node1162 : MidTree 4 := .split 0 30 node1161 node973

private def node1163 : MidTree 4 := .ask 12 ![.empty, node982, .empty, node2]

private def node1164 : MidTree 4 := .split 0 30 node1163 node1008

private def node1165 : MidTree 4 := .split 3 1 node1162 node1164

private def node1166 : MidTree 4 := .split 2 41 node1165 node1165

private def node1167 : MidTree 4 := .split 1 28 node951 node1166

private def node1168 : MidTree 4 := .ask 12 ![.empty, node1029, .empty, node2]

private def node1169 : MidTree 4 := .split 0 30 node1168 node1053

private def node1170 : MidTree 4 := .split 2 41 node1169 node1169

private def node1171 : MidTree 4 := .split 1 28 node1022 node1170

private def node1172 : MidTree 4 := .split 3 3 node1167 node1171

private def node1173 : MidTree 4 := .split 0 28 node1160 node1172

private def node1174 : MidTree 4 := .midState node114

private def node1175 : MidTree 4 := .ask 18 ![.empty, node1174, node3, .empty]

private def node1176 : MidTree 4 := .split 0 30 node1161 node1175

private def node1177 : MidTree 4 := .ask 18 ![.empty, node1174, node1007, .empty]

private def node1178 : MidTree 4 := .split 0 30 node1163 node1177

private def node1179 : MidTree 4 := .split 3 1 node1176 node1178

private def node1180 : MidTree 4 := .split 2 47 node1165 node1179

private def node1181 : MidTree 4 := .split 1 28 node951 node1180

private def node1182 : MidTree 4 := .ask 18 ![.empty, node1174, node1052, .empty]

private def node1183 : MidTree 4 := .split 0 30 node1168 node1182

private def node1184 : MidTree 4 := .split 2 47 node1169 node1183

private def node1185 : MidTree 4 := .split 1 28 node1022 node1184

private def node1186 : MidTree 4 := .split 3 3 node1181 node1185

private def node1187 : MidTree 4 := .split 0 28 node1160 node1186

private def node1188 : MidTree 4 := .split 2 44 node1173 node1187

private def node1189 : MidTree 4 := .ask 12 ![node932, .empty, .empty, node2]

private def node1190 : MidTree 4 := .split 1 31 node1188 node1189

private def node1191 : MidTree 4 := .ask 12 ![.empty, node1100, .empty, node2]

private def node1192 : MidTree 4 := .split 0 30 node1191 node1125

private def node1193 : MidTree 4 := .ask 12 ![.empty, node1128, .empty, node2]

private def node1194 : MidTree 4 := .split 0 30 node1193 node1137

private def node1195 : MidTree 4 := .split 3 9 node1192 node1194

private def node1196 : MidTree 4 := .split 2 41 node1195 node1195

private def node1197 : MidTree 4 := .split 1 28 node1082 node1196

private def node1198 : MidTree 4 := .split 0 28 node1160 node1197

private def node1199 : MidTree 4 := .ask 18 ![.empty, node1174, node1124, .empty]

private def node1200 : MidTree 4 := .split 0 30 node1191 node1199

private def node1201 : MidTree 4 := .ask 18 ![.empty, node1174, node1136, .empty]

private def node1202 : MidTree 4 := .split 0 30 node1193 node1201

private def node1203 : MidTree 4 := .split 3 9 node1200 node1202

private def node1204 : MidTree 4 := .split 2 47 node1195 node1203

private def node1205 : MidTree 4 := .split 1 28 node1082 node1204

private def node1206 : MidTree 4 := .split 0 28 node1160 node1205

private def node1207 : MidTree 4 := .split 2 44 node1198 node1206

private def node1208 : MidTree 4 := .split 1 31 node1207 node1189

private def node1209 : MidTree 4 := .split 3 6 node1190 node1208

private def node1210 : MidTree 4 := .split 0 31 node1209 node1152

private def node1211 : MidTree 4 := .split 1 37 node1210 node1158

private def node1212 : MidTree 4 := .split 2 38 node1159 node1211

private def node1213 : MidTree 4 := .split 3 17 node0 node936

private def node1214 : MidTree 4 := .endState node1213

private def node1215 : MidTree 4 := .ask 16 ![.empty, node926, node1214, node2]

private def node1216 : MidTree 4 := .split 0 37 node1212 node1215

private def node1217 : MidTree 4 := .split 0 23 node668 node668

private def node1218 : MidTree 4 := .split 3 27 node1217 node1

private def node1219 : MidTree 4 := .split 0 23 node16 node16

private def node1220 : MidTree 4 := .split 3 27 node1219 node1

private def node1221 : MidTree 4 := .split 1 24 node1218 node1220

private def node1222 : MidTree 4 := .split 3 27 node668 node1

private def node1223 : MidTree 4 := .split 3 27 node16 node1

private def node1224 : MidTree 4 := .split 1 24 node1222 node1223

private def node1225 : MidTree 4 := .split 0 26 node1221 node1224

private def node1226 : MidTree 4 := .split 1 34 node1219 node1219

private def node1227 : MidTree 4 := .split 3 27 node1226 node1

private def node1228 : MidTree 4 := .split 1 34 node16 node16

private def node1229 : MidTree 4 := .split 3 27 node1228 node1

private def node1230 : MidTree 4 := .split 0 26 node1227 node1229

private def node1231 : MidTree 4 := .split 1 29 node1225 node1230

private def node1232 : MidTree 4 := .split 3 32 node1231 node1

private def node1233 : MidTree 4 := .split 3 21 node15 node1232

private def node1234 : MidTree 4 := .endState node1233

private def node1235 : MidTree 4 := .ask 12 ![node932, node808, node1234, node2]

private def node1236 : MidTree 4 := .split 0 30 node73 node73

private def node1237 : MidTree 4 := .split 1 27 node1236 node1236

private def node1238 : MidTree 4 := .split 3 29 node1237 node1

private def node1239 : MidTree 4 := .split 3 19 node0 node1238

private def node1240 : MidTree 4 := .endState node1239

private def node1241 : MidTree 4 := .ask 18 ![.empty, .empty, node1240, node2]

private def node1242 : MidTree 4 := .ask 18 ![.empty, .empty, node929, node2]

private def node1243 : MidTree 4 := .midState node1242

private def node1244 : MidTree 4 := .split 1 25 node142 node142

private def node1245 : MidTree 4 := .split 3 28 node1244 node1

private def node1246 : MidTree 4 := .split 3 28 node142 node1

private def node1247 : MidTree 4 := .split 1 30 node1245 node1246

private def node1248 : MidTree 4 := .split 3 18 node15 node1247

private def node1249 : MidTree 4 := .endState node1248

private def node1250 : MidTree 4 := .ask 12 ![.empty, node1243, node1249, node2]

private def node1251 : MidTree 4 := .ask 12 ![.empty, .empty, node929, node2]

private def node1252 : MidTree 4 := .midState node1251

private def node1253 : MidTree 4 := .split 1 25 node338 node338

private def node1254 : MidTree 4 := .split 3 28 node1253 node1

private def node1255 : MidTree 4 := .split 3 28 node338 node1

private def node1256 : MidTree 4 := .split 1 30 node1254 node1255

private def node1257 : MidTree 4 := .split 3 18 node0 node1256

private def node1258 : MidTree 4 := .endState node1257

private def node1259 : MidTree 4 := .ask 18 ![.empty, node1252, node1258, node2]

private def node1260 : MidTree 4 := .split 0 30 node1250 node1259

private def node1261 : MidTree 4 := .midState node807

private def node1262 : MidTree 4 := .split 1 30 node720 node16

private def node1263 : MidTree 4 := .split 3 29 node1262 node1

private def node1264 : MidTree 4 := .split 3 19 node15 node1263

private def node1265 : MidTree 4 := .endState node1264

private def node1266 : MidTree 4 := .ask 12 ![.empty, node1261, node1265, node2]

private def node1267 : MidTree 4 := .midState node925

private def node1268 : MidTree 4 := .split 1 30 node402 node73

private def node1269 : MidTree 4 := .split 3 29 node1268 node1

private def node1270 : MidTree 4 := .split 3 19 node0 node1269

private def node1271 : MidTree 4 := .endState node1270

private def node1272 : MidTree 4 := .ask 18 ![.empty, node1267, node1271, node2]

private def node1273 : MidTree 4 := .split 0 30 node1266 node1272

private def node1274 : MidTree 4 := .split 3 14 node1260 node1273

private def node1275 : MidTree 4 := .split 2 35 node0 node1274

private def node1276 : MidTree 4 := .split 1 28 node1241 node1275

private def node1277 : MidTree 4 := .split 0 27 node73 node73

private def node1278 : MidTree 4 := .split 1 23 node1277 node1277

private def node1279 : MidTree 4 := .split 3 27 node1278 node1

private def node1280 : MidTree 4 := .split 3 27 node77 node1

private def node1281 : MidTree 4 := .split 0 30 node1279 node1280

private def node1282 : MidTree 4 := .split 1 31 node1277 node1277

private def node1283 : MidTree 4 := .split 3 27 node1282 node1

private def node1284 : MidTree 4 := .split 3 27 node945 node1

private def node1285 : MidTree 4 := .split 0 30 node1283 node1284

private def node1286 : MidTree 4 := .split 1 27 node1281 node1285

private def node1287 : MidTree 4 := .split 3 32 node1286 node1

private def node1288 : MidTree 4 := .split 3 21 node0 node1287

private def node1289 : MidTree 4 := .endState node1288

private def node1290 : MidTree 4 := .ask 18 ![.empty, .empty, node1289, node2]

private def node1291 : MidTree 4 := .split 3 27 node983 node1

private def node1292 : MidTree 4 := .split 3 27 node986 node1

private def node1293 : MidTree 4 := .split 1 30 node1291 node1292

private def node1294 : MidTree 4 := .split 3 32 node1293 node1

private def node1295 : MidTree 4 := .split 3 21 node15 node1294

private def node1296 : MidTree 4 := .endState node1295

private def node1297 : MidTree 4 := .ask 12 ![.empty, node1261, node1296, node2]

private def node1298 : MidTree 4 := .split 3 27 node1000 node1

private def node1299 : MidTree 4 := .split 3 27 node1003 node1

private def node1300 : MidTree 4 := .split 1 30 node1298 node1299

private def node1301 : MidTree 4 := .split 3 32 node1300 node1

private def node1302 : MidTree 4 := .split 3 21 node0 node1301

private def node1303 : MidTree 4 := .endState node1302

private def node1304 : MidTree 4 := .ask 18 ![.empty, node1267, node1303, node2]

private def node1305 : MidTree 4 := .split 0 30 node1297 node1304

private def node1306 : MidTree 4 := .split 2 35 node0 node1305

private def node1307 : MidTree 4 := .split 1 28 node1290 node1306

private def node1308 : MidTree 4 := .split 3 16 node1276 node1307

private def node1309 : MidTree 4 := .split 0 28 node1235 node1308

private def node1310 : MidTree 4 := .split 1 27 node16 node16

private def node1311 : MidTree 4 := .split 0 24 node1310 node1310

private def node1312 : MidTree 4 := .split 3 27 node1311 node1

private def node1313 : MidTree 4 := .split 0 24 node16 node16

private def node1314 : MidTree 4 := .split 3 27 node1313 node1

private def node1315 : MidTree 4 := .split 1 30 node1312 node1314

private def node1316 : MidTree 4 := .split 0 32 node1310 node1310

private def node1317 : MidTree 4 := .split 3 27 node1316 node1

private def node1318 : MidTree 4 := .split 0 32 node16 node16

private def node1319 : MidTree 4 := .split 3 27 node1318 node1

private def node1320 : MidTree 4 := .split 1 30 node1317 node1319

private def node1321 : MidTree 4 := .split 0 28 node1315 node1320

private def node1322 : MidTree 4 := .split 0 24 node73 node73

private def node1323 : MidTree 4 := .split 1 40 node1313 node1322

private def node1324 : MidTree 4 := .split 3 27 node1323 node1

private def node1325 : MidTree 4 := .split 0 32 node73 node73

private def node1326 : MidTree 4 := .split 1 40 node1318 node1325

private def node1327 : MidTree 4 := .split 3 27 node1326 node1

private def node1328 : MidTree 4 := .split 0 28 node1324 node1327

private def node1329 : MidTree 4 := .split 1 35 node1321 node1328

private def node1330 : MidTree 4 := .split 3 32 node1329 node1

private def node1331 : MidTree 4 := .split 3 21 node0 node1330

private def node1332 : MidTree 4 := .endState node1331

private def node1333 : MidTree 4 := .ask 12 ![node932, .empty, node1332, node2]

private def node1334 : MidTree 4 := .split 1 31 node1309 node1333

private def node1335 : MidTree 4 := .endState node16

private def node1336 : MidTree 4 := .ask 12 ![node932, node808, node1335, node2]

private def node1337 : MidTree 4 := .split 0 29 node8 node8

private def node1338 : MidTree 4 := .split 1 25 node1337 node1337

private def node1339 : MidTree 4 := .split 3 28 node1338 node1

private def node1340 : MidTree 4 := .split 1 35 node8 node8

private def node1341 : MidTree 4 := .split 0 29 node1340 node1340

private def node1342 : MidTree 4 := .split 3 28 node1341 node1

private def node1343 : MidTree 4 := .split 1 30 node1339 node1342

private def node1344 : MidTree 4 := .split 3 34 node1343 node1

private def node1345 : MidTree 4 := .split 3 22 node15 node1344

private def node1346 : MidTree 4 := .endState node1345

private def node1347 : MidTree 4 := .ask 12 ![.empty, node1261, node1346, node2]

private def node1348 : MidTree 4 := .split 0 31 node8 node8

private def node1349 : MidTree 4 := .split 1 25 node1348 node1348

private def node1350 : MidTree 4 := .split 3 28 node1349 node1

private def node1351 : MidTree 4 := .split 0 31 node1340 node1340

private def node1352 : MidTree 4 := .split 3 28 node1351 node1

private def node1353 : MidTree 4 := .split 1 30 node1350 node1352

private def node1354 : MidTree 4 := .split 3 34 node1353 node1

private def node1355 : MidTree 4 := .split 3 22 node0 node1354

private def node1356 : MidTree 4 := .endState node1355

private def node1357 : MidTree 4 := .ask 18 ![.empty, node1267, node1356, node2]

private def node1358 : MidTree 4 := .split 0 30 node1347 node1357

private def node1359 : MidTree 4 := .ask 12 ![.empty, node1261, node1335, node2]

private def node1360 : MidTree 4 := .ask 18 ![.empty, node1267, node929, node2]

private def node1361 : MidTree 4 := .split 0 30 node1359 node1360

private def node1362 : MidTree 4 := .split 3 22 node1358 node1361

private def node1363 : MidTree 4 := .split 2 35 node0 node1362

private def node1364 : MidTree 4 := .split 1 28 node1242 node1363

private def node1365 : MidTree 4 := .split 0 28 node1336 node1364

private def node1366 : MidTree 4 := .ask 12 ![node932, .empty, node929, node2]

private def node1367 : MidTree 4 := .split 1 31 node1365 node1366

private def node1368 : MidTree 4 := .split 3 19 node1334 node1367

private def node1369 : MidTree 4 := .split 2 32 node0 node1368

private def node1370 : MidTree 4 := .ask 18 ![.empty, node926, node9, node2]

private def node1371 : MidTree 4 := .endState node1370

private def node1372 : MidTree 4 := .ask 16 ![node1371, node926, node929, node2]

private def node1373 : MidTree 4 := .split 0 31 node1369 node1372

private def node1374 : MidTree 4 := .ask 15 ![node1267, .empty, node929, node2]

private def node1375 : MidTree 4 := .split 1 37 node1373 node1374

private def node1376 : MidTree 4 := .ask 12 ![.empty, node1243, .empty, node2]

private def node1377 : MidTree 4 := .split 0 30 node1376 node1259

private def node1378 : MidTree 4 := .ask 12 ![.empty, node1261, .empty, node2]

private def node1379 : MidTree 4 := .split 0 30 node1378 node1272

private def node1380 : MidTree 4 := .split 3 14 node1377 node1379

private def node1381 : MidTree 4 := .split 2 41 node1380 node1380

private def node1382 : MidTree 4 := .split 1 28 node1241 node1381

private def node1383 : MidTree 4 := .split 0 30 node1378 node1304

private def node1384 : MidTree 4 := .split 2 41 node1383 node1383

private def node1385 : MidTree 4 := .split 1 28 node1290 node1384

private def node1386 : MidTree 4 := .split 3 16 node1382 node1385

private def node1387 : MidTree 4 := .split 0 28 node1160 node1386

private def node1388 : MidTree 4 := .ask 18 ![.empty, node1174, node1258, node2]

private def node1389 : MidTree 4 := .split 0 30 node1376 node1388

private def node1390 : MidTree 4 := .ask 18 ![.empty, node1174, node1271, node2]

private def node1391 : MidTree 4 := .split 0 30 node1378 node1390

private def node1392 : MidTree 4 := .split 3 14 node1389 node1391

private def node1393 : MidTree 4 := .split 2 47 node1380 node1392

private def node1394 : MidTree 4 := .split 1 28 node1241 node1393

private def node1395 : MidTree 4 := .ask 18 ![.empty, node1174, node1303, node2]

private def node1396 : MidTree 4 := .split 0 30 node1378 node1395

private def node1397 : MidTree 4 := .split 2 47 node1383 node1396

private def node1398 : MidTree 4 := .split 1 28 node1290 node1397

private def node1399 : MidTree 4 := .split 3 16 node1394 node1398

private def node1400 : MidTree 4 := .split 0 28 node1160 node1399

private def node1401 : MidTree 4 := .split 2 44 node1387 node1400

private def node1402 : MidTree 4 := .split 1 31 node1401 node1189

private def node1403 : MidTree 4 := .split 0 30 node1378 node1357

private def node1404 : MidTree 4 := .split 0 30 node1378 node1360

private def node1405 : MidTree 4 := .split 3 22 node1403 node1404

private def node1406 : MidTree 4 := .split 2 41 node1405 node1405

private def node1407 : MidTree 4 := .split 1 28 node1242 node1406

private def node1408 : MidTree 4 := .split 0 28 node1160 node1407

private def node1409 : MidTree 4 := .ask 18 ![.empty, node1174, node1356, node2]

private def node1410 : MidTree 4 := .split 0 30 node1378 node1409

private def node1411 : MidTree 4 := .ask 18 ![.empty, node1174, node929, node2]

private def node1412 : MidTree 4 := .split 0 30 node1378 node1411

private def node1413 : MidTree 4 := .split 3 22 node1410 node1412

private def node1414 : MidTree 4 := .split 2 47 node1405 node1413

private def node1415 : MidTree 4 := .split 1 28 node1242 node1414

private def node1416 : MidTree 4 := .split 0 28 node1160 node1415

private def node1417 : MidTree 4 := .split 2 44 node1408 node1416

private def node1418 : MidTree 4 := .split 1 31 node1417 node1189

private def node1419 : MidTree 4 := .split 3 19 node1402 node1418

private def node1420 : MidTree 4 := .split 0 31 node1419 node1372

private def node1421 : MidTree 4 := .split 1 37 node1420 node1374

private def node1422 : MidTree 4 := .split 2 38 node1375 node1421

private def node1423 : MidTree 4 := .ask 16 ![.empty, node926, node929, node2]

private def node1424 : MidTree 4 := .split 0 37 node1422 node1423

private def node1425 : MidTree 4 := .split 3 12 node1216 node1424

private def node1426 : MidTree 4 := .split 1 25 node930 node1425

private def node1427 : MidTree 4 := .split 2 25 node0 node1426

private def node1428 : MidTree 4 := .split 0 24 node924 node1427

private def node1429 : MidTree 4 := .split 1 13 node142 node142

private def node1430 : MidTree 4 := .split 2 17 node1429 node1429

private def node1431 : MidTree 4 := .split 3 32 node1430 node1

private def node1432 : MidTree 4 := .split 1 37 node142 node338

private def node1433 : MidTree 4 := .split 2 17 node1432 node1432

private def node1434 : MidTree 4 := .split 3 32 node1433 node1

private def node1435 : MidTree 4 := .split 1 25 node1431 node1434

private def node1436 : MidTree 4 := .midState node1435

private def node1437 : MidTree 4 := .split 1 4 node73 node73

private def node1438 : MidTree 4 := .split 0 18 node1437 node1437

private def node1439 : MidTree 4 := .split 3 20 node0 node1438

private def node1440 : MidTree 4 := .split 0 18 node302 node302

private def node1441 : MidTree 4 := .split 3 20 node0 node1440

private def node1442 : MidTree 4 := .split 1 7 node1439 node1441

private def node1443 : MidTree 4 := .split 0 30 node1437 node1437

private def node1444 : MidTree 4 := .split 3 20 node0 node1443

private def node1445 : MidTree 4 := .split 0 30 node302 node302

private def node1446 : MidTree 4 := .split 3 20 node0 node1445

private def node1447 : MidTree 4 := .split 1 7 node1444 node1446

private def node1448 : MidTree 4 := .split 0 24 node1442 node1447

private def node1449 : MidTree 4 := .split 1 18 node73 node73

private def node1450 : MidTree 4 := .split 0 18 node1449 node1449

private def node1451 : MidTree 4 := .split 0 18 node73 node73

private def node1452 : MidTree 4 := .split 1 21 node1450 node1451

private def node1453 : MidTree 4 := .split 3 20 node0 node1452

private def node1454 : MidTree 4 := .split 0 30 node1449 node1449

private def node1455 : MidTree 4 := .split 1 21 node1454 node1236

private def node1456 : MidTree 4 := .split 3 20 node0 node1455

private def node1457 : MidTree 4 := .split 0 24 node1453 node1456

private def node1458 : MidTree 4 := .split 1 14 node1448 node1457

private def node1459 : MidTree 4 := .split 3 13 node0 node1458

private def node1460 : MidTree 4 := .endState node1459

private def node1461 : MidTree 4 := .ask 18 ![.empty, .empty, node1460, .empty]

private def node1462 : MidTree 4 := .split 0 15 node14 node1461

private def node1463 : MidTree 4 := .split 2 25 node165 node1462

private def node1464 : MidTree 4 := .endState node1463

private def node1465 : MidTree 4 := .ask 2 ![node7, .empty, node11, node1464]

private def node1466 : MidTree 4 := .endState node1465

private def node1467 : MidTree 4 := .split 0 7 node269 node1

private def node1468 : MidTree 4 := .split 0 7 node152 node1

private def node1469 : MidTree 4 := .split 3 38 node1467 node1468

private def node1470 : MidTree 4 := .split 2 13 node139 node1469

private def node1471 : MidTree 4 := .split 0 15 node1470 node1

private def node1472 : MidTree 4 := .split 3 25 node0 node1471

private def node1473 : MidTree 4 := .endState node1472

private def node1474 : MidTree 4 := .ask 13 ![node9, node1473, .empty, node3]

private def node1475 : MidTree 4 := .endState node1474

private def node1476 : MidTree 4 := .ask 6 ![node1436, node1466, node1475, node13]

private def node1477 : MidTree 4 := .ask 0 ![node806, .empty, .empty, .empty]

private def node1478 : MidTree 4 := .split 1 25 node281 node1477

private def node1479 : MidTree 4 := .split 2 25 node1476 node1478

private def node1480 : MidTree 4 := .split 0 24 node1479 node1

private def node1481 : MidTree 4 := .split 3 25 node1428 node1480

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 25 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 25)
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
private theorem piece0 : checked node0 7 none ![(0,24),(1,49),(1,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node2 4 (some (0,![(0,33),(1,45),(15,50),(39,50)])) ![(12,12),(1,49),(9,50),(27,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node7 3 (some (0,![(0,37),(9,15),(1,50),(15,50)])) ![(4,4),(5,19),(1,50),(3,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node11 3 (some (0,![(0,37),(9,15),(1,50),(15,50)])) ![(0,39),(5,19),(4,4),(3,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node12 3 none ![(0,39),(5,19),(1,25),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node14 3 none ![(0,19),(5,19),(26,50),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node15 2 none ![(17,33),(1,27),(34,34),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node29 2 none ![(17,33),(1,14),(34,34),(14,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node39 2 none ![(17,33),(15,27),(34,34),(14,27)] := by decide

private theorem piece9 : checked node40 2 none ![(17,33),(1,27),(34,34),(14,27)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

private theorem piece10 : checked node41 2 none ![(17,33),(1,27),(34,34),(0,27)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

private theorem piece11 : checked node42 2 (some (0,![(19,31),(1,23),(19,45),(0,15)])) ![(17,33),(1,27),(34,34),(0,27)] := endPiece (transfer piece10 (by decide) (by decide))

private theorem piece12 : checked node43 3 none ![(20,29),(5,19),(26,38),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece11 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece13 : checked node60 3 none ![(30,39),(5,12),(26,38),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node61 3 none ![(30,39),(13,19),(26,32),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node72 3 none ![(30,34),(13,16),(33,38),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece16 : checked node95 3 none ![(30,34),(17,19),(33,38),(4,4)] := by decide

private theorem piece17 : checked node96 3 none ![(30,34),(13,19),(33,38),(4,4)] := splitPiece (transfer piece15 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece18 : checked node109 3 none ![(35,39),(13,19),(33,38),(4,4)] := by decide

private theorem piece19 : checked node110 3 none ![(30,39),(13,19),(33,38),(4,4)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node111 3 none ![(30,39),(13,19),(26,38),(4,4)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node112 3 none ![(30,39),(5,19),(26,38),(4,4)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece20 (by decide) (by decide))

private theorem piece22 : checked node113 3 none ![(20,39),(5,19),(26,38),(4,4)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

private theorem piece23 : checked node42 2 (some (0,![(19,31),(1,23),(31,50),(0,15)])) ![(17,33),(1,27),(34,34),(0,27)] := endPiece (transfer piece10 (by decide) (by decide))

private theorem piece24 : checked node43 3 none ![(20,29),(5,19),(39,50),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece23 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece25 : checked node114 3 none ![(30,39),(5,12),(39,50),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece26 : checked node114 3 none ![(30,34),(13,16),(39,44),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece27 : checked node94 3 none ![(30,34),(17,19),(39,41),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece28 : checked node116 3 none ![(30,34),(17,19),(42,44),(4,4)] := by decide

private theorem piece29 : checked node117 3 none ![(30,34),(17,19),(39,44),(4,4)] := splitPiece (transfer piece27 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

private theorem piece30 : checked node118 3 none ![(30,34),(13,19),(39,44),(4,4)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node109 3 none ![(35,39),(13,19),(39,44),(4,4)] := by decide

private theorem piece32 : checked node119 3 none ![(30,39),(13,19),(39,44),(4,4)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node122 3 none ![(30,39),(13,19),(45,50),(4,4)] := by decide

private theorem piece34 : checked node123 3 none ![(30,39),(13,19),(39,50),(4,4)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node124 3 none ![(30,39),(5,19),(39,50),(4,4)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

private theorem piece36 : checked node125 3 none ![(20,39),(5,19),(39,50),(4,4)] := splitPiece (transfer piece24 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

private theorem piece37 : checked node126 3 none ![(20,39),(5,19),(26,50),(4,4)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece36 (by decide) (by decide))

private theorem piece38 : checked node127 3 none ![(0,39),(5,19),(26,50),(4,4)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

private theorem piece39 : checked node128 3 none ![(0,39),(5,19),(1,50),(4,4)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece38 (by decide) (by decide))

private theorem piece40 : checked node129 3 (some (0,![(0,37),(9,15),(1,50),(15,50)])) ![(0,39),(5,19),(1,50),(4,4)] := endPiece (transfer piece39 (by decide) (by decide))

private theorem piece41 : checked node130 4 none ![(0,35),(12,12),(9,50),(27,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece2 (by decide) (by decide)
  · trivial
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece40 (by decide) (by decide)

private theorem piece42 : checked node131 4 (some (0,![(0,33),(1,45),(15,50),(39,50)])) ![(0,35),(12,12),(9,50),(27,50)] := endPiece (transfer piece41 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece43 : checked node160 4 (some (0,![(0,33),(1,45),(15,50),(39,50)])) ![(0,35),(1,49),(12,12),(27,50)] := by decide

private theorem piece44 : checked node161 5 none ![(0,31),(1,41),(23,49),(50,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece42 (by decide) (by decide)
  · exact transfer piece43 (by decide) (by decide)
  · trivial

private theorem piece45 : checked node162 5 (some (0,![(0,29),(1,37),(29,43),(0,50)])) ![(0,31),(1,41),(23,49),(50,50)] := endPiece (transfer piece44 (by decide) (by decide))

private theorem piece46 : checked node163 6 none ![(0,27),(1,33),(36,36),(0,49)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece45 (by decide) (by decide)

private theorem piece47 : checked node164 6 (some (0,![(0,25),(1,29),(19,50),(0,37)])) ![(0,27),(1,33),(36,36),(0,49)] := endPiece (transfer piece46 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece48 : checked node150 5 (some (0,![(0,29),(1,37),(5,50),(25,47)])) ![(12,12),(1,41),(1,50),(13,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece49 : checked node7 4 (some (0,![(0,33),(9,15),(1,50),(1,50)])) ![(4,4),(5,19),(1,50),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece50 : checked node11 4 (some (0,![(0,33),(9,15),(1,50),(1,50)])) ![(0,35),(5,19),(4,4),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece51 : checked node165 4 none ![(0,35),(5,19),(1,25),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece52 : checked node14 4 none ![(0,17),(5,19),(26,50),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece53 : checked node12 3 none ![(15,29),(1,27),(30,30),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece54 : checked node176 3 none ![(15,29),(1,14),(30,30),(14,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node185 3 none ![(15,29),(15,27),(30,30),(14,27)] := by decide

private theorem piece56 : checked node186 3 none ![(15,29),(1,27),(30,30),(14,27)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

private theorem piece57 : checked node187 3 none ![(15,29),(1,27),(30,30),(0,27)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

private theorem piece58 : checked node188 3 (some (0,![(17,27),(1,23),(19,45),(0,15)])) ![(15,29),(1,27),(30,30),(0,27)] := endPiece (transfer piece57 (by decide) (by decide))

private theorem piece59 : checked node189 4 none ![(18,26),(5,19),(26,38),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece58 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece60 : checked node213 4 none ![(27,35),(5,12),(26,38),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece61 : checked node234 4 none ![(27,35),(13,19),(26,38),(4,4)] := by decide

private theorem piece62 : checked node235 4 none ![(27,35),(5,19),(26,38),(4,4)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece61 (by decide) (by decide))

private theorem piece63 : checked node236 4 none ![(18,35),(5,19),(26,38),(4,4)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece62 (by decide) (by decide))

private theorem piece64 : checked node188 3 (some (0,![(17,27),(1,23),(31,50),(0,15)])) ![(15,29),(1,27),(30,30),(0,27)] := endPiece (transfer piece57 (by decide) (by decide))

private theorem piece65 : checked node189 4 none ![(18,26),(5,19),(39,50),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece64 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece66 : checked node237 4 none ![(27,35),(5,12),(39,44),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece67 : checked node238 4 none ![(27,35),(5,12),(45,50),(4,4)] := by decide

private theorem piece68 : checked node239 4 none ![(27,35),(5,12),(39,50),(4,4)] := splitPiece (transfer piece66 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece69 : checked node233 4 none ![(27,35),(13,19),(39,44),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece70 : checked node240 4 none ![(27,35),(13,19),(45,50),(4,4)] := by decide

private theorem piece71 : checked node241 4 none ![(27,35),(13,19),(39,50),(4,4)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece70 (by decide) (by decide))

private theorem piece72 : checked node242 4 none ![(27,35),(5,19),(39,50),(4,4)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node243 4 none ![(18,35),(5,19),(39,50),(4,4)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

private theorem piece74 : checked node244 4 none ![(18,35),(5,19),(26,50),(4,4)] := splitPiece (transfer piece63 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

private theorem piece75 : checked node245 4 none ![(0,35),(5,19),(26,50),(4,4)] := splitPiece (transfer piece52 (by decide) (by decide)) (transfer piece74 (by decide) (by decide))

private theorem piece76 : checked node246 4 none ![(0,35),(5,19),(1,50),(4,4)] := splitPiece (transfer piece51 (by decide) (by decide)) (transfer piece75 (by decide) (by decide))

private theorem piece77 : checked node247 4 (some (0,![(0,33),(9,15),(1,50),(1,50)])) ![(0,35),(5,19),(1,50),(4,4)] := endPiece (transfer piece76 (by decide) (by decide))

private theorem piece78 : checked node248 5 none ![(0,31),(12,12),(1,50),(13,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece49 (by decide) (by decide)
  · trivial
  · exact transfer piece50 (by decide) (by decide)
  · exact transfer piece77 (by decide) (by decide)

private theorem piece79 : checked node249 5 (some (0,![(0,29),(1,37),(5,50),(25,47)])) ![(0,31),(12,12),(1,50),(13,50)] := endPiece (transfer piece78 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece80 : checked node9 4 (some (0,![(0,33),(1,45),(5,19),(1,50)])) ![(26,26),(1,49),(1,25),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece81 : checked node0 4 none ![(0,35),(26,26),(1,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece82 : checked node139 4 none ![(0,17),(26,26),(1,13),(26,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece83 : checked node270 4 none ![(0,17),(26,26),(14,25),(26,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece84 : checked node271 4 none ![(0,17),(26,26),(14,25),(39,50)] := by decide

private theorem piece85 : checked node272 4 none ![(0,17),(26,26),(14,25),(26,50)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node273 4 none ![(0,17),(26,26),(1,25),(26,50)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece87 : checked node1 4 none ![(18,35),(26,26),(1,25),(26,50)] := by decide

private theorem piece88 : checked node274 4 none ![(0,35),(26,26),(1,25),(26,50)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

private theorem piece89 : checked node275 4 none ![(0,35),(26,26),(1,25),(0,50)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

private theorem piece90 : checked node276 4 (some (0,![(0,33),(1,45),(5,19),(1,50)])) ![(0,35),(26,26),(1,25),(0,50)] := endPiece (transfer piece89 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece91 : checked node3 4 (some (0,![(0,33),(1,45),(5,19),(1,50)])) ![(0,35),(1,49),(1,25),(26,26)] := by decide

private theorem piece92 : checked node277 5 none ![(0,31),(1,41),(12,12),(13,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece80 (by decide) (by decide)
  · exact transfer piece90 (by decide) (by decide)
  · trivial
  · exact transfer piece91 (by decide) (by decide)

private theorem piece93 : checked node278 5 (some (0,![(0,29),(1,37),(5,50),(25,47)])) ![(0,31),(1,41),(12,12),(13,50)] := endPiece (transfer piece92 (by decide) (by decide))

private theorem piece94 : checked node279 6 none ![(0,27),(1,33),(13,50),(36,36)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece48 (by decide) (by decide)
  · exact transfer piece79 (by decide) (by decide)
  · exact transfer piece93 (by decide) (by decide)
  · trivial

private theorem piece95 : checked node280 6 (some (0,![(0,25),(1,29),(19,50),(0,37)])) ![(0,27),(1,33),(13,50),(36,36)] := endPiece (transfer piece94 (by decide) (by decide))

private theorem piece96 : checked node281 7 none ![(0,24),(1,25),(26,50),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece47 (by decide) (by decide)
  · exact transfer piece95 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece97 : checked node0 3 none ![(0,9),(15,21),(19,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece98 : checked node297 3 none ![(0,9),(15,21),(19,25),(26,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece99 : checked node321 3 none ![(0,4),(15,18),(19,25),(33,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece100 : checked node333 3 none ![(0,4),(19,21),(19,25),(33,38)] := by decide

private theorem piece101 : checked node334 3 none ![(0,4),(15,21),(19,25),(33,38)] := splitPiece (transfer piece99 (by decide) (by decide)) (transfer piece100 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece102 : checked node1 3 none ![(5,9),(15,21),(19,25),(33,38)] := by decide

private theorem piece103 : checked node335 3 none ![(0,9),(15,21),(19,25),(33,38)] := splitPiece (transfer piece101 (by decide) (by decide)) (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node336 3 none ![(0,9),(15,21),(19,25),(26,38)] := splitPiece (transfer piece98 (by decide) (by decide)) (transfer piece103 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece105 : checked node353 3 none ![(0,9),(15,21),(19,25),(39,44)] := by decide

set_option maxHeartbeats 0 in
private theorem piece106 : checked node367 2 none ![(4,4),(7,25),(5,20),(21,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece107 : checked node379 2 none ![(4,4),(7,25),(21,35),(21,50)] := by decide

private theorem piece108 : checked node380 2 none ![(4,4),(7,25),(5,35),(21,50)] := splitPiece (transfer piece106 (by decide) (by decide)) (transfer piece107 (by decide) (by decide))

private theorem piece109 : checked node381 2 (some (0,![(0,5),(11,21),(11,29),(33,50)])) ![(4,4),(7,25),(5,35),(21,50)] := endPiece (transfer piece108 (by decide) (by decide))

private theorem piece110 : checked node382 3 none ![(0,4),(15,18),(19,22),(45,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece109 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece111 : checked node151 3 none ![(0,4),(15,18),(23,25),(45,50)] := by decide

private theorem piece112 : checked node383 3 none ![(0,4),(15,18),(19,25),(45,50)] := splitPiece (transfer piece110 (by decide) (by decide)) (transfer piece111 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece113 : checked node395 2 none ![(4,4),(11,29),(5,20),(21,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece114 : checked node406 2 none ![(4,4),(11,29),(21,35),(21,50)] := by decide

private theorem piece115 : checked node407 2 none ![(4,4),(11,29),(5,35),(21,50)] := splitPiece (transfer piece113 (by decide) (by decide)) (transfer piece114 (by decide) (by decide))

private theorem piece116 : checked node408 2 (some (0,![(0,5),(15,25),(11,29),(33,50)])) ![(4,4),(11,29),(5,35),(21,50)] := endPiece (transfer piece115 (by decide) (by decide))

private theorem piece117 : checked node409 3 none ![(0,4),(19,21),(19,22),(45,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece116 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece118 : checked node332 3 none ![(0,4),(19,21),(23,25),(45,50)] := by decide

private theorem piece119 : checked node410 3 none ![(0,4),(19,21),(19,25),(45,50)] := splitPiece (transfer piece117 (by decide) (by decide)) (transfer piece118 (by decide) (by decide))

private theorem piece120 : checked node411 3 none ![(0,4),(15,21),(19,25),(45,50)] := splitPiece (transfer piece112 (by decide) (by decide)) (transfer piece119 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece121 : checked node1 3 none ![(5,9),(15,21),(19,25),(45,50)] := by decide

private theorem piece122 : checked node412 3 none ![(0,9),(15,21),(19,25),(45,50)] := splitPiece (transfer piece120 (by decide) (by decide)) (transfer piece121 (by decide) (by decide))

private theorem piece123 : checked node413 3 none ![(0,9),(15,21),(19,25),(39,50)] := splitPiece (transfer piece105 (by decide) (by decide)) (transfer piece122 (by decide) (by decide))

private theorem piece124 : checked node414 3 none ![(0,9),(15,21),(19,25),(26,50)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece123 (by decide) (by decide))

private theorem piece125 : checked node415 3 none ![(0,9),(15,21),(19,25),(0,50)] := splitPiece (transfer piece97 (by decide) (by decide)) (transfer piece124 (by decide) (by decide))

private theorem piece126 : checked node416 3 (some (0,![(0,9),(15,21),(1,25),(0,50)])) ![(0,11),(11,25),(26,26),(0,50)] := midPiece (transfer piece125 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece127 : checked node3 3 (some (0,![(0,9),(15,21),(1,25),(0,50)])) ![(0,11),(11,25),(1,31),(26,26)] := by decide

private theorem piece128 : checked node417 4 none ![(0,7),(18,18),(1,17),(0,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece126 (by decide) (by decide)
  · exact transfer piece127 (by decide) (by decide)

private theorem piece129 : checked node418 4 (some (0,![(0,5),(7,49),(1,11),(0,50)])) ![(0,7),(18,18),(1,17),(0,50)] := endPiece (transfer piece128 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece130 : checked node3 4 (some (0,![(0,5),(7,49),(1,11),(0,50)])) ![(0,7),(3,49),(1,17),(18,18)] := by decide

private theorem piece131 : checked node419 5 none ![(0,3),(11,49),(4,4),(0,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece129 (by decide) (by decide)
  · trivial
  · exact transfer piece130 (by decide) (by decide)

private theorem piece132 : checked node420 5 (some (0,![(0,1),(15,49),(5,50),(0,50)])) ![(0,3),(11,49),(4,4),(0,50)] := endPiece (transfer piece131 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece133 : checked node428 4 none ![(0,7),(28,28),(1,25),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece134 : checked node444 3 (some (0,![(0,9),(25,31),(19,50),(0,39)])) ![(0,11),(21,35),(36,36),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece135 : checked node448 3 none ![(0,4),(25,31),(19,24),(25,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece136 : checked node12 2 none ![(4,4),(17,35),(5,20),(5,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece137 : checked node459 2 none ![(4,4),(17,26),(5,20),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece138 : checked node469 2 none ![(4,4),(27,35),(5,20),(17,27)] := by decide

private theorem piece139 : checked node470 2 none ![(4,4),(17,35),(5,20),(17,27)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece138 (by decide) (by decide))

private theorem piece140 : checked node471 2 none ![(4,4),(17,35),(5,20),(5,27)] := splitPiece (transfer piece136 (by decide) (by decide)) (transfer piece139 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece141 : checked node0 2 none ![(4,4),(17,35),(21,35),(5,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node480 2 none ![(4,4),(17,26),(21,35),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece143 : checked node489 2 none ![(4,4),(27,35),(21,35),(17,27)] := by decide

private theorem piece144 : checked node490 2 none ![(4,4),(17,35),(21,35),(17,27)] := splitPiece (transfer piece142 (by decide) (by decide)) (transfer piece143 (by decide) (by decide))

private theorem piece145 : checked node491 2 none ![(4,4),(17,35),(21,35),(5,27)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece144 (by decide) (by decide))

private theorem piece146 : checked node492 2 none ![(4,4),(17,35),(5,35),(5,27)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece145 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece147 : checked node1 2 none ![(4,4),(17,35),(5,35),(28,50)] := by decide

private theorem piece148 : checked node493 2 none ![(4,4),(17,35),(5,35),(5,50)] := splitPiece (transfer piece146 (by decide) (by decide)) (transfer piece147 (by decide) (by decide))

private theorem piece149 : checked node494 2 (some (0,![(0,5),(21,31),(11,29),(17,43)])) ![(4,4),(17,35),(5,35),(5,50)] := endPiece (transfer piece148 (by decide) (by decide))

private theorem piece150 : checked node495 3 none ![(0,4),(25,28),(19,21),(29,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece149 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece151 : checked node446 3 none ![(0,4),(25,28),(22,24),(29,32)] := by decide

private theorem piece152 : checked node496 3 none ![(0,4),(25,28),(19,24),(29,32)] := splitPiece (transfer piece150 (by decide) (by decide)) (transfer piece151 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece153 : checked node15 2 none ![(4,4),(21,39),(5,20),(5,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece154 : checked node507 2 none ![(4,4),(21,30),(5,20),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece155 : checked node515 2 none ![(4,4),(31,39),(5,20),(17,27)] := by decide

private theorem piece156 : checked node516 2 none ![(4,4),(21,39),(5,20),(17,27)] := splitPiece (transfer piece154 (by decide) (by decide)) (transfer piece155 (by decide) (by decide))

private theorem piece157 : checked node517 2 none ![(4,4),(21,39),(5,20),(5,27)] := splitPiece (transfer piece153 (by decide) (by decide)) (transfer piece156 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece158 : checked node0 2 none ![(4,4),(21,39),(21,35),(5,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece159 : checked node526 2 none ![(4,4),(21,30),(21,35),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece160 : checked node533 2 none ![(4,4),(31,39),(21,35),(17,27)] := by decide

private theorem piece161 : checked node534 2 none ![(4,4),(21,39),(21,35),(17,27)] := splitPiece (transfer piece159 (by decide) (by decide)) (transfer piece160 (by decide) (by decide))

private theorem piece162 : checked node535 2 none ![(4,4),(21,39),(21,35),(5,27)] := splitPiece (transfer piece158 (by decide) (by decide)) (transfer piece161 (by decide) (by decide))

private theorem piece163 : checked node536 2 none ![(4,4),(21,39),(5,35),(5,27)] := splitPiece (transfer piece157 (by decide) (by decide)) (transfer piece162 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece164 : checked node1 2 none ![(4,4),(21,39),(5,35),(28,50)] := by decide

private theorem piece165 : checked node537 2 none ![(4,4),(21,39),(5,35),(5,50)] := splitPiece (transfer piece163 (by decide) (by decide)) (transfer piece164 (by decide) (by decide))

private theorem piece166 : checked node538 2 (some (0,![(0,5),(25,35),(11,29),(17,43)])) ![(4,4),(21,39),(5,35),(5,50)] := endPiece (transfer piece165 (by decide) (by decide))

private theorem piece167 : checked node539 3 none ![(0,4),(29,31),(19,21),(29,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece166 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece168 : checked node446 3 none ![(0,4),(29,31),(22,24),(29,32)] := by decide

private theorem piece169 : checked node540 3 none ![(0,4),(29,31),(19,24),(29,32)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

private theorem piece170 : checked node541 3 none ![(0,4),(25,31),(19,24),(29,32)] := splitPiece (transfer piece152 (by decide) (by decide)) (transfer piece169 (by decide) (by decide))

private theorem piece171 : checked node542 3 none ![(0,4),(25,31),(19,24),(25,32)] := splitPiece (transfer piece135 (by decide) (by decide)) (transfer piece170 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece172 : checked node1 3 none ![(5,9),(25,31),(19,24),(25,32)] := by decide

private theorem piece173 : checked node543 3 none ![(0,9),(25,31),(19,24),(25,32)] := splitPiece (transfer piece171 (by decide) (by decide)) (transfer piece172 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece174 : checked node567 3 none ![(0,2),(25,28),(25,29),(25,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece175 : checked node568 3 none ![(3,4),(25,28),(25,27),(25,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece176 : checked node574 2 none ![(1,5),(21,31),(21,29),(33,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece177 : checked node577 2 none ![(1,5),(21,31),(30,37),(33,39)] := by decide

private theorem piece178 : checked node578 2 none ![(1,5),(21,31),(21,37),(33,39)] := splitPiece (transfer piece176 (by decide) (by decide)) (transfer piece177 (by decide) (by decide))

private theorem piece179 : checked node579 2 (some (0,![(1,5),(21,31),(21,37),(13,39)])) ![(0,7),(17,35),(15,43),(44,44)] := midPiece (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node580 3 none ![(3,4),(25,28),(28,29),(25,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece179 (by decide) (by decide)

private theorem piece181 : checked node581 3 none ![(3,4),(25,28),(25,29),(25,28)] := splitPiece (transfer piece175 (by decide) (by decide)) (transfer piece180 (by decide) (by decide))

private theorem piece182 : checked node582 3 none ![(0,4),(25,28),(25,29),(25,28)] := splitPiece (transfer piece174 (by decide) (by decide)) (transfer piece181 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece183 : checked node605 3 none ![(0,2),(29,31),(25,29),(25,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece184 : checked node568 3 none ![(3,4),(29,31),(25,27),(25,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece185 : checked node610 2 none ![(1,5),(25,35),(21,29),(33,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece186 : checked node612 2 none ![(1,5),(25,35),(30,37),(33,39)] := by decide

private theorem piece187 : checked node613 2 none ![(1,5),(25,35),(21,37),(33,39)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece186 (by decide) (by decide))

private theorem piece188 : checked node614 2 (some (0,![(1,5),(25,35),(21,37),(13,39)])) ![(0,7),(21,39),(15,43),(44,44)] := midPiece (transfer piece187 (by decide) (by decide))

private theorem piece189 : checked node615 3 none ![(3,4),(29,31),(28,29),(25,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece188 (by decide) (by decide)

private theorem piece190 : checked node616 3 none ![(3,4),(29,31),(25,29),(25,28)] := splitPiece (transfer piece184 (by decide) (by decide)) (transfer piece189 (by decide) (by decide))

private theorem piece191 : checked node617 3 none ![(0,4),(29,31),(25,29),(25,28)] := splitPiece (transfer piece183 (by decide) (by decide)) (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node618 3 none ![(0,4),(25,31),(25,29),(25,28)] := splitPiece (transfer piece182 (by decide) (by decide)) (transfer piece191 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece193 : checked node625 3 none ![(0,2),(25,28),(25,29),(29,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece194 : checked node568 3 none ![(3,4),(25,28),(25,27),(29,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece195 : checked node629 2 none ![(1,5),(21,26),(21,29),(33,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece196 : checked node631 2 none ![(1,5),(27,31),(21,29),(33,43)] := by decide

private theorem piece197 : checked node632 2 none ![(1,5),(21,31),(21,29),(33,43)] := splitPiece (transfer piece195 (by decide) (by decide)) (transfer piece196 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece198 : checked node637 2 none ![(1,5),(21,31),(30,37),(33,43)] := by decide

private theorem piece199 : checked node638 2 none ![(1,5),(21,31),(21,37),(33,43)] := splitPiece (transfer piece197 (by decide) (by decide)) (transfer piece198 (by decide) (by decide))

private theorem piece200 : checked node639 2 (some (0,![(1,5),(21,31),(21,37),(17,43)])) ![(0,7),(17,35),(15,43),(44,44)] := midPiece (transfer piece199 (by decide) (by decide))

private theorem piece201 : checked node640 3 none ![(3,4),(25,28),(28,29),(29,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece200 (by decide) (by decide)

private theorem piece202 : checked node641 3 none ![(3,4),(25,28),(25,29),(29,32)] := splitPiece (transfer piece194 (by decide) (by decide)) (transfer piece201 (by decide) (by decide))

private theorem piece203 : checked node642 3 none ![(0,4),(25,28),(25,29),(29,32)] := splitPiece (transfer piece193 (by decide) (by decide)) (transfer piece202 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece204 : checked node649 3 none ![(0,2),(29,31),(25,29),(29,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece205 : checked node568 3 none ![(3,4),(29,31),(25,27),(29,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece206 : checked node652 2 none ![(1,5),(25,30),(21,29),(33,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece207 : checked node654 2 none ![(1,5),(31,35),(21,29),(33,43)] := by decide

private theorem piece208 : checked node655 2 none ![(1,5),(25,35),(21,29),(33,43)] := splitPiece (transfer piece206 (by decide) (by decide)) (transfer piece207 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece209 : checked node658 2 none ![(1,5),(25,35),(30,37),(33,43)] := by decide

private theorem piece210 : checked node659 2 none ![(1,5),(25,35),(21,37),(33,43)] := splitPiece (transfer piece208 (by decide) (by decide)) (transfer piece209 (by decide) (by decide))

private theorem piece211 : checked node660 2 (some (0,![(1,5),(25,35),(21,37),(17,43)])) ![(0,7),(21,39),(15,43),(44,44)] := midPiece (transfer piece210 (by decide) (by decide))

private theorem piece212 : checked node661 3 none ![(3,4),(29,31),(28,29),(29,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece211 (by decide) (by decide)

private theorem piece213 : checked node662 3 none ![(3,4),(29,31),(25,29),(29,32)] := splitPiece (transfer piece205 (by decide) (by decide)) (transfer piece212 (by decide) (by decide))

private theorem piece214 : checked node663 3 none ![(0,4),(29,31),(25,29),(29,32)] := splitPiece (transfer piece204 (by decide) (by decide)) (transfer piece213 (by decide) (by decide))

private theorem piece215 : checked node664 3 none ![(0,4),(25,31),(25,29),(29,32)] := splitPiece (transfer piece203 (by decide) (by decide)) (transfer piece214 (by decide) (by decide))

private theorem piece216 : checked node665 3 none ![(0,4),(25,31),(25,29),(25,32)] := splitPiece (transfer piece192 (by decide) (by decide)) (transfer piece215 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece217 : checked node1 3 none ![(5,9),(25,31),(25,29),(25,32)] := by decide

private theorem piece218 : checked node666 3 none ![(0,9),(25,31),(25,29),(25,32)] := splitPiece (transfer piece216 (by decide) (by decide)) (transfer piece217 (by decide) (by decide))

private theorem piece219 : checked node667 3 none ![(0,9),(25,31),(19,29),(25,32)] := splitPiece (transfer piece173 (by decide) (by decide)) (transfer piece218 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece220 : checked node679 3 none ![(0,4),(25,28),(19,24),(33,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece221 : checked node687 2 none ![(4,4),(17,26),(5,20),(13,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece222 : checked node695 2 none ![(4,4),(27,35),(5,20),(13,31)] := by decide

private theorem piece223 : checked node696 2 none ![(4,4),(17,35),(5,20),(13,31)] := splitPiece (transfer piece221 (by decide) (by decide)) (transfer piece222 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece224 : checked node704 2 none ![(4,4),(17,26),(21,35),(13,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece225 : checked node712 2 none ![(4,4),(27,35),(21,35),(13,31)] := by decide

private theorem piece226 : checked node713 2 none ![(4,4),(17,35),(21,35),(13,31)] := splitPiece (transfer piece224 (by decide) (by decide)) (transfer piece225 (by decide) (by decide))

private theorem piece227 : checked node714 2 none ![(4,4),(17,35),(5,35),(13,31)] := splitPiece (transfer piece223 (by decide) (by decide)) (transfer piece226 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece228 : checked node1 2 none ![(4,4),(17,35),(5,35),(32,50)] := by decide

private theorem piece229 : checked node715 2 none ![(4,4),(17,35),(5,35),(13,50)] := splitPiece (transfer piece227 (by decide) (by decide)) (transfer piece228 (by decide) (by decide))

private theorem piece230 : checked node716 2 (some (0,![(0,5),(21,31),(11,29),(25,50)])) ![(4,4),(17,35),(5,35),(13,50)] := endPiece (transfer piece229 (by decide) (by decide))

private theorem piece231 : checked node717 3 none ![(0,4),(25,28),(19,21),(37,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece230 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece232 : checked node332 3 none ![(0,4),(25,28),(22,24),(37,39)] := by decide

private theorem piece233 : checked node718 3 none ![(0,4),(25,28),(19,24),(37,39)] := splitPiece (transfer piece231 (by decide) (by decide)) (transfer piece232 (by decide) (by decide))

private theorem piece234 : checked node719 3 none ![(0,4),(25,28),(19,24),(33,39)] := splitPiece (transfer piece220 (by decide) (by decide)) (transfer piece233 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece235 : checked node731 3 none ![(0,4),(29,31),(19,24),(33,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece236 : checked node739 2 none ![(4,4),(21,30),(5,20),(13,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece237 : checked node745 2 none ![(4,4),(31,39),(5,20),(13,31)] := by decide

private theorem piece238 : checked node746 2 none ![(4,4),(21,39),(5,20),(13,31)] := splitPiece (transfer piece236 (by decide) (by decide)) (transfer piece237 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece239 : checked node754 2 none ![(4,4),(21,30),(21,35),(13,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece240 : checked node760 2 none ![(4,4),(31,39),(21,35),(13,31)] := by decide

private theorem piece241 : checked node761 2 none ![(4,4),(21,39),(21,35),(13,31)] := splitPiece (transfer piece239 (by decide) (by decide)) (transfer piece240 (by decide) (by decide))

private theorem piece242 : checked node762 2 none ![(4,4),(21,39),(5,35),(13,31)] := splitPiece (transfer piece238 (by decide) (by decide)) (transfer piece241 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece243 : checked node1 2 none ![(4,4),(21,39),(5,35),(32,50)] := by decide

private theorem piece244 : checked node763 2 none ![(4,4),(21,39),(5,35),(13,50)] := splitPiece (transfer piece242 (by decide) (by decide)) (transfer piece243 (by decide) (by decide))

private theorem piece245 : checked node764 2 (some (0,![(0,5),(25,35),(11,29),(25,50)])) ![(4,4),(21,39),(5,35),(13,50)] := endPiece (transfer piece244 (by decide) (by decide))

private theorem piece246 : checked node765 3 none ![(0,4),(29,31),(19,21),(37,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece245 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece247 : checked node332 3 none ![(0,4),(29,31),(22,24),(37,39)] := by decide

private theorem piece248 : checked node766 3 none ![(0,4),(29,31),(19,24),(37,39)] := splitPiece (transfer piece246 (by decide) (by decide)) (transfer piece247 (by decide) (by decide))

private theorem piece249 : checked node767 3 none ![(0,4),(29,31),(19,24),(33,39)] := splitPiece (transfer piece235 (by decide) (by decide)) (transfer piece248 (by decide) (by decide))

private theorem piece250 : checked node768 3 none ![(0,4),(25,31),(19,24),(33,39)] := splitPiece (transfer piece234 (by decide) (by decide)) (transfer piece249 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece251 : checked node1 3 none ![(5,9),(25,31),(19,24),(33,39)] := by decide

private theorem piece252 : checked node769 3 none ![(0,9),(25,31),(19,24),(33,39)] := splitPiece (transfer piece250 (by decide) (by decide)) (transfer piece251 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece253 : checked node770 3 none ![(0,9),(25,31),(25,29),(33,39)] := by decide

private theorem piece254 : checked node771 3 none ![(0,9),(25,31),(19,29),(33,39)] := splitPiece (transfer piece252 (by decide) (by decide)) (transfer piece253 (by decide) (by decide))

private theorem piece255 : checked node772 3 none ![(0,9),(25,31),(19,29),(25,39)] := splitPiece (transfer piece219 (by decide) (by decide)) (transfer piece254 (by decide) (by decide))

private theorem piece256 : checked node773 3 (some (0,![(0,9),(25,31),(19,50),(0,39)])) ![(0,11),(21,35),(13,22),(36,36)] := midPiece (transfer piece255 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece257 : checked node793 3 (some (0,![(0,9),(25,31),(19,50),(0,39)])) ![(0,11),(21,35),(23,31),(36,36)] := by decide

private theorem piece258 : checked node794 3 (some (0,![(0,9),(25,31),(19,50),(0,39)])) ![(0,11),(21,35),(13,31),(36,36)] := splitPiece (transfer piece256 (by decide) (by decide)) (transfer piece257 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece259 : checked node798 3 (some (0,![(0,9),(25,31),(19,50),(0,39)])) ![(0,11),(21,35),(32,50),(36,36)] := by decide

private theorem piece260 : checked node799 3 (some (0,![(0,9),(25,31),(19,50),(0,39)])) ![(0,11),(21,35),(13,50),(36,36)] := splitPiece (transfer piece258 (by decide) (by decide)) (transfer piece259 (by decide) (by decide))

private theorem piece261 : checked node800 4 none ![(0,7),(28,28),(26,50),(0,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece134 (by decide) (by decide)
  · exact transfer piece260 (by decide) (by decide)

private theorem piece262 : checked node801 4 none ![(0,7),(28,28),(1,50),(0,27)] := splitPiece (transfer piece133 (by decide) (by decide)) (transfer piece261 (by decide) (by decide))

private theorem piece263 : checked node802 4 (some (0,![(0,5),(7,49),(1,50),(0,15)])) ![(0,7),(28,28),(1,50),(0,27)] := endPiece (transfer piece262 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece264 : checked node13 4 (some (0,![(0,5),(7,49),(1,50),(0,15)])) ![(0,7),(3,49),(28,28),(0,27)] := by decide

private theorem piece265 : checked node803 5 none ![(0,3),(11,49),(1,50),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece263 (by decide) (by decide)
  · exact transfer piece264 (by decide) (by decide)
  · trivial

private theorem piece266 : checked node804 5 (some (0,![(0,1),(15,49),(5,50),(0,50)])) ![(0,3),(11,49),(1,50),(4,4)] := endPiece (transfer piece265 (by decide) (by decide))

private theorem piece267 : checked node805 6 none ![(0,0),(19,49),(13,50),(0,49)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece132 (by decide) (by decide)
  · exact transfer piece266 (by decide) (by decide)

private theorem piece268 : checked node806 6 (some (0,![(0,25),(23,49),(19,50),(0,37)])) ![(0,0),(19,49),(13,50),(0,49)] := endPiece (transfer piece267 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece269 : checked node811 5 (some (0,![(0,29),(15,49),(5,50),(0,11)])) ![(28,28),(11,49),(1,50),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece270 : checked node15 5 none ![(0,31),(28,28),(1,25),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece271 : checked node822 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,35),(21,35),(36,36),(0,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece272 : checked node823 4 none ![(0,9),(25,31),(19,24),(25,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece273 : checked node838 4 none ![(0,4),(25,28),(19,24),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece274 : checked node847 4 none ![(0,4),(29,31),(19,24),(31,35)] := by decide

private theorem piece275 : checked node848 4 none ![(0,4),(25,31),(19,24),(31,35)] := splitPiece (transfer piece273 (by decide) (by decide)) (transfer piece274 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece276 : checked node1 4 none ![(5,9),(25,31),(19,24),(31,35)] := by decide

private theorem piece277 : checked node849 4 none ![(0,9),(25,31),(19,24),(31,35)] := splitPiece (transfer piece275 (by decide) (by decide)) (transfer piece276 (by decide) (by decide))

private theorem piece278 : checked node850 4 none ![(0,9),(25,31),(19,24),(25,35)] := splitPiece (transfer piece272 (by decide) (by decide)) (transfer piece277 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece279 : checked node567 4 none ![(0,2),(25,28),(25,29),(25,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece280 : checked node568 4 none ![(3,4),(25,28),(25,27),(25,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece281 : checked node574 3 none ![(1,5),(21,31),(21,29),(33,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece282 : checked node577 3 none ![(1,5),(21,31),(30,37),(33,39)] := by decide

private theorem piece283 : checked node578 3 none ![(1,5),(21,31),(21,37),(33,39)] := splitPiece (transfer piece281 (by decide) (by decide)) (transfer piece282 (by decide) (by decide))

private theorem piece284 : checked node579 3 (some (0,![(1,5),(21,31),(21,37),(13,39)])) ![(0,7),(17,35),(15,43),(44,44)] := midPiece (transfer piece283 (by decide) (by decide))

private theorem piece285 : checked node580 4 none ![(3,4),(25,28),(28,29),(25,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece284 (by decide) (by decide)

private theorem piece286 : checked node581 4 none ![(3,4),(25,28),(25,29),(25,27)] := splitPiece (transfer piece280 (by decide) (by decide)) (transfer piece285 (by decide) (by decide))

private theorem piece287 : checked node582 4 none ![(0,4),(25,28),(25,29),(25,27)] := splitPiece (transfer piece279 (by decide) (by decide)) (transfer piece286 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece288 : checked node567 4 none ![(0,2),(25,28),(25,29),(28,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece289 : checked node568 4 none ![(3,4),(25,28),(25,27),(28,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece290 : checked node855 3 none ![(1,5),(21,31),(21,29),(33,41)] := by decide

set_option maxHeartbeats 0 in
private theorem piece291 : checked node860 3 none ![(1,5),(21,31),(30,37),(33,41)] := by decide

private theorem piece292 : checked node861 3 none ![(1,5),(21,31),(21,37),(33,41)] := splitPiece (transfer piece290 (by decide) (by decide)) (transfer piece291 (by decide) (by decide))

private theorem piece293 : checked node862 3 (some (0,![(1,5),(21,31),(21,37),(17,41)])) ![(0,7),(17,35),(15,43),(44,44)] := midPiece (transfer piece292 (by decide) (by decide))

private theorem piece294 : checked node863 4 none ![(3,4),(25,28),(28,29),(28,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece293 (by decide) (by decide)

private theorem piece295 : checked node864 4 none ![(3,4),(25,28),(25,29),(28,30)] := splitPiece (transfer piece289 (by decide) (by decide)) (transfer piece294 (by decide) (by decide))

private theorem piece296 : checked node865 4 none ![(0,4),(25,28),(25,29),(28,30)] := splitPiece (transfer piece288 (by decide) (by decide)) (transfer piece295 (by decide) (by decide))

private theorem piece297 : checked node866 4 none ![(0,4),(25,28),(25,29),(25,30)] := splitPiece (transfer piece287 (by decide) (by decide)) (transfer piece296 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece298 : checked node605 4 none ![(0,2),(29,31),(25,29),(25,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece299 : checked node568 4 none ![(3,4),(29,31),(25,27),(25,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece300 : checked node610 3 none ![(1,5),(25,35),(21,29),(33,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece301 : checked node612 3 none ![(1,5),(25,35),(30,37),(33,39)] := by decide

private theorem piece302 : checked node613 3 none ![(1,5),(25,35),(21,37),(33,39)] := splitPiece (transfer piece300 (by decide) (by decide)) (transfer piece301 (by decide) (by decide))

private theorem piece303 : checked node614 3 (some (0,![(1,5),(25,35),(21,37),(13,39)])) ![(0,7),(21,39),(15,43),(44,44)] := midPiece (transfer piece302 (by decide) (by decide))

private theorem piece304 : checked node615 4 none ![(3,4),(29,31),(28,29),(25,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece303 (by decide) (by decide)

private theorem piece305 : checked node616 4 none ![(3,4),(29,31),(25,29),(25,27)] := splitPiece (transfer piece299 (by decide) (by decide)) (transfer piece304 (by decide) (by decide))

private theorem piece306 : checked node617 4 none ![(0,4),(29,31),(25,29),(25,27)] := splitPiece (transfer piece298 (by decide) (by decide)) (transfer piece305 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece307 : checked node605 4 none ![(0,2),(29,31),(25,29),(28,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece308 : checked node568 4 none ![(3,4),(29,31),(25,27),(28,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece309 : checked node870 3 none ![(1,5),(25,35),(21,29),(33,41)] := by decide

set_option maxHeartbeats 0 in
private theorem piece310 : checked node873 3 none ![(1,5),(25,35),(30,37),(33,41)] := by decide

private theorem piece311 : checked node874 3 none ![(1,5),(25,35),(21,37),(33,41)] := splitPiece (transfer piece309 (by decide) (by decide)) (transfer piece310 (by decide) (by decide))

private theorem piece312 : checked node875 3 (some (0,![(1,5),(25,35),(21,37),(17,41)])) ![(0,7),(21,39),(15,43),(44,44)] := midPiece (transfer piece311 (by decide) (by decide))

private theorem piece313 : checked node876 4 none ![(3,4),(29,31),(28,29),(28,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece312 (by decide) (by decide)

private theorem piece314 : checked node877 4 none ![(3,4),(29,31),(25,29),(28,30)] := splitPiece (transfer piece308 (by decide) (by decide)) (transfer piece313 (by decide) (by decide))

private theorem piece315 : checked node878 4 none ![(0,4),(29,31),(25,29),(28,30)] := splitPiece (transfer piece307 (by decide) (by decide)) (transfer piece314 (by decide) (by decide))

private theorem piece316 : checked node879 4 none ![(0,4),(29,31),(25,29),(25,30)] := splitPiece (transfer piece306 (by decide) (by decide)) (transfer piece315 (by decide) (by decide))

private theorem piece317 : checked node880 4 none ![(0,4),(25,31),(25,29),(25,30)] := splitPiece (transfer piece297 (by decide) (by decide)) (transfer piece316 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece318 : checked node1 4 none ![(5,9),(25,31),(25,29),(25,30)] := by decide

private theorem piece319 : checked node881 4 none ![(0,9),(25,31),(25,29),(25,30)] := splitPiece (transfer piece317 (by decide) (by decide)) (transfer piece318 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece320 : checked node774 4 none ![(0,2),(25,28),(25,29),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece321 : checked node885 4 none ![(3,4),(25,28),(25,27),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece322 : checked node886 3 none ![(1,5),(21,31),(21,29),(33,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece323 : checked node887 3 none ![(1,5),(21,31),(30,37),(33,47)] := by decide

private theorem piece324 : checked node888 3 none ![(1,5),(21,31),(21,37),(33,47)] := splitPiece (transfer piece322 (by decide) (by decide)) (transfer piece323 (by decide) (by decide))

private theorem piece325 : checked node889 3 (some (0,![(1,5),(21,31),(21,37),(19,47)])) ![(0,7),(17,35),(15,43),(44,44)] := midPiece (transfer piece324 (by decide) (by decide))

private theorem piece326 : checked node890 4 none ![(3,4),(25,28),(28,29),(31,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece325 (by decide) (by decide)

private theorem piece327 : checked node891 4 none ![(3,4),(25,28),(25,29),(31,35)] := splitPiece (transfer piece321 (by decide) (by decide)) (transfer piece326 (by decide) (by decide))

private theorem piece328 : checked node892 4 none ![(0,4),(25,28),(25,29),(31,35)] := splitPiece (transfer piece320 (by decide) (by decide)) (transfer piece327 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece329 : checked node774 4 none ![(0,2),(29,31),(25,29),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece330 : checked node885 4 none ![(3,4),(29,31),(25,27),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece331 : checked node893 3 none ![(1,5),(25,35),(21,29),(33,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece332 : checked node894 3 none ![(1,5),(25,35),(30,37),(33,47)] := by decide

private theorem piece333 : checked node895 3 none ![(1,5),(25,35),(21,37),(33,47)] := splitPiece (transfer piece331 (by decide) (by decide)) (transfer piece332 (by decide) (by decide))

private theorem piece334 : checked node896 3 (some (0,![(1,5),(25,35),(21,37),(19,47)])) ![(0,7),(21,39),(15,43),(44,44)] := midPiece (transfer piece333 (by decide) (by decide))

private theorem piece335 : checked node897 4 none ![(3,4),(29,31),(28,29),(31,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece334 (by decide) (by decide)

private theorem piece336 : checked node898 4 none ![(3,4),(29,31),(25,29),(31,35)] := splitPiece (transfer piece330 (by decide) (by decide)) (transfer piece335 (by decide) (by decide))

private theorem piece337 : checked node899 4 none ![(0,4),(29,31),(25,29),(31,35)] := splitPiece (transfer piece329 (by decide) (by decide)) (transfer piece336 (by decide) (by decide))

private theorem piece338 : checked node900 4 none ![(0,4),(25,31),(25,29),(31,35)] := splitPiece (transfer piece328 (by decide) (by decide)) (transfer piece337 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece339 : checked node1 4 none ![(5,9),(25,31),(25,29),(31,35)] := by decide

private theorem piece340 : checked node901 4 none ![(0,9),(25,31),(25,29),(31,35)] := splitPiece (transfer piece338 (by decide) (by decide)) (transfer piece339 (by decide) (by decide))

private theorem piece341 : checked node902 4 none ![(0,9),(25,31),(25,29),(25,35)] := splitPiece (transfer piece319 (by decide) (by decide)) (transfer piece340 (by decide) (by decide))

private theorem piece342 : checked node903 4 none ![(0,9),(25,31),(19,29),(25,35)] := splitPiece (transfer piece278 (by decide) (by decide)) (transfer piece341 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece343 : checked node1 4 none ![(10,19),(25,31),(19,29),(25,35)] := by decide

private theorem piece344 : checked node904 4 none ![(0,19),(25,31),(19,29),(25,35)] := splitPiece (transfer piece342 (by decide) (by decide)) (transfer piece343 (by decide) (by decide))

private theorem piece345 : checked node905 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,17),(21,35),(13,22),(36,36)] := midPiece (transfer piece344 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece346 : checked node908 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,17),(21,35),(23,31),(36,36)] := by decide

private theorem piece347 : checked node909 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,17),(21,35),(13,31),(36,36)] := splitPiece (transfer piece345 (by decide) (by decide)) (transfer piece346 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece348 : checked node2 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(18,35),(21,35),(13,31),(36,36)] := by decide

private theorem piece349 : checked node910 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,35),(21,35),(13,31),(36,36)] := splitPiece (transfer piece347 (by decide) (by decide)) (transfer piece348 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece350 : checked node915 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,35),(21,35),(32,50),(36,36)] := by decide

private theorem piece351 : checked node916 4 (some (0,![(0,33),(25,31),(19,50),(0,35)])) ![(0,35),(21,35),(13,50),(36,36)] := splitPiece (transfer piece349 (by decide) (by decide)) (transfer piece350 (by decide) (by decide))

private theorem piece352 : checked node917 5 none ![(0,31),(28,28),(26,50),(0,23)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece271 (by decide) (by decide)
  · exact transfer piece351 (by decide) (by decide)

private theorem piece353 : checked node918 5 none ![(0,31),(28,28),(1,50),(0,23)] := splitPiece (transfer piece270 (by decide) (by decide)) (transfer piece352 (by decide) (by decide))

private theorem piece354 : checked node919 5 (some (0,![(0,29),(15,49),(5,50),(0,11)])) ![(0,31),(28,28),(1,50),(0,23)] := endPiece (transfer piece353 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece355 : checked node3 5 (some (0,![(0,29),(15,49),(5,50),(0,11)])) ![(0,31),(11,49),(28,28),(0,23)] := by decide

private theorem piece356 : checked node920 6 none ![(0,27),(19,49),(13,50),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece269 (by decide) (by decide)
  · exact transfer piece354 (by decide) (by decide)
  · exact transfer piece355 (by decide) (by decide)
  · trivial

private theorem piece357 : checked node921 6 (some (0,![(0,25),(23,49),(19,50),(0,37)])) ![(0,27),(19,49),(13,50),(0,0)] := endPiece (transfer piece356 (by decide) (by decide))

private theorem piece358 : checked node922 7 none ![(0,24),(26,49),(26,50),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece268 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece357 (by decide) (by decide)

private theorem piece359 : checked node923 7 none ![(0,24),(1,49),(26,50),(0,25)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece358 (by decide) (by decide))

private theorem piece360 : checked node924 7 none ![(0,24),(1,49),(1,50),(0,25)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece359 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece361 : checked node0 7 none ![(25,49),(1,49),(1,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece362 : checked node930 7 none ![(25,49),(1,25),(26,50),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece363 : checked node61 7 none ![(25,31),(26,37),(26,32),(0,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece364 : checked node942 7 none ![(25,28),(26,31),(33,38),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece365 : checked node951 7 none ![(29,31),(26,28),(33,38),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece366 : checked node0 7 none ![(29,31),(29,31),(33,35),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece367 : checked node974 7 none ![(29,31),(29,31),(36,38),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece368 : checked node991 7 none ![(29,30),(29,31),(36,38),(2,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece369 : checked node1008 7 none ![(31,31),(29,31),(36,38),(2,3)] := by decide

private theorem piece370 : checked node1009 7 none ![(29,31),(29,31),(36,38),(2,3)] := splitPiece (transfer piece368 (by decide) (by decide)) (transfer piece369 (by decide) (by decide))

private theorem piece371 : checked node1010 7 none ![(29,31),(29,31),(36,38),(0,3)] := splitPiece (transfer piece367 (by decide) (by decide)) (transfer piece370 (by decide) (by decide))

private theorem piece372 : checked node1011 7 none ![(29,31),(29,31),(33,38),(0,3)] := splitPiece (transfer piece366 (by decide) (by decide)) (transfer piece371 (by decide) (by decide))

private theorem piece373 : checked node1012 7 none ![(29,31),(26,31),(33,38),(0,3)] := splitPiece (transfer piece365 (by decide) (by decide)) (transfer piece372 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece374 : checked node1022 7 none ![(29,31),(26,28),(33,38),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece375 : checked node0 7 none ![(29,31),(29,31),(33,35),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece376 : checked node1038 7 none ![(29,30),(29,31),(36,38),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece377 : checked node1053 7 none ![(31,31),(29,31),(36,38),(4,6)] := by decide

private theorem piece378 : checked node1054 7 none ![(29,31),(29,31),(36,38),(4,6)] := splitPiece (transfer piece376 (by decide) (by decide)) (transfer piece377 (by decide) (by decide))

private theorem piece379 : checked node1055 7 none ![(29,31),(29,31),(33,38),(4,6)] := splitPiece (transfer piece375 (by decide) (by decide)) (transfer piece378 (by decide) (by decide))

private theorem piece380 : checked node1056 7 none ![(29,31),(26,31),(33,38),(4,6)] := splitPiece (transfer piece374 (by decide) (by decide)) (transfer piece379 (by decide) (by decide))

private theorem piece381 : checked node1057 7 none ![(29,31),(26,31),(33,38),(0,6)] := splitPiece (transfer piece373 (by decide) (by decide)) (transfer piece380 (by decide) (by decide))

private theorem piece382 : checked node1058 7 none ![(25,31),(26,31),(33,38),(0,6)] := splitPiece (transfer piece364 (by decide) (by decide)) (transfer piece381 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece383 : checked node1074 7 none ![(25,31),(32,37),(33,38),(0,6)] := by decide

private theorem piece384 : checked node1075 7 none ![(25,31),(26,37),(33,38),(0,6)] := splitPiece (transfer piece382 (by decide) (by decide)) (transfer piece383 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece385 : checked node1079 7 none ![(25,28),(26,31),(33,38),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece386 : checked node1082 7 none ![(29,31),(26,28),(33,38),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece387 : checked node0 7 none ![(29,31),(29,31),(33,35),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece388 : checked node1104 7 none ![(29,30),(29,31),(36,38),(7,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece389 : checked node1125 7 none ![(31,31),(29,31),(36,38),(7,9)] := by decide

private theorem piece390 : checked node1126 7 none ![(29,31),(29,31),(36,38),(7,9)] := splitPiece (transfer piece388 (by decide) (by decide)) (transfer piece389 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece391 : checked node1138 7 none ![(29,31),(29,31),(36,38),(10,12)] := by decide

private theorem piece392 : checked node1139 7 none ![(29,31),(29,31),(36,38),(7,12)] := splitPiece (transfer piece390 (by decide) (by decide)) (transfer piece391 (by decide) (by decide))

private theorem piece393 : checked node1140 7 none ![(29,31),(29,31),(33,38),(7,12)] := splitPiece (transfer piece387 (by decide) (by decide)) (transfer piece392 (by decide) (by decide))

private theorem piece394 : checked node1141 7 none ![(29,31),(26,31),(33,38),(7,12)] := splitPiece (transfer piece386 (by decide) (by decide)) (transfer piece393 (by decide) (by decide))

private theorem piece395 : checked node1142 7 none ![(25,31),(26,31),(33,38),(7,12)] := splitPiece (transfer piece385 (by decide) (by decide)) (transfer piece394 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece396 : checked node1145 7 none ![(25,31),(32,37),(33,38),(7,12)] := by decide

private theorem piece397 : checked node1146 7 none ![(25,31),(26,37),(33,38),(7,12)] := splitPiece (transfer piece395 (by decide) (by decide)) (transfer piece396 (by decide) (by decide))

private theorem piece398 : checked node1147 7 none ![(25,31),(26,37),(33,38),(0,12)] := splitPiece (transfer piece384 (by decide) (by decide)) (transfer piece397 (by decide) (by decide))

private theorem piece399 : checked node1148 7 none ![(25,31),(26,37),(26,38),(0,12)] := splitPiece (transfer piece363 (by decide) (by decide)) (transfer piece398 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece400 : checked node1152 7 none ![(32,37),(26,37),(26,38),(0,12)] := by decide

private theorem piece401 : checked node1153 7 none ![(25,37),(26,37),(26,38),(0,12)] := splitPiece (transfer piece399 (by decide) (by decide)) (transfer piece400 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece402 : checked node1158 7 none ![(25,37),(38,49),(26,38),(0,12)] := by decide

private theorem piece403 : checked node1159 7 none ![(25,37),(26,49),(26,38),(0,12)] := splitPiece (transfer piece401 (by decide) (by decide)) (transfer piece402 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece404 : checked node1160 7 none ![(25,28),(26,31),(39,44),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece405 : checked node951 7 none ![(29,31),(26,28),(39,44),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece406 : checked node1162 7 none ![(29,31),(29,31),(39,41),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece407 : checked node1163 7 none ![(29,30),(29,31),(39,41),(2,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece408 : checked node1008 7 none ![(31,31),(29,31),(39,41),(2,3)] := by decide

private theorem piece409 : checked node1164 7 none ![(29,31),(29,31),(39,41),(2,3)] := splitPiece (transfer piece407 (by decide) (by decide)) (transfer piece408 (by decide) (by decide))

private theorem piece410 : checked node1165 7 none ![(29,31),(29,31),(39,41),(0,3)] := splitPiece (transfer piece406 (by decide) (by decide)) (transfer piece409 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece411 : checked node1162 7 none ![(29,31),(29,31),(42,44),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece412 : checked node1163 7 none ![(29,30),(29,31),(42,44),(2,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece413 : checked node1008 7 none ![(31,31),(29,31),(42,44),(2,3)] := by decide

private theorem piece414 : checked node1164 7 none ![(29,31),(29,31),(42,44),(2,3)] := splitPiece (transfer piece412 (by decide) (by decide)) (transfer piece413 (by decide) (by decide))

private theorem piece415 : checked node1165 7 none ![(29,31),(29,31),(42,44),(0,3)] := splitPiece (transfer piece411 (by decide) (by decide)) (transfer piece414 (by decide) (by decide))

private theorem piece416 : checked node1166 7 none ![(29,31),(29,31),(39,44),(0,3)] := splitPiece (transfer piece410 (by decide) (by decide)) (transfer piece415 (by decide) (by decide))

private theorem piece417 : checked node1167 7 none ![(29,31),(26,31),(39,44),(0,3)] := splitPiece (transfer piece405 (by decide) (by decide)) (transfer piece416 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece418 : checked node1022 7 none ![(29,31),(26,28),(39,44),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece419 : checked node1169 7 none ![(29,31),(29,31),(39,41),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece420 : checked node1169 7 none ![(29,31),(29,31),(42,44),(4,6)] := by decide

private theorem piece421 : checked node1170 7 none ![(29,31),(29,31),(39,44),(4,6)] := splitPiece (transfer piece419 (by decide) (by decide)) (transfer piece420 (by decide) (by decide))

private theorem piece422 : checked node1171 7 none ![(29,31),(26,31),(39,44),(4,6)] := splitPiece (transfer piece418 (by decide) (by decide)) (transfer piece421 (by decide) (by decide))

private theorem piece423 : checked node1172 7 none ![(29,31),(26,31),(39,44),(0,6)] := splitPiece (transfer piece417 (by decide) (by decide)) (transfer piece422 (by decide) (by decide))

private theorem piece424 : checked node1173 7 none ![(25,31),(26,31),(39,44),(0,6)] := splitPiece (transfer piece404 (by decide) (by decide)) (transfer piece423 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece425 : checked node1160 7 none ![(25,28),(26,31),(45,50),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece426 : checked node951 7 none ![(29,31),(26,28),(45,50),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece427 : checked node1162 7 none ![(29,31),(29,31),(45,47),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece428 : checked node1163 7 none ![(29,30),(29,31),(45,47),(2,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece429 : checked node1008 7 none ![(31,31),(29,31),(45,47),(2,3)] := by decide

private theorem piece430 : checked node1164 7 none ![(29,31),(29,31),(45,47),(2,3)] := splitPiece (transfer piece428 (by decide) (by decide)) (transfer piece429 (by decide) (by decide))

private theorem piece431 : checked node1165 7 none ![(29,31),(29,31),(45,47),(0,3)] := splitPiece (transfer piece427 (by decide) (by decide)) (transfer piece430 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece432 : checked node1176 7 none ![(29,31),(29,31),(48,50),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece433 : checked node1178 7 none ![(29,31),(29,31),(48,50),(2,3)] := by decide

private theorem piece434 : checked node1179 7 none ![(29,31),(29,31),(48,50),(0,3)] := splitPiece (transfer piece432 (by decide) (by decide)) (transfer piece433 (by decide) (by decide))

private theorem piece435 : checked node1180 7 none ![(29,31),(29,31),(45,50),(0,3)] := splitPiece (transfer piece431 (by decide) (by decide)) (transfer piece434 (by decide) (by decide))

private theorem piece436 : checked node1181 7 none ![(29,31),(26,31),(45,50),(0,3)] := splitPiece (transfer piece426 (by decide) (by decide)) (transfer piece435 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece437 : checked node1022 7 none ![(29,31),(26,28),(45,50),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece438 : checked node1169 7 none ![(29,31),(29,31),(45,47),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece439 : checked node1183 7 none ![(29,31),(29,31),(48,50),(4,6)] := by decide

private theorem piece440 : checked node1184 7 none ![(29,31),(29,31),(45,50),(4,6)] := splitPiece (transfer piece438 (by decide) (by decide)) (transfer piece439 (by decide) (by decide))

private theorem piece441 : checked node1185 7 none ![(29,31),(26,31),(45,50),(4,6)] := splitPiece (transfer piece437 (by decide) (by decide)) (transfer piece440 (by decide) (by decide))

private theorem piece442 : checked node1186 7 none ![(29,31),(26,31),(45,50),(0,6)] := splitPiece (transfer piece436 (by decide) (by decide)) (transfer piece441 (by decide) (by decide))

private theorem piece443 : checked node1187 7 none ![(25,31),(26,31),(45,50),(0,6)] := splitPiece (transfer piece425 (by decide) (by decide)) (transfer piece442 (by decide) (by decide))

private theorem piece444 : checked node1188 7 none ![(25,31),(26,31),(39,50),(0,6)] := splitPiece (transfer piece424 (by decide) (by decide)) (transfer piece443 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece445 : checked node1189 7 none ![(25,31),(32,37),(39,50),(0,6)] := by decide

private theorem piece446 : checked node1190 7 none ![(25,31),(26,37),(39,50),(0,6)] := splitPiece (transfer piece444 (by decide) (by decide)) (transfer piece445 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece447 : checked node1160 7 none ![(25,28),(26,31),(39,44),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece448 : checked node1082 7 none ![(29,31),(26,28),(39,44),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece449 : checked node1191 7 none ![(29,30),(29,31),(39,41),(7,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece450 : checked node1125 7 none ![(31,31),(29,31),(39,41),(7,9)] := by decide

private theorem piece451 : checked node1192 7 none ![(29,31),(29,31),(39,41),(7,9)] := splitPiece (transfer piece449 (by decide) (by decide)) (transfer piece450 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece452 : checked node1194 7 none ![(29,31),(29,31),(39,41),(10,12)] := by decide

private theorem piece453 : checked node1195 7 none ![(29,31),(29,31),(39,41),(7,12)] := splitPiece (transfer piece451 (by decide) (by decide)) (transfer piece452 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece454 : checked node1191 7 none ![(29,30),(29,31),(42,44),(7,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece455 : checked node1125 7 none ![(31,31),(29,31),(42,44),(7,9)] := by decide

private theorem piece456 : checked node1192 7 none ![(29,31),(29,31),(42,44),(7,9)] := splitPiece (transfer piece454 (by decide) (by decide)) (transfer piece455 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece457 : checked node1194 7 none ![(29,31),(29,31),(42,44),(10,12)] := by decide

private theorem piece458 : checked node1195 7 none ![(29,31),(29,31),(42,44),(7,12)] := splitPiece (transfer piece456 (by decide) (by decide)) (transfer piece457 (by decide) (by decide))

private theorem piece459 : checked node1196 7 none ![(29,31),(29,31),(39,44),(7,12)] := splitPiece (transfer piece453 (by decide) (by decide)) (transfer piece458 (by decide) (by decide))

private theorem piece460 : checked node1197 7 none ![(29,31),(26,31),(39,44),(7,12)] := splitPiece (transfer piece448 (by decide) (by decide)) (transfer piece459 (by decide) (by decide))

private theorem piece461 : checked node1198 7 none ![(25,31),(26,31),(39,44),(7,12)] := splitPiece (transfer piece447 (by decide) (by decide)) (transfer piece460 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece462 : checked node1160 7 none ![(25,28),(26,31),(45,50),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece463 : checked node1082 7 none ![(29,31),(26,28),(45,50),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece464 : checked node1191 7 none ![(29,30),(29,31),(45,47),(7,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece465 : checked node1125 7 none ![(31,31),(29,31),(45,47),(7,9)] := by decide

private theorem piece466 : checked node1192 7 none ![(29,31),(29,31),(45,47),(7,9)] := splitPiece (transfer piece464 (by decide) (by decide)) (transfer piece465 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece467 : checked node1194 7 none ![(29,31),(29,31),(45,47),(10,12)] := by decide

private theorem piece468 : checked node1195 7 none ![(29,31),(29,31),(45,47),(7,12)] := splitPiece (transfer piece466 (by decide) (by decide)) (transfer piece467 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece469 : checked node1200 7 none ![(29,31),(29,31),(48,50),(7,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece470 : checked node1202 7 none ![(29,31),(29,31),(48,50),(10,12)] := by decide

private theorem piece471 : checked node1203 7 none ![(29,31),(29,31),(48,50),(7,12)] := splitPiece (transfer piece469 (by decide) (by decide)) (transfer piece470 (by decide) (by decide))

private theorem piece472 : checked node1204 7 none ![(29,31),(29,31),(45,50),(7,12)] := splitPiece (transfer piece468 (by decide) (by decide)) (transfer piece471 (by decide) (by decide))

private theorem piece473 : checked node1205 7 none ![(29,31),(26,31),(45,50),(7,12)] := splitPiece (transfer piece463 (by decide) (by decide)) (transfer piece472 (by decide) (by decide))

private theorem piece474 : checked node1206 7 none ![(25,31),(26,31),(45,50),(7,12)] := splitPiece (transfer piece462 (by decide) (by decide)) (transfer piece473 (by decide) (by decide))

private theorem piece475 : checked node1207 7 none ![(25,31),(26,31),(39,50),(7,12)] := splitPiece (transfer piece461 (by decide) (by decide)) (transfer piece474 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece476 : checked node1189 7 none ![(25,31),(32,37),(39,50),(7,12)] := by decide

private theorem piece477 : checked node1208 7 none ![(25,31),(26,37),(39,50),(7,12)] := splitPiece (transfer piece475 (by decide) (by decide)) (transfer piece476 (by decide) (by decide))

private theorem piece478 : checked node1209 7 none ![(25,31),(26,37),(39,50),(0,12)] := splitPiece (transfer piece446 (by decide) (by decide)) (transfer piece477 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece479 : checked node1152 7 none ![(32,37),(26,37),(39,50),(0,12)] := by decide

private theorem piece480 : checked node1210 7 none ![(25,37),(26,37),(39,50),(0,12)] := splitPiece (transfer piece478 (by decide) (by decide)) (transfer piece479 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece481 : checked node1158 7 none ![(25,37),(38,49),(39,50),(0,12)] := by decide

private theorem piece482 : checked node1211 7 none ![(25,37),(26,49),(39,50),(0,12)] := splitPiece (transfer piece480 (by decide) (by decide)) (transfer piece481 (by decide) (by decide))

private theorem piece483 : checked node1212 7 none ![(25,37),(26,49),(26,50),(0,12)] := splitPiece (transfer piece403 (by decide) (by decide)) (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece484 : checked node1215 7 none ![(38,49),(26,49),(26,50),(0,12)] := by decide

private theorem piece485 : checked node1216 7 none ![(25,49),(26,49),(26,50),(0,12)] := splitPiece (transfer piece483 (by decide) (by decide)) (transfer piece484 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece486 : checked node0 7 none ![(25,31),(26,37),(26,32),(13,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece487 : checked node932 6 (some (0,![(23,29),(23,35),(25,45),(1,31)])) ![(24,24),(19,39),(19,50),(0,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece488 : checked node808 6 (some (0,![(23,29),(23,35),(25,45),(1,31)])) ![(21,31),(24,24),(19,50),(0,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece489 : checked node1234 6 (some (0,![(23,29),(23,35),(25,45),(1,31)])) ![(21,31),(19,39),(24,24),(0,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece490 : checked node2 6 (some (0,![(23,29),(23,35),(25,45),(1,31)])) ![(21,31),(19,39),(19,50),(24,24)] := by decide

private theorem piece491 : checked node1235 7 none ![(25,28),(26,31),(33,38),(13,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece487 (by decide) (by decide)
  · exact transfer piece488 (by decide) (by decide)
  · exact transfer piece489 (by decide) (by decide)
  · exact transfer piece490 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece492 : checked node1241 7 none ![(29,31),(26,28),(33,38),(13,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece493 : checked node0 7 none ![(29,31),(29,31),(33,35),(13,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece494 : checked node1260 7 none ![(29,31),(29,31),(36,38),(13,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece495 : checked node1273 7 none ![(29,31),(29,31),(36,38),(15,16)] := by decide

private theorem piece496 : checked node1274 7 none ![(29,31),(29,31),(36,38),(13,16)] := splitPiece (transfer piece494 (by decide) (by decide)) (transfer piece495 (by decide) (by decide))

private theorem piece497 : checked node1275 7 none ![(29,31),(29,31),(33,38),(13,16)] := splitPiece (transfer piece493 (by decide) (by decide)) (transfer piece496 (by decide) (by decide))

private theorem piece498 : checked node1276 7 none ![(29,31),(26,31),(33,38),(13,16)] := splitPiece (transfer piece492 (by decide) (by decide)) (transfer piece497 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece499 : checked node1290 7 none ![(29,31),(26,28),(33,38),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece500 : checked node0 7 none ![(29,31),(29,31),(33,35),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece501 : checked node1297 7 none ![(29,30),(29,31),(36,38),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece502 : checked node1304 7 none ![(31,31),(29,31),(36,38),(17,19)] := by decide

private theorem piece503 : checked node1305 7 none ![(29,31),(29,31),(36,38),(17,19)] := splitPiece (transfer piece501 (by decide) (by decide)) (transfer piece502 (by decide) (by decide))

private theorem piece504 : checked node1306 7 none ![(29,31),(29,31),(33,38),(17,19)] := splitPiece (transfer piece500 (by decide) (by decide)) (transfer piece503 (by decide) (by decide))

private theorem piece505 : checked node1307 7 none ![(29,31),(26,31),(33,38),(17,19)] := splitPiece (transfer piece499 (by decide) (by decide)) (transfer piece504 (by decide) (by decide))

private theorem piece506 : checked node1308 7 none ![(29,31),(26,31),(33,38),(13,19)] := splitPiece (transfer piece498 (by decide) (by decide)) (transfer piece505 (by decide) (by decide))

private theorem piece507 : checked node1309 7 none ![(25,31),(26,31),(33,38),(13,19)] := splitPiece (transfer piece491 (by decide) (by decide)) (transfer piece506 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece508 : checked node932 6 (some (0,![(23,33),(29,41),(25,45),(1,31)])) ![(24,24),(25,45),(19,50),(0,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece509 : checked node1332 6 (some (0,![(23,33),(29,41),(25,45),(1,31)])) ![(21,35),(25,45),(24,24),(0,43)] := by decide

set_option maxHeartbeats 0 in
private theorem piece510 : checked node2 6 (some (0,![(23,33),(29,41),(25,45),(1,31)])) ![(21,35),(25,45),(19,50),(24,24)] := by decide

private theorem piece511 : checked node1333 7 none ![(25,31),(32,37),(33,38),(13,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece508 (by decide) (by decide)
  · trivial
  · exact transfer piece509 (by decide) (by decide)
  · exact transfer piece510 (by decide) (by decide)

private theorem piece512 : checked node1334 7 none ![(25,31),(26,37),(33,38),(13,19)] := splitPiece (transfer piece507 (by decide) (by decide)) (transfer piece511 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece513 : checked node1336 7 none ![(25,28),(26,31),(33,38),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece514 : checked node1242 7 none ![(29,31),(26,28),(33,38),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece515 : checked node0 7 none ![(29,31),(29,31),(33,35),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece516 : checked node1347 7 none ![(29,30),(29,31),(36,38),(20,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece517 : checked node1357 7 none ![(31,31),(29,31),(36,38),(20,22)] := by decide

private theorem piece518 : checked node1358 7 none ![(29,31),(29,31),(36,38),(20,22)] := splitPiece (transfer piece516 (by decide) (by decide)) (transfer piece517 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece519 : checked node1361 7 none ![(29,31),(29,31),(36,38),(23,25)] := by decide

private theorem piece520 : checked node1362 7 none ![(29,31),(29,31),(36,38),(20,25)] := splitPiece (transfer piece518 (by decide) (by decide)) (transfer piece519 (by decide) (by decide))

private theorem piece521 : checked node1363 7 none ![(29,31),(29,31),(33,38),(20,25)] := splitPiece (transfer piece515 (by decide) (by decide)) (transfer piece520 (by decide) (by decide))

private theorem piece522 : checked node1364 7 none ![(29,31),(26,31),(33,38),(20,25)] := splitPiece (transfer piece514 (by decide) (by decide)) (transfer piece521 (by decide) (by decide))

private theorem piece523 : checked node1365 7 none ![(25,31),(26,31),(33,38),(20,25)] := splitPiece (transfer piece513 (by decide) (by decide)) (transfer piece522 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece524 : checked node1366 7 none ![(25,31),(32,37),(33,38),(20,25)] := by decide

private theorem piece525 : checked node1367 7 none ![(25,31),(26,37),(33,38),(20,25)] := splitPiece (transfer piece523 (by decide) (by decide)) (transfer piece524 (by decide) (by decide))

private theorem piece526 : checked node1368 7 none ![(25,31),(26,37),(33,38),(13,25)] := splitPiece (transfer piece512 (by decide) (by decide)) (transfer piece525 (by decide) (by decide))

private theorem piece527 : checked node1369 7 none ![(25,31),(26,37),(26,38),(13,25)] := splitPiece (transfer piece486 (by decide) (by decide)) (transfer piece526 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece528 : checked node1372 7 none ![(32,37),(26,37),(26,38),(13,25)] := by decide

private theorem piece529 : checked node1373 7 none ![(25,37),(26,37),(26,38),(13,25)] := splitPiece (transfer piece527 (by decide) (by decide)) (transfer piece528 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece530 : checked node1374 7 none ![(25,37),(38,49),(26,38),(13,25)] := by decide

private theorem piece531 : checked node1375 7 none ![(25,37),(26,49),(26,38),(13,25)] := splitPiece (transfer piece529 (by decide) (by decide)) (transfer piece530 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece532 : checked node1160 7 none ![(25,28),(26,31),(39,44),(13,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece533 : checked node1241 7 none ![(29,31),(26,28),(39,44),(13,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece534 : checked node1380 7 none ![(29,31),(29,31),(39,41),(13,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece535 : checked node1380 7 none ![(29,31),(29,31),(42,44),(13,16)] := by decide

private theorem piece536 : checked node1381 7 none ![(29,31),(29,31),(39,44),(13,16)] := splitPiece (transfer piece534 (by decide) (by decide)) (transfer piece535 (by decide) (by decide))

private theorem piece537 : checked node1382 7 none ![(29,31),(26,31),(39,44),(13,16)] := splitPiece (transfer piece533 (by decide) (by decide)) (transfer piece536 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece538 : checked node1290 7 none ![(29,31),(26,28),(39,44),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece539 : checked node1383 7 none ![(29,31),(29,31),(39,41),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece540 : checked node1383 7 none ![(29,31),(29,31),(42,44),(17,19)] := by decide

private theorem piece541 : checked node1384 7 none ![(29,31),(29,31),(39,44),(17,19)] := splitPiece (transfer piece539 (by decide) (by decide)) (transfer piece540 (by decide) (by decide))

private theorem piece542 : checked node1385 7 none ![(29,31),(26,31),(39,44),(17,19)] := splitPiece (transfer piece538 (by decide) (by decide)) (transfer piece541 (by decide) (by decide))

private theorem piece543 : checked node1386 7 none ![(29,31),(26,31),(39,44),(13,19)] := splitPiece (transfer piece537 (by decide) (by decide)) (transfer piece542 (by decide) (by decide))

private theorem piece544 : checked node1387 7 none ![(25,31),(26,31),(39,44),(13,19)] := splitPiece (transfer piece532 (by decide) (by decide)) (transfer piece543 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece545 : checked node1160 7 none ![(25,28),(26,31),(45,50),(13,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece546 : checked node1241 7 none ![(29,31),(26,28),(45,50),(13,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece547 : checked node1380 7 none ![(29,31),(29,31),(45,47),(13,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece548 : checked node1392 7 none ![(29,31),(29,31),(48,50),(13,16)] := by decide

private theorem piece549 : checked node1393 7 none ![(29,31),(29,31),(45,50),(13,16)] := splitPiece (transfer piece547 (by decide) (by decide)) (transfer piece548 (by decide) (by decide))

private theorem piece550 : checked node1394 7 none ![(29,31),(26,31),(45,50),(13,16)] := splitPiece (transfer piece546 (by decide) (by decide)) (transfer piece549 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece551 : checked node1290 7 none ![(29,31),(26,28),(45,50),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece552 : checked node1383 7 none ![(29,31),(29,31),(45,47),(17,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece553 : checked node1396 7 none ![(29,31),(29,31),(48,50),(17,19)] := by decide

private theorem piece554 : checked node1397 7 none ![(29,31),(29,31),(45,50),(17,19)] := splitPiece (transfer piece552 (by decide) (by decide)) (transfer piece553 (by decide) (by decide))

private theorem piece555 : checked node1398 7 none ![(29,31),(26,31),(45,50),(17,19)] := splitPiece (transfer piece551 (by decide) (by decide)) (transfer piece554 (by decide) (by decide))

private theorem piece556 : checked node1399 7 none ![(29,31),(26,31),(45,50),(13,19)] := splitPiece (transfer piece550 (by decide) (by decide)) (transfer piece555 (by decide) (by decide))

private theorem piece557 : checked node1400 7 none ![(25,31),(26,31),(45,50),(13,19)] := splitPiece (transfer piece545 (by decide) (by decide)) (transfer piece556 (by decide) (by decide))

private theorem piece558 : checked node1401 7 none ![(25,31),(26,31),(39,50),(13,19)] := splitPiece (transfer piece544 (by decide) (by decide)) (transfer piece557 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece559 : checked node1189 7 none ![(25,31),(32,37),(39,50),(13,19)] := by decide

private theorem piece560 : checked node1402 7 none ![(25,31),(26,37),(39,50),(13,19)] := splitPiece (transfer piece558 (by decide) (by decide)) (transfer piece559 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece561 : checked node1160 7 none ![(25,28),(26,31),(39,44),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece562 : checked node1242 7 none ![(29,31),(26,28),(39,44),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece563 : checked node1405 7 none ![(29,31),(29,31),(39,41),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece564 : checked node1405 7 none ![(29,31),(29,31),(42,44),(20,25)] := by decide

private theorem piece565 : checked node1406 7 none ![(29,31),(29,31),(39,44),(20,25)] := splitPiece (transfer piece563 (by decide) (by decide)) (transfer piece564 (by decide) (by decide))

private theorem piece566 : checked node1407 7 none ![(29,31),(26,31),(39,44),(20,25)] := splitPiece (transfer piece562 (by decide) (by decide)) (transfer piece565 (by decide) (by decide))

private theorem piece567 : checked node1408 7 none ![(25,31),(26,31),(39,44),(20,25)] := splitPiece (transfer piece561 (by decide) (by decide)) (transfer piece566 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece568 : checked node1160 7 none ![(25,28),(26,31),(45,50),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece569 : checked node1242 7 none ![(29,31),(26,28),(45,50),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece570 : checked node1405 7 none ![(29,31),(29,31),(45,47),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece571 : checked node1413 7 none ![(29,31),(29,31),(48,50),(20,25)] := by decide

private theorem piece572 : checked node1414 7 none ![(29,31),(29,31),(45,50),(20,25)] := splitPiece (transfer piece570 (by decide) (by decide)) (transfer piece571 (by decide) (by decide))

private theorem piece573 : checked node1415 7 none ![(29,31),(26,31),(45,50),(20,25)] := splitPiece (transfer piece569 (by decide) (by decide)) (transfer piece572 (by decide) (by decide))

private theorem piece574 : checked node1416 7 none ![(25,31),(26,31),(45,50),(20,25)] := splitPiece (transfer piece568 (by decide) (by decide)) (transfer piece573 (by decide) (by decide))

private theorem piece575 : checked node1417 7 none ![(25,31),(26,31),(39,50),(20,25)] := splitPiece (transfer piece567 (by decide) (by decide)) (transfer piece574 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece576 : checked node1189 7 none ![(25,31),(32,37),(39,50),(20,25)] := by decide

private theorem piece577 : checked node1418 7 none ![(25,31),(26,37),(39,50),(20,25)] := splitPiece (transfer piece575 (by decide) (by decide)) (transfer piece576 (by decide) (by decide))

private theorem piece578 : checked node1419 7 none ![(25,31),(26,37),(39,50),(13,25)] := splitPiece (transfer piece560 (by decide) (by decide)) (transfer piece577 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece579 : checked node1372 7 none ![(32,37),(26,37),(39,50),(13,25)] := by decide

private theorem piece580 : checked node1420 7 none ![(25,37),(26,37),(39,50),(13,25)] := splitPiece (transfer piece578 (by decide) (by decide)) (transfer piece579 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece581 : checked node1374 7 none ![(25,37),(38,49),(39,50),(13,25)] := by decide

private theorem piece582 : checked node1421 7 none ![(25,37),(26,49),(39,50),(13,25)] := splitPiece (transfer piece580 (by decide) (by decide)) (transfer piece581 (by decide) (by decide))

private theorem piece583 : checked node1422 7 none ![(25,37),(26,49),(26,50),(13,25)] := splitPiece (transfer piece531 (by decide) (by decide)) (transfer piece582 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece584 : checked node1423 7 none ![(38,49),(26,49),(26,50),(13,25)] := by decide

private theorem piece585 : checked node1424 7 none ![(25,49),(26,49),(26,50),(13,25)] := splitPiece (transfer piece583 (by decide) (by decide)) (transfer piece584 (by decide) (by decide))

private theorem piece586 : checked node1425 7 none ![(25,49),(26,49),(26,50),(0,25)] := splitPiece (transfer piece485 (by decide) (by decide)) (transfer piece585 (by decide) (by decide))

private theorem piece587 : checked node1426 7 none ![(25,49),(1,49),(26,50),(0,25)] := splitPiece (transfer piece362 (by decide) (by decide)) (transfer piece586 (by decide) (by decide))

private theorem piece588 : checked node1427 7 none ![(25,49),(1,49),(1,50),(0,25)] := splitPiece (transfer piece361 (by decide) (by decide)) (transfer piece587 (by decide) (by decide))

private theorem piece589 : checked node1428 7 none ![(0,49),(1,49),(1,50),(0,25)] := splitPiece (transfer piece360 (by decide) (by decide)) (transfer piece588 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece590 : checked node1436 6 (some (0,![(0,25),(1,49),(1,33),(15,50)])) ![(12,12),(1,49),(1,39),(3,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece591 : checked node7 5 (some (0,![(0,29),(9,15),(1,47),(0,50)])) ![(4,4),(5,19),(1,50),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece592 : checked node11 5 (some (0,![(0,29),(9,15),(1,47),(0,50)])) ![(0,31),(5,19),(4,4),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece593 : checked node165 5 none ![(0,31),(5,19),(1,25),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece594 : checked node14 5 none ![(0,15),(5,19),(26,50),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece595 : checked node0 4 none ![(13,35),(1,27),(36,36),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece596 : checked node1448 4 none ![(13,35),(1,14),(36,36),(14,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece597 : checked node1457 4 none ![(13,35),(15,27),(36,36),(14,27)] := by decide

private theorem piece598 : checked node1458 4 none ![(13,35),(1,27),(36,36),(14,27)] := splitPiece (transfer piece596 (by decide) (by decide)) (transfer piece597 (by decide) (by decide))

private theorem piece599 : checked node1459 4 none ![(13,35),(1,27),(36,36),(0,27)] := splitPiece (transfer piece595 (by decide) (by decide)) (transfer piece598 (by decide) (by decide))

private theorem piece600 : checked node1460 4 (some (0,![(15,33),(1,23),(19,50),(0,15)])) ![(13,35),(1,27),(36,36),(0,27)] := endPiece (transfer piece599 (by decide) (by decide))

private theorem piece601 : checked node1461 5 none ![(16,31),(5,19),(26,50),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece600 (by decide) (by decide)
  · trivial

private theorem piece602 : checked node1462 5 none ![(0,31),(5,19),(26,50),(4,4)] := splitPiece (transfer piece594 (by decide) (by decide)) (transfer piece601 (by decide) (by decide))

private theorem piece603 : checked node1463 5 none ![(0,31),(5,19),(1,50),(4,4)] := splitPiece (transfer piece593 (by decide) (by decide)) (transfer piece602 (by decide) (by decide))

private theorem piece604 : checked node1464 5 (some (0,![(0,29),(9,15),(1,47),(0,50)])) ![(0,31),(5,19),(1,50),(4,4)] := endPiece (transfer piece603 (by decide) (by decide))

private theorem piece605 : checked node1465 6 none ![(0,27),(12,12),(1,39),(3,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece591 (by decide) (by decide)
  · trivial
  · exact transfer piece592 (by decide) (by decide)
  · exact transfer piece604 (by decide) (by decide)

private theorem piece606 : checked node1466 6 (some (0,![(0,25),(1,49),(1,33),(15,50)])) ![(0,27),(12,12),(1,39),(3,50)] := endPiece (transfer piece605 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece607 : checked node9 5 (some (0,![(0,29),(1,49),(5,19),(0,50)])) ![(26,26),(1,49),(1,25),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece608 : checked node0 5 none ![(0,31),(26,26),(1,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece609 : checked node139 5 none ![(0,15),(26,26),(1,13),(26,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece610 : checked node1467 5 none ![(0,15),(26,26),(14,25),(26,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece611 : checked node1468 5 none ![(0,15),(26,26),(14,25),(39,50)] := by decide

private theorem piece612 : checked node1469 5 none ![(0,15),(26,26),(14,25),(26,50)] := splitPiece (transfer piece610 (by decide) (by decide)) (transfer piece611 (by decide) (by decide))

private theorem piece613 : checked node1470 5 none ![(0,15),(26,26),(1,25),(26,50)] := splitPiece (transfer piece609 (by decide) (by decide)) (transfer piece612 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece614 : checked node1 5 none ![(16,31),(26,26),(1,25),(26,50)] := by decide

private theorem piece615 : checked node1471 5 none ![(0,31),(26,26),(1,25),(26,50)] := splitPiece (transfer piece613 (by decide) (by decide)) (transfer piece614 (by decide) (by decide))

private theorem piece616 : checked node1472 5 none ![(0,31),(26,26),(1,25),(0,50)] := splitPiece (transfer piece608 (by decide) (by decide)) (transfer piece615 (by decide) (by decide))

private theorem piece617 : checked node1473 5 (some (0,![(0,29),(1,49),(5,19),(0,50)])) ![(0,31),(26,26),(1,25),(0,50)] := endPiece (transfer piece616 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece618 : checked node3 5 (some (0,![(0,29),(1,49),(5,19),(0,50)])) ![(0,31),(1,49),(1,25),(26,26)] := by decide

private theorem piece619 : checked node1474 6 none ![(0,27),(1,49),(12,12),(3,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece607 (by decide) (by decide)
  · exact transfer piece617 (by decide) (by decide)
  · trivial
  · exact transfer piece618 (by decide) (by decide)

private theorem piece620 : checked node1475 6 (some (0,![(0,25),(1,49),(1,33),(15,50)])) ![(0,27),(1,49),(12,12),(3,50)] := endPiece (transfer piece619 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece621 : checked node13 6 (some (0,![(0,25),(1,49),(1,33),(15,50)])) ![(0,27),(1,49),(1,39),(12,12)] := by decide

private theorem piece622 : checked node1476 7 none ![(0,24),(1,49),(1,25),(26,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece590 (by decide) (by decide)
  · exact transfer piece606 (by decide) (by decide)
  · exact transfer piece620 (by decide) (by decide)
  · exact transfer piece621 (by decide) (by decide)

private theorem piece623 : checked node163 6 none ![(0,27),(1,33),(36,36),(3,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece45 (by decide) (by decide)

private theorem piece624 : checked node164 6 (some (0,![(0,25),(1,29),(19,50),(15,50)])) ![(0,27),(1,33),(36,36),(3,50)] := endPiece (transfer piece623 (by decide) (by decide))

private theorem piece625 : checked node280 6 (some (0,![(0,25),(1,29),(19,50),(15,50)])) ![(0,27),(1,33),(13,50),(36,36)] := endPiece (transfer piece94 (by decide) (by decide))

private theorem piece626 : checked node281 7 none ![(0,24),(1,25),(26,50),(26,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece624 (by decide) (by decide)
  · exact transfer piece625 (by decide) (by decide)

private theorem piece627 : checked node805 6 none ![(0,0),(19,49),(13,50),(3,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece132 (by decide) (by decide)
  · exact transfer piece266 (by decide) (by decide)

private theorem piece628 : checked node806 6 (some (0,![(0,25),(23,49),(19,50),(15,50)])) ![(0,0),(19,49),(13,50),(3,50)] := endPiece (transfer piece627 (by decide) (by decide))

private theorem piece629 : checked node1477 7 none ![(0,24),(26,49),(26,50),(26,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece628 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

private theorem piece630 : checked node1478 7 none ![(0,24),(1,49),(26,50),(26,50)] := splitPiece (transfer piece626 (by decide) (by decide)) (transfer piece629 (by decide) (by decide))

private theorem piece631 : checked node1479 7 none ![(0,24),(1,49),(1,50),(26,50)] := splitPiece (transfer piece622 (by decide) (by decide)) (transfer piece630 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece632 : checked node1 7 none ![(25,49),(1,49),(1,50),(26,50)] := by decide

private theorem piece633 : checked node1480 7 none ![(0,49),(1,49),(1,50),(26,50)] := splitPiece (transfer piece631 (by decide) (by decide)) (transfer piece632 (by decide) (by decide))

private theorem piece634 : checked node1481 7 none ![(0,49),(1,49),(1,50),(0,50)] := splitPiece (transfer piece589 (by decide) (by decide)) (transfer piece633 (by decide) (by decide))

private theorem dead : checked node1481 7 none (cap) := transfer piece634 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![4,8,14,24] : Fin 4 → ℝ) i) : 2*L ≤ 50*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<25) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node1481 7 dead T (h.shift n0)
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
    U<(25/4:ℝ)*a ∨ U<(25/8:ℝ)*b ∨ U<(25/14:ℝ)*c ∨ U<(25/24:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/50) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossMetric25

end Patrolling
