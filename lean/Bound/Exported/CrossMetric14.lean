import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace CrossMetric14

private def cap : CenteredBox 4 := ![(0,27),(1,27),(1,28),(0,28)]

def pos (i : Fin 1) (j : Fin 15) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,4,8,14]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28,28,28,28,28],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28,28,28,28,28,28,28,28,28,28,28]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[1,2,4,7]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 29) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28],
    #[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,28,28,28,28,28,28,28,28]][i.val]! : Array ℕ)[j.val]!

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

private def node14 : MidTree 4 := .ask 7 ![node3, .empty, .empty, node9]

private def node15 : MidTree 4 := .endState node14

private def node16 : MidTree 4 := .midState node0

private def node17 : MidTree 4 := .ask 8 ![node6, .empty, node16, .empty]

private def node18 : MidTree 4 := .endState node17

private def node19 : MidTree 4 := .ask 1 ![node13, .empty, node15, node18]

private def node20 : MidTree 4 := .endState node19

private def node21 : MidTree 4 := .midState node2

private def node22 : MidTree 4 := .ask 1 ![node3, .empty, .empty, node9]

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, .empty]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node27 : MidTree 4 := .split 2 11 node2 node2

private def node28 : MidTree 4 := .split 1 14 node27 node27

private def node29 : MidTree 4 := .split 3 11 node26 node28

private def node30 : MidTree 4 := .split 2 17 node2 node2

private def node31 : MidTree 4 := .split 1 14 node30 node30

private def node32 : MidTree 4 := .split 3 11 node0 node31

private def node33 : MidTree 4 := .split 2 14 node29 node32

private def node34 : MidTree 4 := .split 3 16 node33 node1

private def node35 : MidTree 4 := .midState node34

private def node36 : MidTree 4 := .ask 2 ![node35, .empty, .empty, node16]

private def node37 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, .empty]

private def node38 : MidTree 4 := .split 0 2 node37 node1

private def node39 : MidTree 4 := .split 3 22 node38 node38

private def node40 : MidTree 4 := .split 1 14 node39 node39

private def node41 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node42 : MidTree 4 := .split 3 22 node38 node41

private def node43 : MidTree 4 := .split 1 14 node39 node42

private def node44 : MidTree 4 := .split 2 17 node40 node43

private def node45 : MidTree 4 := .midState node44

private def node46 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node45]

private def node47 : MidTree 4 := .split 2 15 node36 node46

private def node48 : MidTree 4 := .split 3 14 node0 node47

private def node49 : MidTree 4 := .split 0 3 node48 node2

private def node50 : MidTree 4 := .split 3 10 node26 node49

private def node51 : MidTree 4 := .midState node50

private def node52 : MidTree 4 := .split 2 16 node25 node51

private def node53 : MidTree 4 := .split 2 13 node2 node2

private def node54 : MidTree 4 := .split 0 10 node53 node53

private def node55 : MidTree 4 := .split 3 10 node26 node54

private def node56 : MidTree 4 := .midState node55

private def node57 : MidTree 4 := .split 0 6 node52 node56

private def node58 : MidTree 4 := .split 2 11 node25 node57

private def node59 : MidTree 4 := .split 0 16 node2 node2

private def node60 : MidTree 4 := .split 2 5 node59 node59

private def node61 : MidTree 4 := .split 3 10 node24 node60

private def node62 : MidTree 4 := .split 0 24 node2 node2

private def node63 : MidTree 4 := .split 2 5 node62 node62

private def node64 : MidTree 4 := .split 3 10 node0 node63

private def node65 : MidTree 4 := .split 0 20 node61 node64

private def node66 : MidTree 4 := .split 0 16 node53 node53

private def node67 : MidTree 4 := .split 3 10 node26 node66

private def node68 : MidTree 4 := .split 2 13 node62 node62

private def node69 : MidTree 4 := .split 3 10 node0 node68

private def node70 : MidTree 4 := .split 0 20 node67 node69

private def node71 : MidTree 4 := .split 2 9 node65 node70

private def node72 : MidTree 4 := .midState node71

private def node73 : MidTree 4 := .split 0 13 node58 node72

private def node74 : MidTree 4 := .ask 5 ![node21, .empty, node23, node73]

private def node75 : MidTree 4 := .endState node74

private def node76 : MidTree 4 := .ask 7 ![node3, node75, .empty, node9]

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .ask 7 ![.empty, .empty, node3, node4]

private def node79 : MidTree 4 := .endState node78

private def node80 : MidTree 4 := .ask 9 ![.empty, node79, node3, node4]

private def node81 : MidTree 4 := .endState node80

private def node82 : MidTree 4 := .ask 5 ![.empty, .empty, node23, node9]

private def node83 : MidTree 4 := .midState node82

private def node84 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node16]

private def node85 : MidTree 4 := .split 0 1 node37 node1

private def node86 : MidTree 4 := .split 2 15 node85 node85

private def node87 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node88 : MidTree 4 := .split 2 15 node85 node87

private def node89 : MidTree 4 := .split 3 22 node86 node88

private def node90 : MidTree 4 := .split 1 16 node89 node89

private def node91 : MidTree 4 := .split 3 22 node85 node87

private def node92 : MidTree 4 := .split 1 16 node91 node91

private def node93 : MidTree 4 := .split 2 17 node90 node92

private def node94 : MidTree 4 := .midState node93

private def node95 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node94]

private def node96 : MidTree 4 := .split 2 15 node84 node95

private def node97 : MidTree 4 := .split 0 2 node96 node1

private def node98 : MidTree 4 := .split 3 14 node0 node97

private def node99 : MidTree 4 := .split 3 10 node26 node98

private def node100 : MidTree 4 := .midState node99

private def node101 : MidTree 4 := .split 2 16 node25 node100

private def node102 : MidTree 4 := .split 2 11 node25 node101

private def node103 : MidTree 4 := .ask 5 ![.empty, .empty, node23, node102]

private def node104 : MidTree 4 := .split 2 16 node85 node85

private def node105 : MidTree 4 := .split 2 16 node85 node87

private def node106 : MidTree 4 := .split 1 12 node104 node105

private def node107 : MidTree 4 := .split 0 3 node106 node1

private def node108 : MidTree 4 := .split 2 24 node85 node85

private def node109 : MidTree 4 := .split 1 12 node108 node87

private def node110 : MidTree 4 := .split 0 3 node109 node1

private def node111 : MidTree 4 := .split 2 20 node107 node110

private def node112 : MidTree 4 := .split 1 20 node85 node85

private def node113 : MidTree 4 := .split 2 16 node112 node87

private def node114 : MidTree 4 := .split 0 3 node113 node1

private def node115 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node116 : MidTree 4 := .split 2 20 node114 node115

private def node117 : MidTree 4 := .split 1 16 node111 node116

private def node118 : MidTree 4 := .endState node117

private def node119 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node118]

private def node120 : MidTree 4 := .endState node119

private def node121 : MidTree 4 := .midState node26

private def node122 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node121]

private def node123 : MidTree 4 := .split 2 12 node22 node122

private def node124 : MidTree 4 := .split 1 16 node123 node123

private def node125 : MidTree 4 := .split 2 12 node2 node2

private def node126 : MidTree 4 := .split 1 16 node125 node125

private def node127 : MidTree 4 := .split 0 1 node124 node126

private def node128 : MidTree 4 := .split 2 13 node127 node84

private def node129 : MidTree 4 := .split 2 4 node2 node2

private def node130 : MidTree 4 := .split 1 12 node129 node129

private def node131 : MidTree 4 := .split 1 12 node2 node2

private def node132 : MidTree 4 := .split 2 5 node130 node131

private def node133 : MidTree 4 := .split 2 5 node129 node2

private def node134 : MidTree 4 := .split 1 13 node132 node133

private def node135 : MidTree 4 := .split 3 12 node26 node134

private def node136 : MidTree 4 := .split 2 9 node131 node131

private def node137 : MidTree 4 := .split 2 9 node2 node2

private def node138 : MidTree 4 := .split 1 13 node136 node137

private def node139 : MidTree 4 := .split 3 12 node26 node138

private def node140 : MidTree 4 := .split 2 7 node135 node139

private def node141 : MidTree 4 := .split 1 17 node129 node129

private def node142 : MidTree 4 := .split 1 17 node2 node2

private def node143 : MidTree 4 := .split 2 5 node141 node142

private def node144 : MidTree 4 := .split 3 12 node26 node143

private def node145 : MidTree 4 := .split 1 17 node137 node137

private def node146 : MidTree 4 := .split 3 12 node26 node145

private def node147 : MidTree 4 := .split 2 7 node144 node146

private def node148 : MidTree 4 := .split 1 15 node140 node147

private def node149 : MidTree 4 := .split 3 9 node24 node148

private def node150 : MidTree 4 := .split 2 13 node131 node131

private def node151 : MidTree 4 := .split 1 13 node150 node53

private def node152 : MidTree 4 := .split 3 12 node26 node151

private def node153 : MidTree 4 := .split 2 17 node131 node131

private def node154 : MidTree 4 := .split 1 13 node153 node30

private def node155 : MidTree 4 := .split 3 12 node0 node154

private def node156 : MidTree 4 := .split 2 15 node152 node155

private def node157 : MidTree 4 := .split 1 17 node53 node53

private def node158 : MidTree 4 := .split 3 12 node26 node157

private def node159 : MidTree 4 := .split 1 17 node30 node30

private def node160 : MidTree 4 := .split 3 12 node0 node159

private def node161 : MidTree 4 := .split 2 15 node158 node160

private def node162 : MidTree 4 := .split 1 15 node156 node161

private def node163 : MidTree 4 := .split 3 9 node0 node162

private def node164 : MidTree 4 := .split 2 11 node149 node163

private def node165 : MidTree 4 := .split 3 15 node164 node1

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .ask 1 ![node166, .empty, .empty, .empty]

private def node168 : MidTree 4 := .split 2 12 node167 node122

private def node169 : MidTree 4 := .split 1 14 node129 node129

private def node170 : MidTree 4 := .split 1 14 node2 node2

private def node171 : MidTree 4 := .split 2 5 node169 node170

private def node172 : MidTree 4 := .split 1 15 node171 node133

private def node173 : MidTree 4 := .split 3 12 node26 node172

private def node174 : MidTree 4 := .split 2 9 node170 node170

private def node175 : MidTree 4 := .split 1 15 node174 node137

private def node176 : MidTree 4 := .split 3 12 node26 node175

private def node177 : MidTree 4 := .split 2 7 node173 node176

private def node178 : MidTree 4 := .split 1 19 node129 node129

private def node179 : MidTree 4 := .split 1 19 node2 node2

private def node180 : MidTree 4 := .split 2 5 node178 node179

private def node181 : MidTree 4 := .split 3 12 node26 node180

private def node182 : MidTree 4 := .split 1 19 node137 node137

private def node183 : MidTree 4 := .split 3 12 node26 node182

private def node184 : MidTree 4 := .split 2 7 node181 node183

private def node185 : MidTree 4 := .split 1 17 node177 node184

private def node186 : MidTree 4 := .split 3 9 node26 node185

private def node187 : MidTree 4 := .split 2 13 node170 node170

private def node188 : MidTree 4 := .split 1 15 node187 node53

private def node189 : MidTree 4 := .split 3 12 node26 node188

private def node190 : MidTree 4 := .split 2 17 node170 node170

private def node191 : MidTree 4 := .split 1 15 node190 node30

private def node192 : MidTree 4 := .split 3 12 node0 node191

private def node193 : MidTree 4 := .split 2 15 node189 node192

private def node194 : MidTree 4 := .split 1 19 node53 node53

private def node195 : MidTree 4 := .split 3 12 node26 node194

private def node196 : MidTree 4 := .split 1 19 node30 node30

private def node197 : MidTree 4 := .split 3 12 node0 node196

private def node198 : MidTree 4 := .split 2 15 node195 node197

private def node199 : MidTree 4 := .split 1 17 node193 node198

private def node200 : MidTree 4 := .split 3 9 node0 node199

private def node201 : MidTree 4 := .split 2 11 node186 node200

private def node202 : MidTree 4 := .split 3 15 node201 node1

private def node203 : MidTree 4 := .endState node202

private def node204 : MidTree 4 := .ask 1 ![node203, .empty, .empty, .empty]

private def node205 : MidTree 4 := .split 2 12 node204 node122

private def node206 : MidTree 4 := .split 1 16 node168 node205

private def node207 : MidTree 4 := .split 0 1 node206 node1

private def node208 : MidTree 4 := .split 2 13 node207 node84

private def node209 : MidTree 4 := .split 3 15 node128 node208

private def node210 : MidTree 4 := .split 0 4 node126 node126

private def node211 : MidTree 4 := .split 1 16 node2 node2

private def node212 : MidTree 4 := .split 0 4 node211 node211

private def node213 : MidTree 4 := .split 2 13 node210 node212

private def node214 : MidTree 4 := .split 3 15 node213 node1

private def node215 : MidTree 4 := .split 0 2 node209 node214

private def node216 : MidTree 4 := .split 3 13 node0 node1

private def node217 : MidTree 4 := .split 2 7 node216 node216

private def node218 : MidTree 4 := .split 1 15 node217 node217

private def node219 : MidTree 4 := .split 3 10 node24 node218

private def node220 : MidTree 4 := .split 2 15 node216 node216

private def node221 : MidTree 4 := .split 1 15 node220 node220

private def node222 : MidTree 4 := .split 3 10 node0 node221

private def node223 : MidTree 4 := .split 2 11 node219 node222

private def node224 : MidTree 4 := .split 3 16 node223 node1

private def node225 : MidTree 4 := .endState node224

private def node226 : MidTree 4 := .ask 1 ![node225, .empty, .empty, .empty]

private def node227 : MidTree 4 := .split 2 12 node226 node37

private def node228 : MidTree 4 := .split 1 17 node217 node217

private def node229 : MidTree 4 := .split 3 10 node26 node228

private def node230 : MidTree 4 := .split 1 17 node220 node220

private def node231 : MidTree 4 := .split 3 10 node0 node230

private def node232 : MidTree 4 := .split 2 11 node229 node231

private def node233 : MidTree 4 := .split 3 16 node232 node1

private def node234 : MidTree 4 := .endState node233

private def node235 : MidTree 4 := .ask 1 ![node234, .empty, .empty, .empty]

private def node236 : MidTree 4 := .split 2 12 node235 node37

private def node237 : MidTree 4 := .split 1 16 node227 node236

private def node238 : MidTree 4 := .split 0 1 node237 node1

private def node239 : MidTree 4 := .split 2 11 node216 node216

private def node240 : MidTree 4 := .split 3 18 node239 node1

private def node241 : MidTree 4 := .endState node240

private def node242 : MidTree 4 := .ask 1 ![node241, .empty, .empty, .empty]

private def node243 : MidTree 4 := .split 2 12 node242 node37

private def node244 : MidTree 4 := .split 1 16 node243 node243

private def node245 : MidTree 4 := .split 0 1 node244 node1

private def node246 : MidTree 4 := .split 3 21 node238 node245

private def node247 : MidTree 4 := .split 2 13 node246 node37

private def node248 : MidTree 4 := .split 0 2 node247 node1

private def node249 : MidTree 4 := .split 3 18 node215 node248

private def node250 : MidTree 4 := .midState node249

private def node251 : MidTree 4 := .split 1 16 node38 node38

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .split 2 12 node250 node252

private def node254 : MidTree 4 := .split 2 23 node251 node251

private def node255 : MidTree 4 := .endState node254

private def node256 : MidTree 4 := .split 2 17 node253 node255

private def node257 : MidTree 4 := .ask 10 ![.empty, .empty, node120, node256]

private def node258 : MidTree 4 := .split 2 14 node103 node257

private def node259 : MidTree 4 := .endState node258

private def node260 : MidTree 4 := .ask 8 ![.empty, node259, node16, .empty]

private def node261 : MidTree 4 := .endState node260

private def node262 : MidTree 4 := .ask 1 ![.empty, .empty, node83, node261]

private def node263 : MidTree 4 := .endState node262

private def node264 : MidTree 4 := .ask 10 ![.empty, .empty, node3, node4]

private def node265 : MidTree 4 := .endState node264

private def node266 : MidTree 4 := .endState node216

private def node267 : MidTree 4 := .ask 8 ![.empty, node265, node266, node4]

private def node268 : MidTree 4 := .endState node267

private def node269 : MidTree 4 := .split 1 11 node38 node38

private def node270 : MidTree 4 := .split 2 18 node269 node269

private def node271 : MidTree 4 := .split 0 4 node270 node1

private def node272 : MidTree 4 := .split 1 11 node38 node87

private def node273 : MidTree 4 := .split 2 18 node272 node272

private def node274 : MidTree 4 := .split 0 4 node273 node1

private def node275 : MidTree 4 := .split 3 23 node271 node274

private def node276 : MidTree 4 := .split 2 18 node38 node38

private def node277 : MidTree 4 := .split 0 4 node276 node1

private def node278 : MidTree 4 := .split 0 4 node87 node1

private def node279 : MidTree 4 := .split 3 23 node277 node278

private def node280 : MidTree 4 := .split 1 14 node275 node279

private def node281 : MidTree 4 := .split 0 8 node280 node1

private def node282 : MidTree 4 := .midState node281

private def node283 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node282]

private def node284 : MidTree 4 := .endState node283

private def node285 : MidTree 4 := .split 1 14 node123 node123

private def node286 : MidTree 4 := .split 0 1 node285 node1

private def node287 : MidTree 4 := .split 2 13 node286 node84

private def node288 : MidTree 4 := .split 0 2 node287 node1

private def node289 : MidTree 4 := .split 3 13 node0 node288

private def node290 : MidTree 4 := .split 0 4 node289 node216

private def node291 : MidTree 4 := .split 1 10 node129 node129

private def node292 : MidTree 4 := .split 1 10 node2 node2

private def node293 : MidTree 4 := .split 2 5 node291 node292

private def node294 : MidTree 4 := .split 1 11 node293 node133

private def node295 : MidTree 4 := .split 3 12 node26 node294

private def node296 : MidTree 4 := .split 2 9 node292 node292

private def node297 : MidTree 4 := .split 1 11 node296 node137

private def node298 : MidTree 4 := .split 3 12 node26 node297

private def node299 : MidTree 4 := .split 2 7 node295 node298

private def node300 : MidTree 4 := .split 1 15 node129 node129

private def node301 : MidTree 4 := .split 1 15 node2 node2

private def node302 : MidTree 4 := .split 2 5 node300 node301

private def node303 : MidTree 4 := .split 3 12 node26 node302

private def node304 : MidTree 4 := .split 1 15 node137 node137

private def node305 : MidTree 4 := .split 3 12 node26 node304

private def node306 : MidTree 4 := .split 2 7 node303 node305

private def node307 : MidTree 4 := .split 1 13 node299 node306

private def node308 : MidTree 4 := .split 3 9 node24 node307

private def node309 : MidTree 4 := .split 2 13 node292 node292

private def node310 : MidTree 4 := .split 1 11 node309 node53

private def node311 : MidTree 4 := .split 3 12 node26 node310

private def node312 : MidTree 4 := .split 2 17 node292 node292

private def node313 : MidTree 4 := .split 1 11 node312 node30

private def node314 : MidTree 4 := .split 3 12 node0 node313

private def node315 : MidTree 4 := .split 2 15 node311 node314

private def node316 : MidTree 4 := .split 1 15 node53 node53

private def node317 : MidTree 4 := .split 3 12 node26 node316

private def node318 : MidTree 4 := .split 1 15 node30 node30

private def node319 : MidTree 4 := .split 3 12 node0 node318

private def node320 : MidTree 4 := .split 2 15 node317 node319

private def node321 : MidTree 4 := .split 1 13 node315 node320

private def node322 : MidTree 4 := .split 3 9 node0 node321

private def node323 : MidTree 4 := .split 2 11 node308 node322

private def node324 : MidTree 4 := .split 3 15 node323 node1

private def node325 : MidTree 4 := .endState node324

private def node326 : MidTree 4 := .ask 1 ![node325, .empty, .empty, .empty]

private def node327 : MidTree 4 := .split 2 12 node326 node122

private def node328 : MidTree 4 := .split 1 14 node327 node168

private def node329 : MidTree 4 := .split 0 1 node328 node1

private def node330 : MidTree 4 := .split 3 15 node291 node1

private def node331 : MidTree 4 := .split 3 15 node292 node1

private def node332 : MidTree 4 := .split 2 5 node330 node331

private def node333 : MidTree 4 := .split 3 15 node129 node1

private def node334 : MidTree 4 := .split 3 15 node2 node1

private def node335 : MidTree 4 := .split 2 5 node333 node334

private def node336 : MidTree 4 := .split 1 11 node332 node335

private def node337 : MidTree 4 := .split 3 15 node296 node1

private def node338 : MidTree 4 := .split 3 15 node137 node1

private def node339 : MidTree 4 := .split 1 11 node337 node338

private def node340 : MidTree 4 := .split 2 7 node336 node339

private def node341 : MidTree 4 := .split 3 15 node300 node1

private def node342 : MidTree 4 := .split 3 15 node301 node1

private def node343 : MidTree 4 := .split 2 5 node341 node342

private def node344 : MidTree 4 := .split 3 15 node304 node1

private def node345 : MidTree 4 := .split 2 7 node343 node344

private def node346 : MidTree 4 := .split 1 13 node340 node345

private def node347 : MidTree 4 := .split 3 12 node26 node346

private def node348 : MidTree 4 := .split 3 15 node309 node1

private def node349 : MidTree 4 := .split 3 15 node53 node1

private def node350 : MidTree 4 := .split 1 11 node348 node349

private def node351 : MidTree 4 := .split 3 15 node312 node1

private def node352 : MidTree 4 := .split 3 15 node30 node1

private def node353 : MidTree 4 := .split 1 11 node351 node352

private def node354 : MidTree 4 := .split 2 15 node350 node353

private def node355 : MidTree 4 := .split 3 15 node316 node1

private def node356 : MidTree 4 := .split 3 15 node318 node1

private def node357 : MidTree 4 := .split 2 15 node355 node356

private def node358 : MidTree 4 := .split 1 13 node354 node357

private def node359 : MidTree 4 := .split 3 12 node0 node358

private def node360 : MidTree 4 := .split 2 11 node347 node359

private def node361 : MidTree 4 := .split 3 17 node360 node1

private def node362 : MidTree 4 := .endState node361

private def node363 : MidTree 4 := .ask 1 ![node362, .empty, .empty, .empty]

private def node364 : MidTree 4 := .split 2 12 node363 node37

private def node365 : MidTree 4 := .split 3 15 node130 node1

private def node366 : MidTree 4 := .split 3 15 node131 node1

private def node367 : MidTree 4 := .split 2 5 node365 node366

private def node368 : MidTree 4 := .split 1 13 node367 node335

private def node369 : MidTree 4 := .split 3 15 node136 node1

private def node370 : MidTree 4 := .split 1 13 node369 node338

private def node371 : MidTree 4 := .split 2 7 node368 node370

private def node372 : MidTree 4 := .split 3 15 node141 node1

private def node373 : MidTree 4 := .split 3 15 node142 node1

private def node374 : MidTree 4 := .split 2 5 node372 node373

private def node375 : MidTree 4 := .split 3 15 node145 node1

private def node376 : MidTree 4 := .split 2 7 node374 node375

private def node377 : MidTree 4 := .split 1 15 node371 node376

private def node378 : MidTree 4 := .split 3 12 node26 node377

private def node379 : MidTree 4 := .split 3 15 node150 node1

private def node380 : MidTree 4 := .split 1 13 node379 node349

private def node381 : MidTree 4 := .split 3 15 node153 node1

private def node382 : MidTree 4 := .split 1 13 node381 node352

private def node383 : MidTree 4 := .split 2 15 node380 node382

private def node384 : MidTree 4 := .split 3 15 node157 node1

private def node385 : MidTree 4 := .split 3 15 node159 node1

private def node386 : MidTree 4 := .split 2 15 node384 node385

private def node387 : MidTree 4 := .split 1 15 node383 node386

private def node388 : MidTree 4 := .split 3 12 node0 node387

private def node389 : MidTree 4 := .split 2 11 node378 node388

private def node390 : MidTree 4 := .split 3 17 node389 node1

private def node391 : MidTree 4 := .endState node390

private def node392 : MidTree 4 := .ask 1 ![node391, .empty, .empty, .empty]

private def node393 : MidTree 4 := .split 2 12 node392 node37

private def node394 : MidTree 4 := .split 1 14 node364 node393

private def node395 : MidTree 4 := .split 0 1 node394 node1

private def node396 : MidTree 4 := .split 3 19 node329 node395

private def node397 : MidTree 4 := .split 2 13 node396 node84

private def node398 : MidTree 4 := .split 0 2 node397 node1

private def node399 : MidTree 4 := .split 0 4 node398 node1

private def node400 : MidTree 4 := .split 3 16 node290 node399

private def node401 : MidTree 4 := .midState node400

private def node402 : MidTree 4 := .split 1 14 node86 node86

private def node403 : MidTree 4 := .split 0 3 node402 node1

private def node404 : MidTree 4 := .endState node403

private def node405 : MidTree 4 := .split 2 12 node401 node404

private def node406 : MidTree 4 := .split 0 7 node405 node4

private def node407 : MidTree 4 := .split 2 20 node85 node85

private def node408 : MidTree 4 := .split 1 14 node407 node407

private def node409 : MidTree 4 := .split 0 3 node408 node1

private def node410 : MidTree 4 := .split 2 26 node85 node85

private def node411 : MidTree 4 := .split 1 14 node410 node410

private def node412 : MidTree 4 := .split 0 3 node411 node1

private def node413 : MidTree 4 := .split 2 23 node409 node412

private def node414 : MidTree 4 := .split 0 7 node413 node1

private def node415 : MidTree 4 := .endState node414

private def node416 : MidTree 4 := .split 2 17 node406 node415

private def node417 : MidTree 4 := .ask 9 ![.empty, .empty, node284, node416]

private def node418 : MidTree 4 := .split 2 14 node0 node417

private def node419 : MidTree 4 := .ask 10 ![.empty, node79, node3, node4]

private def node420 : MidTree 4 := .endState node419

private def node421 : MidTree 4 := .ask 9 ![node420, .empty, node266, node4]

private def node422 : MidTree 4 := .split 0 13 node418 node421

private def node423 : MidTree 4 := .endState node422

private def node424 : MidTree 4 := .ask 7 ![node268, node423, node9, .empty]

private def node425 : MidTree 4 := .endState node424

private def node426 : MidTree 4 := .ask 0 ![node263, .empty, .empty, node425]

private def node427 : MidTree 4 := .endState node426

private def node428 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, node9]

private def node429 : MidTree 4 := .midState node428

private def node430 : MidTree 4 := .endState node26

private def node431 : MidTree 4 := .ask 1 ![node3, .empty, node429, node430]

private def node432 : MidTree 4 := .split 1 6 node129 node129

private def node433 : MidTree 4 := .split 1 6 node2 node2

private def node434 : MidTree 4 := .split 2 5 node432 node433

private def node435 : MidTree 4 := .split 3 12 node26 node434

private def node436 : MidTree 4 := .split 3 12 node26 node293

private def node437 : MidTree 4 := .split 1 8 node435 node436

private def node438 : MidTree 4 := .split 1 6 node137 node137

private def node439 : MidTree 4 := .split 3 12 node26 node438

private def node440 : MidTree 4 := .split 3 12 node26 node296

private def node441 : MidTree 4 := .split 1 8 node439 node440

private def node442 : MidTree 4 := .split 2 7 node437 node441

private def node443 : MidTree 4 := .split 3 9 node24 node442

private def node444 : MidTree 4 := .split 1 6 node53 node53

private def node445 : MidTree 4 := .split 3 12 node26 node444

private def node446 : MidTree 4 := .split 3 12 node26 node309

private def node447 : MidTree 4 := .split 1 8 node445 node446

private def node448 : MidTree 4 := .split 1 6 node30 node30

private def node449 : MidTree 4 := .split 3 12 node0 node448

private def node450 : MidTree 4 := .split 3 12 node0 node312

private def node451 : MidTree 4 := .split 1 8 node449 node450

private def node452 : MidTree 4 := .split 2 15 node447 node451

private def node453 : MidTree 4 := .split 3 9 node0 node452

private def node454 : MidTree 4 := .split 2 11 node443 node453

private def node455 : MidTree 4 := .split 3 15 node454 node1

private def node456 : MidTree 4 := .endState node455

private def node457 : MidTree 4 := .ask 1 ![node456, .empty, .empty, .empty]

private def node458 : MidTree 4 := .split 2 12 node457 node122

private def node459 : MidTree 4 := .split 3 16 node123 node458

private def node460 : MidTree 4 := .split 0 1 node459 node1

private def node461 : MidTree 4 := .split 2 15 node53 node2

private def node462 : MidTree 4 := .split 3 11 node0 node461

private def node463 : MidTree 4 := .split 3 16 node462 node1

private def node464 : MidTree 4 := .midState node463

private def node465 : MidTree 4 := .ask 2 ![node464, .empty, .empty, node16]

private def node466 : MidTree 4 := .split 2 13 node460 node465

private def node467 : MidTree 4 := .split 1 8 node216 node216

private def node468 : MidTree 4 := .split 2 7 node467 node467

private def node469 : MidTree 4 := .split 3 10 node24 node468

private def node470 : MidTree 4 := .split 2 15 node467 node467

private def node471 : MidTree 4 := .split 3 10 node0 node470

private def node472 : MidTree 4 := .split 2 11 node469 node471

private def node473 : MidTree 4 := .split 3 16 node472 node1

private def node474 : MidTree 4 := .endState node473

private def node475 : MidTree 4 := .ask 1 ![node474, .empty, .empty, .empty]

private def node476 : MidTree 4 := .split 2 12 node475 node37

private def node477 : MidTree 4 := .split 0 1 node476 node1

private def node478 : MidTree 4 := .split 2 13 node477 node85

private def node479 : MidTree 4 := .split 3 18 node466 node478

private def node480 : MidTree 4 := .split 0 3 node479 node1

private def node481 : MidTree 4 := .split 2 10 node431 node480

private def node482 : MidTree 4 := .split 2 9 node216 node216

private def node483 : MidTree 4 := .split 3 18 node482 node1

private def node484 : MidTree 4 := .endState node483

private def node485 : MidTree 4 := .ask 1 ![node484, .empty, node429, .empty]

private def node486 : MidTree 4 := .split 2 5 node216 node216

private def node487 : MidTree 4 := .split 1 8 node486 node486

private def node488 : MidTree 4 := .split 3 15 node487 node1

private def node489 : MidTree 4 := .split 3 15 node467 node1

private def node490 : MidTree 4 := .split 2 7 node488 node489

private def node491 : MidTree 4 := .split 3 15 node470 node1

private def node492 : MidTree 4 := .split 2 11 node490 node491

private def node493 : MidTree 4 := .split 3 19 node492 node1

private def node494 : MidTree 4 := .endState node493

private def node495 : MidTree 4 := .ask 1 ![node494, .empty, .empty, .empty]

private def node496 : MidTree 4 := .split 2 12 node495 node37

private def node497 : MidTree 4 := .split 3 23 node243 node496

private def node498 : MidTree 4 := .split 0 1 node497 node1

private def node499 : MidTree 4 := .split 2 13 node498 node85

private def node500 : MidTree 4 := .split 2 5 node433 node433

private def node501 : MidTree 4 := .split 2 5 node2 node2

private def node502 : MidTree 4 := .split 1 8 node500 node501

private def node503 : MidTree 4 := .split 3 16 node502 node1

private def node504 : MidTree 4 := .split 1 8 node438 node137

private def node505 : MidTree 4 := .split 3 16 node504 node1

private def node506 : MidTree 4 := .split 2 7 node503 node505

private def node507 : MidTree 4 := .split 3 20 node506 node1

private def node508 : MidTree 4 := .split 1 8 node444 node53

private def node509 : MidTree 4 := .split 3 16 node508 node1

private def node510 : MidTree 4 := .split 1 8 node448 node30

private def node511 : MidTree 4 := .split 3 16 node510 node1

private def node512 : MidTree 4 := .split 2 15 node509 node511

private def node513 : MidTree 4 := .split 3 20 node512 node1

private def node514 : MidTree 4 := .split 2 11 node507 node513

private def node515 : MidTree 4 := .endState node514

private def node516 : MidTree 4 := .ask 1 ![node515, .empty, .empty, .empty]

private def node517 : MidTree 4 := .split 2 12 node516 node37

private def node518 : MidTree 4 := .split 0 1 node517 node1

private def node519 : MidTree 4 := .split 2 13 node518 node85

private def node520 : MidTree 4 := .split 3 25 node499 node519

private def node521 : MidTree 4 := .split 0 3 node520 node1

private def node522 : MidTree 4 := .split 2 10 node485 node521

private def node523 : MidTree 4 := .split 3 21 node481 node522

private def node524 : MidTree 4 := .split 0 6 node523 node1

private def node525 : MidTree 4 := .endState node524

private def node526 : MidTree 4 := .split 2 6 node2 node2

private def node527 : MidTree 4 := .split 1 4 node526 node526

private def node528 : MidTree 4 := .split 3 15 node527 node1

private def node529 : MidTree 4 := .split 1 4 node2 node2

private def node530 : MidTree 4 := .split 3 15 node529 node1

private def node531 : MidTree 4 := .split 2 7 node528 node530

private def node532 : MidTree 4 := .split 1 7 node526 node526

private def node533 : MidTree 4 := .split 3 15 node532 node1

private def node534 : MidTree 4 := .split 1 7 node2 node2

private def node535 : MidTree 4 := .split 3 15 node534 node1

private def node536 : MidTree 4 := .split 2 7 node533 node535

private def node537 : MidTree 4 := .split 1 5 node531 node536

private def node538 : MidTree 4 := .split 1 4 node27 node27

private def node539 : MidTree 4 := .split 3 15 node538 node1

private def node540 : MidTree 4 := .split 2 12 node539 node530

private def node541 : MidTree 4 := .split 1 7 node27 node27

private def node542 : MidTree 4 := .split 3 15 node541 node1

private def node543 : MidTree 4 := .split 2 12 node542 node535

private def node544 : MidTree 4 := .split 1 5 node540 node543

private def node545 : MidTree 4 := .split 2 9 node537 node544

private def node546 : MidTree 4 := .split 3 12 node26 node545

private def node547 : MidTree 4 := .split 1 10 node526 node526

private def node548 : MidTree 4 := .split 3 15 node547 node1

private def node549 : MidTree 4 := .split 2 7 node548 node331

private def node550 : MidTree 4 := .split 3 15 node526 node1

private def node551 : MidTree 4 := .split 2 7 node550 node334

private def node552 : MidTree 4 := .split 1 11 node549 node551

private def node553 : MidTree 4 := .split 1 10 node27 node27

private def node554 : MidTree 4 := .split 3 15 node553 node1

private def node555 : MidTree 4 := .split 2 12 node554 node331

private def node556 : MidTree 4 := .split 3 15 node27 node1

private def node557 : MidTree 4 := .split 2 12 node556 node334

private def node558 : MidTree 4 := .split 1 11 node555 node557

private def node559 : MidTree 4 := .split 2 9 node552 node558

private def node560 : MidTree 4 := .split 3 12 node26 node559

private def node561 : MidTree 4 := .split 1 8 node546 node560

private def node562 : MidTree 4 := .endState node561

private def node563 : MidTree 4 := .ask 8 ![.empty, .empty, node9, .empty]

private def node564 : MidTree 4 := .endState node563

private def node565 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node564]

private def node566 : MidTree 4 := .endState node565

private def node567 : MidTree 4 := .ask 10 ![.empty, .empty, node9, .empty]

private def node568 : MidTree 4 := .endState node567

private def node569 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node568]

private def node570 : MidTree 4 := .endState node569

private def node571 : MidTree 4 := .midState node276

private def node572 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node571]

private def node573 : MidTree 4 := .midState node572

private def node574 : MidTree 4 := .split 1 11 node570 node573

private def node575 : MidTree 4 := .split 3 24 node38 node38

private def node576 : MidTree 4 := .split 2 18 node575 node575

private def node577 : MidTree 4 := .midState node576

private def node578 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node577]

private def node579 : MidTree 4 := .midState node578

private def node580 : MidTree 4 := .split 1 11 node570 node579

private def node581 : MidTree 4 := .split 3 9 node574 node580

private def node582 : MidTree 4 := .split 2 19 node9 node581

private def node583 : MidTree 4 := .split 2 16 node2 node2

private def node584 : MidTree 4 := .split 1 10 node583 node583

private def node585 : MidTree 4 := .split 3 15 node584 node1

private def node586 : MidTree 4 := .split 2 17 node585 node331

private def node587 : MidTree 4 := .split 3 15 node583 node1

private def node588 : MidTree 4 := .split 2 17 node587 node334

private def node589 : MidTree 4 := .split 1 11 node586 node588

private def node590 : MidTree 4 := .endState node589

private def node591 : MidTree 4 := .split 2 19 node590 node580

private def node592 : MidTree 4 := .split 3 12 node582 node591

private def node593 : MidTree 4 := .split 1 8 node566 node592

private def node594 : MidTree 4 := .split 2 14 node562 node593

private def node595 : MidTree 4 := .split 3 17 node594 node4

private def node596 : MidTree 4 := .ask 1 ![node595, .empty, .empty, .empty]

private def node597 : MidTree 4 := .ask 1 ![node570, .empty, .empty, .empty]

private def node598 : MidTree 4 := .split 1 8 node597 node37

private def node599 : MidTree 4 := .split 3 22 node598 node598

private def node600 : MidTree 4 := .split 2 18 node599 node599

private def node601 : MidTree 4 := .split 0 1 node600 node1

private def node602 : MidTree 4 := .split 1 5 node27 node27

private def node603 : MidTree 4 := .split 3 16 node602 node1

private def node604 : MidTree 4 := .split 2 15 node2 node2

private def node605 : MidTree 4 := .split 1 5 node604 node604

private def node606 : MidTree 4 := .split 3 16 node605 node1

private def node607 : MidTree 4 := .split 2 13 node603 node606

private def node608 : MidTree 4 := .split 1 11 node27 node27

private def node609 : MidTree 4 := .split 3 16 node608 node1

private def node610 : MidTree 4 := .split 1 11 node604 node604

private def node611 : MidTree 4 := .split 3 16 node610 node1

private def node612 : MidTree 4 := .split 2 13 node609 node611

private def node613 : MidTree 4 := .split 1 8 node607 node612

private def node614 : MidTree 4 := .split 3 20 node613 node1

private def node615 : MidTree 4 := .endState node614

private def node616 : MidTree 4 := .split 2 16 node38 node38

private def node617 : MidTree 4 := .split 3 21 node616 node87

private def node618 : MidTree 4 := .split 3 21 node38 node87

private def node619 : MidTree 4 := .split 2 18 node617 node618

private def node620 : MidTree 4 := .midState node619

private def node621 : MidTree 4 := .split 1 11 node570 node620

private def node622 : MidTree 4 := .split 3 16 node621 node4

private def node623 : MidTree 4 := .midState node618

private def node624 : MidTree 4 := .split 1 11 node570 node623

private def node625 : MidTree 4 := .split 3 16 node624 node4

private def node626 : MidTree 4 := .split 2 21 node622 node625

private def node627 : MidTree 4 := .split 1 8 node566 node626

private def node628 : MidTree 4 := .split 3 20 node627 node4

private def node629 : MidTree 4 := .split 2 17 node615 node628

private def node630 : MidTree 4 := .ask 1 ![node629, .empty, .empty, .empty]

private def node631 : MidTree 4 := .split 3 26 node598 node630

private def node632 : MidTree 4 := .split 3 21 node85 node85

private def node633 : MidTree 4 := .split 2 17 node632 node632

private def node634 : MidTree 4 := .split 2 19 node633 node632

private def node635 : MidTree 4 := .split 3 26 node85 node85

private def node636 : MidTree 4 := .split 2 17 node635 node635

private def node637 : MidTree 4 := .split 2 19 node636 node635

private def node638 : MidTree 4 := .split 3 23 node634 node637

private def node639 : MidTree 4 := .midState node638

private def node640 : MidTree 4 := .ask 5 ![.empty, node639, .empty, .empty]

private def node641 : MidTree 4 := .split 3 26 node598 node640

private def node642 : MidTree 4 := .split 2 18 node631 node641

private def node643 : MidTree 4 := .split 0 1 node642 node1

private def node644 : MidTree 4 := .split 3 24 node601 node643

private def node645 : MidTree 4 := .split 2 16 node596 node644

private def node646 : MidTree 4 := .split 0 3 node645 node1

private def node647 : MidTree 4 := .split 2 22 node599 node599

private def node648 : MidTree 4 := .split 0 1 node647 node1

private def node649 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, .empty]

private def node650 : MidTree 4 := .split 1 8 node649 node37

private def node651 : MidTree 4 := .split 3 26 node598 node650

private def node652 : MidTree 4 := .split 2 22 node651 node651

private def node653 : MidTree 4 := .split 0 1 node652 node1

private def node654 : MidTree 4 := .split 3 24 node648 node653

private def node655 : MidTree 4 := .split 2 26 node599 node599

private def node656 : MidTree 4 := .split 0 1 node655 node1

private def node657 : MidTree 4 := .split 2 26 node651 node651

private def node658 : MidTree 4 := .split 0 1 node657 node1

private def node659 : MidTree 4 := .split 3 24 node656 node658

private def node660 : MidTree 4 := .split 2 24 node654 node659

private def node661 : MidTree 4 := .split 0 3 node660 node1

private def node662 : MidTree 4 := .split 2 20 node646 node661

private def node663 : MidTree 4 := .split 0 7 node662 node1

private def node664 : MidTree 4 := .midState node663

private def node665 : MidTree 4 := .split 2 16 node525 node664

private def node666 : MidTree 4 := .split 0 13 node665 node4

private def node667 : MidTree 4 := .endState node428

private def node668 : MidTree 4 := .ask 3 ![node21, .empty, node667, node16]

private def node669 : MidTree 4 := .endState node668

private def node670 : MidTree 4 := .ask 1 ![node3, node669, node429, node25]

private def node671 : MidTree 4 := .ask 1 ![node3, .empty, .empty, node430]

private def node672 : MidTree 4 := .endState node671

private def node673 : MidTree 4 := .split 1 13 node86 node86

private def node674 : MidTree 4 := .split 1 13 node88 node88

private def node675 : MidTree 4 := .split 3 22 node673 node674

private def node676 : MidTree 4 := .split 1 13 node85 node85

private def node677 : MidTree 4 := .split 3 22 node676 node87

private def node678 : MidTree 4 := .split 2 17 node675 node677

private def node679 : MidTree 4 := .midState node678

private def node680 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node679]

private def node681 : MidTree 4 := .split 2 16 node84 node680

private def node682 : MidTree 4 := .split 1 15 node86 node86

private def node683 : MidTree 4 := .split 1 15 node88 node88

private def node684 : MidTree 4 := .split 3 22 node682 node683

private def node685 : MidTree 4 := .split 1 15 node85 node85

private def node686 : MidTree 4 := .split 3 22 node685 node87

private def node687 : MidTree 4 := .split 2 17 node684 node686

private def node688 : MidTree 4 := .midState node687

private def node689 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node688]

private def node690 : MidTree 4 := .split 2 16 node84 node689

private def node691 : MidTree 4 := .split 1 14 node681 node690

private def node692 : MidTree 4 := .split 0 1 node691 node1

private def node693 : MidTree 4 := .midState node87

private def node694 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node693]

private def node695 : MidTree 4 := .split 2 17 node692 node694

private def node696 : MidTree 4 := .split 0 2 node695 node1

private def node697 : MidTree 4 := .split 3 14 node0 node696

private def node698 : MidTree 4 := .split 0 4 node697 node2

private def node699 : MidTree 4 := .split 3 10 node0 node698

private def node700 : MidTree 4 := .midState node699

private def node701 : MidTree 4 := .split 2 18 node430 node700

private def node702 : MidTree 4 := .split 2 12 node25 node701

private def node703 : MidTree 4 := .ask 5 ![.empty, .empty, node672, node702]

private def node704 : MidTree 4 := .endState node703

private def node705 : MidTree 4 := .midState node22

private def node706 : MidTree 4 := .ask 7 ![.empty, node704, node705, node9]

private def node707 : MidTree 4 := .split 1 7 node670 node706

private def node708 : MidTree 4 := .split 0 6 node707 node1

private def node709 : MidTree 4 := .ask 5 ![node3, .empty, node23, node9]

private def node710 : MidTree 4 := .split 1 14 node708 node709

private def node711 : MidTree 4 := .split 0 13 node710 node1

private def node712 : MidTree 4 := .endState node711

private def node713 : MidTree 4 := .ask 4 ![node4, node666, node712, .empty]

private def node714 : MidTree 4 := .endState node713

private def node715 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, node714]

private def node716 : MidTree 4 := .endState node715

private def node717 : MidTree 4 := .ask 10 ![node81, node427, node716, .empty]

private def node718 : MidTree 4 := .endState node717

private def node719 : MidTree 4 := .ask 3 ![node8, node20, node77, node718]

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
private theorem piece0 : checked node8 7 (some (0,![(0,27),(1,27),(1,28),(0,28)])) ![(6,6),(1,27),(1,28),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node20 7 (some (0,![(0,27),(1,27),(1,28),(0,28)])) ![(0,27),(6,6),(1,28),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node3 6 (some (0,![(0,27),(1,27),(3,9),(0,28)])) ![(14,14),(1,27),(1,13),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node21 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(10,10),(11,17),(1,21),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node23 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,27),(11,17),(10,10),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node25 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,13),(11,17),(1,11),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node52 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,6),(11,17),(12,21),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node56 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(7,13),(11,17),(12,21),(10,10)] := by decide

private theorem piece8 : checked node57 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,13),(11,17),(12,21),(10,10)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

private theorem piece9 : checked node58 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,13),(11,17),(1,21),(10,10)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece10 : checked node72 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(14,27),(11,17),(1,21),(10,10)] := by decide

private theorem piece11 : checked node73 5 (some (0,![(0,27),(13,15),(1,17),(0,28)])) ![(0,27),(11,17),(1,21),(10,10)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

private theorem piece12 : checked node74 6 none ![(0,27),(14,14),(1,13),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece3 (by decide) (by decide)
  · trivial
  · exact transfer piece4 (by decide) (by decide)
  · exact transfer piece11 (by decide) (by decide)

private theorem piece13 : checked node75 6 (some (0,![(0,27),(1,27),(3,9),(0,28)])) ![(0,27),(14,14),(1,13),(0,28)] := endPiece (transfer piece12 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece14 : checked node9 6 (some (0,![(0,27),(1,27),(3,9),(0,28)])) ![(0,27),(1,27),(1,13),(14,14)] := by decide

private theorem piece15 : checked node76 7 none ![(0,27),(1,27),(6,6),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece13 (by decide) (by decide)
  · trivial
  · exact transfer piece14 (by decide) (by decide)

private theorem piece16 : checked node77 7 (some (0,![(0,27),(1,27),(1,28),(0,28)])) ![(0,27),(1,27),(6,6),(0,28)] := endPiece (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node81 6 (some (0,![(0,27),(1,27),(1,28),(0,13)])) ![(20,20),(1,27),(1,28),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node83 4 (some (0,![(0,1),(15,25),(1,28),(0,28)])) ![(0,1),(13,27),(2,2),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node103 3 none ![(0,3),(16,16),(1,14),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece20 : checked node120 2 (some (0,![(0,5),(15,17),(11,28),(0,23)])) ![(0,5),(13,19),(20,20),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece21 : checked node128 2 none ![(0,2),(15,17),(11,15),(13,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece22 : checked node24 1 none ![(2,2),(11,19),(3,11),(3,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece23 : checked node140 1 none ![(2,2),(11,15),(3,11),(10,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece24 : checked node147 1 none ![(2,2),(16,19),(3,11),(10,15)] := by decide

private theorem piece25 : checked node148 1 none ![(2,2),(11,19),(3,11),(10,15)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node149 1 none ![(2,2),(11,19),(3,11),(3,15)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece25 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece27 : checked node163 1 none ![(2,2),(11,19),(12,19),(3,15)] := by decide

private theorem piece28 : checked node164 1 none ![(2,2),(11,19),(3,19),(3,15)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece29 : checked node1 1 none ![(2,2),(11,19),(3,19),(16,28)] := by decide

private theorem piece30 : checked node165 1 none ![(2,2),(11,19),(3,19),(3,28)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

private theorem piece31 : checked node166 1 (some (0,![(0,3),(13,17),(7,15),(9,25)])) ![(2,2),(11,19),(3,19),(3,28)] := endPiece (transfer piece30 (by decide) (by decide))

private theorem piece32 : checked node167 2 none ![(0,1),(15,16),(11,12),(16,18)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece31 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece33 : checked node122 2 none ![(0,1),(15,16),(13,13),(16,18)] := by decide

private theorem piece34 : checked node168 2 none ![(0,1),(15,16),(11,13),(16,18)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece35 : checked node26 1 none ![(2,2),(13,21),(3,11),(3,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node177 1 none ![(2,2),(13,17),(3,11),(10,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node184 1 none ![(2,2),(18,21),(3,11),(10,15)] := by decide

private theorem piece38 : checked node185 1 none ![(2,2),(13,21),(3,11),(10,15)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

private theorem piece39 : checked node186 1 none ![(2,2),(13,21),(3,11),(3,15)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece38 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece40 : checked node200 1 none ![(2,2),(13,21),(12,19),(3,15)] := by decide

private theorem piece41 : checked node201 1 none ![(2,2),(13,21),(3,19),(3,15)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece40 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece42 : checked node1 1 none ![(2,2),(13,21),(3,19),(16,28)] := by decide

private theorem piece43 : checked node202 1 none ![(2,2),(13,21),(3,19),(3,28)] := splitPiece (transfer piece41 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node203 1 (some (0,![(0,3),(15,19),(7,15),(9,25)])) ![(2,2),(13,21),(3,19),(3,28)] := endPiece (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node204 2 none ![(0,1),(17,17),(11,12),(16,18)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece44 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece46 : checked node122 2 none ![(0,1),(17,17),(13,13),(16,18)] := by decide

private theorem piece47 : checked node205 2 none ![(0,1),(17,17),(11,13),(16,18)] := splitPiece (transfer piece45 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

private theorem piece48 : checked node206 2 none ![(0,1),(15,17),(11,13),(16,18)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece47 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece49 : checked node1 2 none ![(2,2),(15,17),(11,13),(16,18)] := by decide

private theorem piece50 : checked node207 2 none ![(0,2),(15,17),(11,13),(16,18)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece49 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece51 : checked node84 2 none ![(0,2),(15,17),(14,15),(16,18)] := by decide

private theorem piece52 : checked node208 2 none ![(0,2),(15,17),(11,15),(16,18)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

private theorem piece53 : checked node209 2 none ![(0,2),(15,17),(11,15),(13,18)] := splitPiece (transfer piece21 (by decide) (by decide)) (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece54 : checked node214 2 none ![(3,5),(15,17),(11,15),(13,18)] := by decide

private theorem piece55 : checked node215 2 none ![(0,5),(15,17),(11,15),(13,18)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece56 : checked node238 2 none ![(0,2),(15,17),(11,13),(19,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece57 : checked node245 2 none ![(0,2),(15,17),(11,13),(22,23)] := by decide

private theorem piece58 : checked node246 2 none ![(0,2),(15,17),(11,13),(19,23)] := splitPiece (transfer piece56 (by decide) (by decide)) (transfer piece57 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece59 : checked node37 2 none ![(0,2),(15,17),(14,15),(19,23)] := by decide

private theorem piece60 : checked node247 2 none ![(0,2),(15,17),(11,15),(19,23)] := splitPiece (transfer piece58 (by decide) (by decide)) (transfer piece59 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece61 : checked node1 2 none ![(3,5),(15,17),(11,15),(19,23)] := by decide

private theorem piece62 : checked node248 2 none ![(0,5),(15,17),(11,15),(19,23)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece61 (by decide) (by decide))

private theorem piece63 : checked node249 2 none ![(0,5),(15,17),(11,15),(13,23)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece62 (by decide) (by decide))

private theorem piece64 : checked node250 2 (some (0,![(0,5),(15,17),(11,28),(0,23)])) ![(0,5),(13,19),(7,12),(20,20)] := midPiece (transfer piece63 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece65 : checked node252 2 (some (0,![(0,5),(15,17),(11,28),(0,23)])) ![(0,5),(13,19),(13,17),(20,20)] := by decide

private theorem piece66 : checked node253 2 (some (0,![(0,5),(15,17),(11,28),(0,23)])) ![(0,5),(13,19),(7,17),(20,20)] := splitPiece (transfer piece64 (by decide) (by decide)) (transfer piece65 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece67 : checked node255 2 (some (0,![(0,5),(15,17),(11,28),(0,23)])) ![(0,5),(13,19),(18,28),(20,20)] := by decide

private theorem piece68 : checked node256 2 (some (0,![(0,5),(15,17),(11,28),(0,23)])) ![(0,5),(13,19),(7,28),(20,20)] := splitPiece (transfer piece66 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

private theorem piece69 : checked node257 3 none ![(0,3),(16,16),(15,28),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece20 (by decide) (by decide)
  · exact transfer piece68 (by decide) (by decide)

private theorem piece70 : checked node258 3 none ![(0,3),(16,16),(1,28),(0,15)] := splitPiece (transfer piece19 (by decide) (by decide)) (transfer piece69 (by decide) (by decide))

private theorem piece71 : checked node259 3 (some (0,![(0,3),(11,27),(1,28),(0,9)])) ![(0,3),(16,16),(1,28),(0,15)] := endPiece (transfer piece70 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece72 : checked node16 3 (some (0,![(0,3),(11,27),(1,28),(0,9)])) ![(0,3),(9,27),(16,16),(0,15)] := by decide

private theorem piece73 : checked node260 4 none ![(0,1),(13,27),(1,28),(2,2)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece71 (by decide) (by decide)
  · exact transfer piece72 (by decide) (by decide)
  · trivial

private theorem piece74 : checked node261 4 (some (0,![(0,1),(15,25),(1,28),(0,28)])) ![(0,1),(13,27),(1,28),(2,2)] := endPiece (transfer piece73 (by decide) (by decide))

private theorem piece75 : checked node262 5 none ![(0,0),(17,23),(1,28),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece18 (by decide) (by decide)
  · exact transfer piece74 (by decide) (by decide)

private theorem piece76 : checked node263 5 (some (0,![(0,27),(19,21),(1,28),(0,27)])) ![(0,0),(17,23),(1,28),(0,28)] := endPiece (transfer piece75 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece77 : checked node268 4 (some (0,![(0,27),(15,25),(1,28),(0,7)])) ![(14,14),(13,27),(1,28),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece78 : checked node0 4 none ![(0,13),(14,14),(1,14),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece79 : checked node284 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,15),(11,17),(18,18),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece80 : checked node290 3 none ![(0,9),(13,15),(11,15),(11,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece81 : checked node24 2 none ![(2,2),(9,17),(3,11),(3,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece82 : checked node299 2 none ![(2,2),(9,13),(3,11),(10,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece83 : checked node306 2 none ![(2,2),(14,17),(3,11),(10,15)] := by decide

private theorem piece84 : checked node307 2 none ![(2,2),(9,17),(3,11),(10,15)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece83 (by decide) (by decide))

private theorem piece85 : checked node308 2 none ![(2,2),(9,17),(3,11),(3,15)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece86 : checked node322 2 none ![(2,2),(9,17),(12,19),(3,15)] := by decide

private theorem piece87 : checked node323 2 none ![(2,2),(9,17),(3,19),(3,15)] := splitPiece (transfer piece85 (by decide) (by decide)) (transfer piece86 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece88 : checked node1 2 none ![(2,2),(9,17),(3,19),(16,28)] := by decide

private theorem piece89 : checked node324 2 none ![(2,2),(9,17),(3,19),(3,28)] := splitPiece (transfer piece87 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

private theorem piece90 : checked node325 2 (some (0,![(0,3),(11,15),(7,15),(9,27)])) ![(2,2),(9,17),(3,19),(3,28)] := endPiece (transfer piece89 (by decide) (by decide))

private theorem piece91 : checked node326 3 none ![(0,1),(13,14),(11,12),(17,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece90 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece92 : checked node122 3 none ![(0,1),(13,14),(13,13),(17,19)] := by decide

private theorem piece93 : checked node327 3 none ![(0,1),(13,14),(11,13),(17,19)] := splitPiece (transfer piece91 (by decide) (by decide)) (transfer piece92 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece94 : checked node24 2 none ![(2,2),(11,19),(3,11),(3,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece95 : checked node140 2 none ![(2,2),(11,15),(3,11),(10,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece96 : checked node147 2 none ![(2,2),(16,19),(3,11),(10,15)] := by decide

private theorem piece97 : checked node148 2 none ![(2,2),(11,19),(3,11),(10,15)] := splitPiece (transfer piece95 (by decide) (by decide)) (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node149 2 none ![(2,2),(11,19),(3,11),(3,15)] := splitPiece (transfer piece94 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece99 : checked node163 2 none ![(2,2),(11,19),(12,19),(3,15)] := by decide

private theorem piece100 : checked node164 2 none ![(2,2),(11,19),(3,19),(3,15)] := splitPiece (transfer piece98 (by decide) (by decide)) (transfer piece99 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece101 : checked node1 2 none ![(2,2),(11,19),(3,19),(16,28)] := by decide

private theorem piece102 : checked node165 2 none ![(2,2),(11,19),(3,19),(3,28)] := splitPiece (transfer piece100 (by decide) (by decide)) (transfer piece101 (by decide) (by decide))

private theorem piece103 : checked node166 2 (some (0,![(0,3),(13,17),(7,15),(9,27)])) ![(2,2),(11,19),(3,19),(3,28)] := endPiece (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node167 3 none ![(0,1),(15,15),(11,12),(17,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece103 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece105 : checked node122 3 none ![(0,1),(15,15),(13,13),(17,19)] := by decide

private theorem piece106 : checked node168 3 none ![(0,1),(15,15),(11,13),(17,19)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece105 (by decide) (by decide))

private theorem piece107 : checked node328 3 none ![(0,1),(13,15),(11,13),(17,19)] := splitPiece (transfer piece93 (by decide) (by decide)) (transfer piece106 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece108 : checked node1 3 none ![(2,2),(13,15),(11,13),(17,19)] := by decide

private theorem piece109 : checked node329 3 none ![(0,2),(13,15),(11,13),(17,19)] := splitPiece (transfer piece107 (by decide) (by decide)) (transfer piece108 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece110 : checked node26 2 none ![(2,2),(9,17),(3,11),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece111 : checked node340 2 none ![(2,2),(9,13),(3,11),(13,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece112 : checked node345 2 none ![(2,2),(14,17),(3,11),(13,17)] := by decide

private theorem piece113 : checked node346 2 none ![(2,2),(9,17),(3,11),(13,17)] := splitPiece (transfer piece111 (by decide) (by decide)) (transfer piece112 (by decide) (by decide))

private theorem piece114 : checked node347 2 none ![(2,2),(9,17),(3,11),(7,17)] := splitPiece (transfer piece110 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece115 : checked node359 2 none ![(2,2),(9,17),(12,19),(7,17)] := by decide

private theorem piece116 : checked node360 2 none ![(2,2),(9,17),(3,19),(7,17)] := splitPiece (transfer piece114 (by decide) (by decide)) (transfer piece115 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece117 : checked node1 2 none ![(2,2),(9,17),(3,19),(18,28)] := by decide

private theorem piece118 : checked node361 2 none ![(2,2),(9,17),(3,19),(7,28)] := splitPiece (transfer piece116 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

private theorem piece119 : checked node362 2 (some (0,![(0,3),(11,15),(7,15),(13,28)])) ![(2,2),(9,17),(3,19),(7,28)] := endPiece (transfer piece118 (by decide) (by decide))

private theorem piece120 : checked node363 3 none ![(0,1),(13,14),(11,12),(20,21)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece119 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece121 : checked node37 3 none ![(0,1),(13,14),(13,13),(20,21)] := by decide

private theorem piece122 : checked node364 3 none ![(0,1),(13,14),(11,13),(20,21)] := splitPiece (transfer piece120 (by decide) (by decide)) (transfer piece121 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece123 : checked node26 2 none ![(2,2),(11,19),(3,11),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece124 : checked node371 2 none ![(2,2),(11,15),(3,11),(13,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece125 : checked node376 2 none ![(2,2),(16,19),(3,11),(13,17)] := by decide

private theorem piece126 : checked node377 2 none ![(2,2),(11,19),(3,11),(13,17)] := splitPiece (transfer piece124 (by decide) (by decide)) (transfer piece125 (by decide) (by decide))

private theorem piece127 : checked node378 2 none ![(2,2),(11,19),(3,11),(7,17)] := splitPiece (transfer piece123 (by decide) (by decide)) (transfer piece126 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece128 : checked node388 2 none ![(2,2),(11,19),(12,19),(7,17)] := by decide

private theorem piece129 : checked node389 2 none ![(2,2),(11,19),(3,19),(7,17)] := splitPiece (transfer piece127 (by decide) (by decide)) (transfer piece128 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece130 : checked node1 2 none ![(2,2),(11,19),(3,19),(18,28)] := by decide

private theorem piece131 : checked node390 2 none ![(2,2),(11,19),(3,19),(7,28)] := splitPiece (transfer piece129 (by decide) (by decide)) (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node391 2 (some (0,![(0,3),(13,17),(7,15),(13,28)])) ![(2,2),(11,19),(3,19),(7,28)] := endPiece (transfer piece131 (by decide) (by decide))

private theorem piece133 : checked node392 3 none ![(0,1),(15,15),(11,12),(20,21)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece132 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece134 : checked node37 3 none ![(0,1),(15,15),(13,13),(20,21)] := by decide

private theorem piece135 : checked node393 3 none ![(0,1),(15,15),(11,13),(20,21)] := splitPiece (transfer piece133 (by decide) (by decide)) (transfer piece134 (by decide) (by decide))

private theorem piece136 : checked node394 3 none ![(0,1),(13,15),(11,13),(20,21)] := splitPiece (transfer piece122 (by decide) (by decide)) (transfer piece135 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece137 : checked node1 3 none ![(2,2),(13,15),(11,13),(20,21)] := by decide

private theorem piece138 : checked node395 3 none ![(0,2),(13,15),(11,13),(20,21)] := splitPiece (transfer piece136 (by decide) (by decide)) (transfer piece137 (by decide) (by decide))

private theorem piece139 : checked node396 3 none ![(0,2),(13,15),(11,13),(17,21)] := splitPiece (transfer piece109 (by decide) (by decide)) (transfer piece138 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece140 : checked node84 3 none ![(0,2),(13,15),(14,15),(17,21)] := by decide

private theorem piece141 : checked node397 3 none ![(0,2),(13,15),(11,15),(17,21)] := splitPiece (transfer piece139 (by decide) (by decide)) (transfer piece140 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece142 : checked node1 3 none ![(3,4),(13,15),(11,15),(17,21)] := by decide

private theorem piece143 : checked node398 3 none ![(0,4),(13,15),(11,15),(17,21)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece142 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece144 : checked node1 3 none ![(5,9),(13,15),(11,15),(17,21)] := by decide

private theorem piece145 : checked node399 3 none ![(0,9),(13,15),(11,15),(17,21)] := splitPiece (transfer piece143 (by decide) (by decide)) (transfer piece144 (by decide) (by decide))

private theorem piece146 : checked node400 3 none ![(0,9),(13,15),(11,15),(11,21)] := splitPiece (transfer piece80 (by decide) (by decide)) (transfer piece145 (by decide) (by decide))

private theorem piece147 : checked node401 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,7),(11,17),(7,12),(18,18)] := midPiece (transfer piece146 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece148 : checked node404 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,7),(11,17),(13,17),(18,18)] := by decide

private theorem piece149 : checked node405 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,7),(11,17),(7,17),(18,18)] := splitPiece (transfer piece147 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece150 : checked node4 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(8,15),(11,17),(7,17),(18,18)] := by decide

private theorem piece151 : checked node406 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,15),(11,17),(7,17),(18,18)] := splitPiece (transfer piece149 (by decide) (by decide)) (transfer piece150 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece152 : checked node415 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,15),(11,17),(18,28),(18,18)] := by decide

private theorem piece153 : checked node416 3 (some (0,![(0,15),(13,15),(11,28),(0,21)])) ![(0,15),(11,17),(7,28),(18,18)] := splitPiece (transfer piece151 (by decide) (by decide)) (transfer piece152 (by decide) (by decide))

private theorem piece154 : checked node417 4 none ![(0,13),(14,14),(15,28),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece79 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)

private theorem piece155 : checked node418 4 none ![(0,13),(14,14),(1,28),(0,13)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece154 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece156 : checked node421 4 none ![(14,27),(14,14),(1,28),(0,13)] := by decide

private theorem piece157 : checked node422 4 none ![(0,27),(14,14),(1,28),(0,13)] := splitPiece (transfer piece155 (by decide) (by decide)) (transfer piece156 (by decide) (by decide))

private theorem piece158 : checked node423 4 (some (0,![(0,27),(15,25),(1,28),(0,7)])) ![(0,27),(14,14),(1,28),(0,13)] := endPiece (transfer piece157 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece159 : checked node9 4 (some (0,![(0,27),(15,25),(1,28),(0,7)])) ![(0,27),(13,27),(14,14),(0,13)] := by decide

private theorem piece160 : checked node424 5 none ![(0,27),(17,23),(1,28),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece77 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece159 (by decide) (by decide)
  · trivial

private theorem piece161 : checked node425 5 (some (0,![(0,27),(19,21),(1,28),(0,27)])) ![(0,27),(17,23),(1,28),(0,0)] := endPiece (transfer piece160 (by decide) (by decide))

private theorem piece162 : checked node426 6 none ![(0,27),(20,20),(1,28),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece76 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece161 (by decide) (by decide)

private theorem piece163 : checked node427 6 (some (0,![(0,27),(1,27),(1,28),(0,13)])) ![(0,27),(20,20),(1,28),(0,19)] := endPiece (transfer piece162 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece164 : checked node4 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(8,8),(1,27),(5,28),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece165 : checked node431 4 none ![(0,6),(8,8),(5,10),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece166 : checked node123 4 none ![(0,1),(8,8),(11,13),(15,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece167 : checked node443 3 none ![(2,2),(5,11),(3,11),(3,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece168 : checked node453 3 none ![(2,2),(5,11),(12,19),(3,15)] := by decide

private theorem piece169 : checked node454 3 none ![(2,2),(5,11),(3,19),(3,15)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece170 : checked node1 3 none ![(2,2),(5,11),(3,19),(16,28)] := by decide

private theorem piece171 : checked node455 3 none ![(2,2),(5,11),(3,19),(3,28)] := splitPiece (transfer piece169 (by decide) (by decide)) (transfer piece170 (by decide) (by decide))

private theorem piece172 : checked node456 3 (some (0,![(0,3),(7,9),(7,15),(9,25)])) ![(2,2),(5,11),(3,19),(3,28)] := endPiece (transfer piece171 (by decide) (by decide))

private theorem piece173 : checked node457 4 none ![(0,1),(8,8),(11,12),(17,18)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece172 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece174 : checked node122 4 none ![(0,1),(8,8),(13,13),(17,18)] := by decide

private theorem piece175 : checked node458 4 none ![(0,1),(8,8),(11,13),(17,18)] := splitPiece (transfer piece173 (by decide) (by decide)) (transfer piece174 (by decide) (by decide))

private theorem piece176 : checked node459 4 none ![(0,1),(8,8),(11,13),(15,18)] := splitPiece (transfer piece166 (by decide) (by decide)) (transfer piece175 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece177 : checked node1 4 none ![(2,3),(8,8),(11,13),(15,18)] := by decide

private theorem piece178 : checked node460 4 none ![(0,3),(8,8),(11,13),(15,18)] := splitPiece (transfer piece176 (by decide) (by decide)) (transfer piece177 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece179 : checked node465 4 none ![(0,3),(8,8),(14,16),(15,18)] := by decide

private theorem piece180 : checked node466 4 none ![(0,3),(8,8),(11,16),(15,18)] := splitPiece (transfer piece178 (by decide) (by decide)) (transfer piece179 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece181 : checked node478 4 none ![(0,3),(8,8),(11,16),(19,21)] := by decide

private theorem piece182 : checked node479 4 none ![(0,3),(8,8),(11,16),(15,21)] := splitPiece (transfer piece180 (by decide) (by decide)) (transfer piece181 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece183 : checked node1 4 none ![(4,6),(8,8),(11,16),(15,21)] := by decide

private theorem piece184 : checked node480 4 none ![(0,6),(8,8),(11,16),(15,21)] := splitPiece (transfer piece182 (by decide) (by decide)) (transfer piece183 (by decide) (by decide))

private theorem piece185 : checked node481 4 none ![(0,6),(8,8),(5,16),(15,21)] := splitPiece (transfer piece165 (by decide) (by decide)) (transfer piece184 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece186 : checked node485 4 none ![(0,6),(8,8),(5,10),(22,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece187 : checked node499 4 none ![(0,3),(8,8),(11,16),(22,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece188 : checked node507 3 none ![(2,2),(5,11),(3,11),(13,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece189 : checked node513 3 none ![(2,2),(5,11),(12,19),(13,28)] := by decide

private theorem piece190 : checked node514 3 none ![(2,2),(5,11),(3,19),(13,28)] := splitPiece (transfer piece188 (by decide) (by decide)) (transfer piece189 (by decide) (by decide))

private theorem piece191 : checked node515 3 (some (0,![(0,3),(7,9),(7,15),(19,28)])) ![(2,2),(5,11),(3,19),(13,28)] := endPiece (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node516 4 none ![(0,1),(8,8),(11,12),(26,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece191 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece193 : checked node37 4 none ![(0,1),(8,8),(13,13),(26,28)] := by decide

private theorem piece194 : checked node517 4 none ![(0,1),(8,8),(11,13),(26,28)] := splitPiece (transfer piece192 (by decide) (by decide)) (transfer piece193 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece195 : checked node1 4 none ![(2,3),(8,8),(11,13),(26,28)] := by decide

private theorem piece196 : checked node518 4 none ![(0,3),(8,8),(11,13),(26,28)] := splitPiece (transfer piece194 (by decide) (by decide)) (transfer piece195 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece197 : checked node85 4 none ![(0,3),(8,8),(14,16),(26,28)] := by decide

private theorem piece198 : checked node519 4 none ![(0,3),(8,8),(11,16),(26,28)] := splitPiece (transfer piece196 (by decide) (by decide)) (transfer piece197 (by decide) (by decide))

private theorem piece199 : checked node520 4 none ![(0,3),(8,8),(11,16),(22,28)] := splitPiece (transfer piece187 (by decide) (by decide)) (transfer piece198 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece200 : checked node1 4 none ![(4,6),(8,8),(11,16),(22,28)] := by decide

private theorem piece201 : checked node521 4 none ![(0,6),(8,8),(11,16),(22,28)] := splitPiece (transfer piece199 (by decide) (by decide)) (transfer piece200 (by decide) (by decide))

private theorem piece202 : checked node522 4 none ![(0,6),(8,8),(5,16),(22,28)] := splitPiece (transfer piece186 (by decide) (by decide)) (transfer piece201 (by decide) (by decide))

private theorem piece203 : checked node523 4 none ![(0,6),(8,8),(5,16),(15,28)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece202 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece204 : checked node1 4 none ![(7,13),(8,8),(5,16),(15,28)] := by decide

private theorem piece205 : checked node524 4 none ![(0,13),(8,8),(5,16),(15,28)] := splitPiece (transfer piece203 (by decide) (by decide)) (transfer piece204 (by decide) (by decide))

private theorem piece206 : checked node525 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(0,13),(8,8),(5,16),(15,28)] := endPiece (transfer piece205 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece207 : checked node26 3 none ![(2,2),(3,8),(5,14),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece208 : checked node537 3 none ![(2,2),(3,8),(5,9),(13,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece209 : checked node544 3 none ![(2,2),(3,8),(10,14),(13,17)] := by decide

private theorem piece210 : checked node545 3 none ![(2,2),(3,8),(5,14),(13,17)] := splitPiece (transfer piece208 (by decide) (by decide)) (transfer piece209 (by decide) (by decide))

private theorem piece211 : checked node546 3 none ![(2,2),(3,8),(5,14),(7,17)] := splitPiece (transfer piece207 (by decide) (by decide)) (transfer piece210 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece212 : checked node560 3 none ![(2,2),(9,13),(5,14),(7,17)] := by decide

private theorem piece213 : checked node561 3 none ![(2,2),(3,13),(5,14),(7,17)] := splitPiece (transfer piece211 (by decide) (by decide)) (transfer piece212 (by decide) (by decide))

private theorem piece214 : checked node562 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(3,13),(5,14),(7,17)] := endPiece (transfer piece213 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece215 : checked node566 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(3,8),(15,23),(7,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece216 : checked node582 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(9,13),(15,23),(7,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece217 : checked node591 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(9,13),(15,23),(13,17)] := by decide

private theorem piece218 : checked node592 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(9,13),(15,23),(7,17)] := splitPiece (transfer piece216 (by decide) (by decide)) (transfer piece217 (by decide) (by decide))

private theorem piece219 : checked node593 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(3,13),(15,23),(7,17)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece218 (by decide) (by decide))

private theorem piece220 : checked node594 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(3,13),(5,23),(7,17)] := splitPiece (transfer piece214 (by decide) (by decide)) (transfer piece219 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece221 : checked node4 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(3,13),(5,23),(18,28)] := by decide

private theorem piece222 : checked node595 3 (some (0,![(0,5),(5,11),(9,19),(13,28)])) ![(2,2),(3,13),(5,23),(7,28)] := splitPiece (transfer piece220 (by decide) (by decide)) (transfer piece221 (by decide) (by decide))

private theorem piece223 : checked node596 4 none ![(0,3),(7,9),(13,16),(21,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece222 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece224 : checked node601 4 none ![(0,3),(7,9),(17,20),(21,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece225 : checked node598 4 none ![(0,1),(7,9),(17,18),(25,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece226 : checked node615 3 (some (0,![(0,3),(5,11),(13,21),(19,28)])) ![(2,2),(3,13),(9,17),(13,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece227 : checked node628 3 (some (0,![(0,3),(5,11),(13,21),(19,28)])) ![(2,2),(3,13),(18,25),(13,28)] := by decide

private theorem piece228 : checked node629 3 (some (0,![(0,3),(5,11),(13,21),(19,28)])) ![(2,2),(3,13),(9,25),(13,28)] := splitPiece (transfer piece226 (by decide) (by decide)) (transfer piece227 (by decide) (by decide))

private theorem piece229 : checked node630 4 none ![(0,1),(7,9),(17,18),(27,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece228 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

private theorem piece230 : checked node631 4 none ![(0,1),(7,9),(17,18),(25,28)] := splitPiece (transfer piece225 (by decide) (by decide)) (transfer piece229 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece231 : checked node641 4 none ![(0,1),(7,9),(19,20),(25,28)] := by decide

private theorem piece232 : checked node642 4 none ![(0,1),(7,9),(17,20),(25,28)] := splitPiece (transfer piece230 (by decide) (by decide)) (transfer piece231 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece233 : checked node1 4 none ![(2,3),(7,9),(17,20),(25,28)] := by decide

private theorem piece234 : checked node643 4 none ![(0,3),(7,9),(17,20),(25,28)] := splitPiece (transfer piece232 (by decide) (by decide)) (transfer piece233 (by decide) (by decide))

private theorem piece235 : checked node644 4 none ![(0,3),(7,9),(17,20),(21,28)] := splitPiece (transfer piece224 (by decide) (by decide)) (transfer piece234 (by decide) (by decide))

private theorem piece236 : checked node645 4 none ![(0,3),(7,9),(13,20),(21,28)] := splitPiece (transfer piece223 (by decide) (by decide)) (transfer piece235 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece237 : checked node1 4 none ![(4,7),(7,9),(13,20),(21,28)] := by decide

private theorem piece238 : checked node646 4 none ![(0,7),(7,9),(13,20),(21,28)] := splitPiece (transfer piece236 (by decide) (by decide)) (transfer piece237 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece239 : checked node654 4 none ![(0,3),(7,9),(21,24),(21,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece240 : checked node659 4 none ![(0,3),(7,9),(25,28),(21,28)] := by decide

private theorem piece241 : checked node660 4 none ![(0,3),(7,9),(21,28),(21,28)] := splitPiece (transfer piece239 (by decide) (by decide)) (transfer piece240 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece242 : checked node1 4 none ![(4,7),(7,9),(21,28),(21,28)] := by decide

private theorem piece243 : checked node661 4 none ![(0,7),(7,9),(21,28),(21,28)] := splitPiece (transfer piece241 (by decide) (by decide)) (transfer piece242 (by decide) (by decide))

private theorem piece244 : checked node662 4 none ![(0,7),(7,9),(13,28),(21,28)] := splitPiece (transfer piece238 (by decide) (by decide)) (transfer piece243 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece245 : checked node1 4 none ![(8,15),(7,9),(13,28),(21,28)] := by decide

private theorem piece246 : checked node663 4 none ![(0,15),(7,9),(13,28),(21,28)] := splitPiece (transfer piece244 (by decide) (by decide)) (transfer piece245 (by decide) (by decide))

private theorem piece247 : checked node664 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(0,13),(8,8),(17,28),(15,28)] := midPiece (transfer piece246 (by decide) (by decide))

private theorem piece248 : checked node665 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(0,13),(8,8),(5,28),(15,28)] := splitPiece (transfer piece206 (by decide) (by decide)) (transfer piece247 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece249 : checked node4 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(14,27),(8,8),(5,28),(15,28)] := by decide

private theorem piece250 : checked node666 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(0,27),(8,8),(5,28),(15,28)] := splitPiece (transfer piece248 (by decide) (by decide)) (transfer piece249 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece251 : checked node670 4 none ![(0,6),(1,7),(8,8),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece252 : checked node672 2 (some (0,![(0,9),(13,15),(1,19),(0,28)])) ![(0,9),(11,17),(10,10),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece253 : checked node25 2 (some (0,![(0,9),(13,15),(1,19),(0,28)])) ![(0,9),(11,17),(1,12),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece254 : checked node430 2 (some (0,![(0,9),(13,15),(1,19),(0,28)])) ![(0,9),(11,17),(13,18),(10,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece255 : checked node0 2 none ![(0,9),(13,15),(15,19),(3,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece256 : checked node697 2 none ![(0,4),(13,15),(15,19),(11,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece257 : checked node2 2 none ![(5,9),(13,15),(15,19),(11,17)] := by decide

private theorem piece258 : checked node698 2 none ![(0,9),(13,15),(15,19),(11,17)] := splitPiece (transfer piece256 (by decide) (by decide)) (transfer piece257 (by decide) (by decide))

private theorem piece259 : checked node699 2 none ![(0,9),(13,15),(15,19),(3,17)] := splitPiece (transfer piece255 (by decide) (by decide)) (transfer piece258 (by decide) (by decide))

private theorem piece260 : checked node700 2 (some (0,![(0,9),(13,15),(1,19),(0,28)])) ![(0,9),(11,17),(19,23),(10,10)] := midPiece (transfer piece259 (by decide) (by decide))

private theorem piece261 : checked node701 2 (some (0,![(0,9),(13,15),(1,19),(0,28)])) ![(0,9),(11,17),(13,23),(10,10)] := splitPiece (transfer piece254 (by decide) (by decide)) (transfer piece260 (by decide) (by decide))

private theorem piece262 : checked node702 2 (some (0,![(0,9),(13,15),(1,19),(0,28)])) ![(0,9),(11,17),(1,23),(10,10)] := splitPiece (transfer piece253 (by decide) (by decide)) (transfer piece261 (by decide) (by decide))

private theorem piece263 : checked node703 3 none ![(0,7),(14,14),(1,15),(1,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece252 (by decide) (by decide)
  · exact transfer piece262 (by decide) (by decide)

private theorem piece264 : checked node704 3 (some (0,![(0,7),(7,15),(5,11),(7,28)])) ![(0,7),(14,14),(1,15),(1,28)] := endPiece (transfer piece263 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece265 : checked node705 3 (some (0,![(0,7),(7,15),(5,11),(7,28)])) ![(0,7),(5,17),(14,14),(1,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece266 : checked node9 3 (some (0,![(0,7),(7,15),(5,11),(7,28)])) ![(0,7),(5,17),(1,15),(14,14)] := by decide

private theorem piece267 : checked node706 4 none ![(0,6),(8,14),(8,8),(15,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece264 (by decide) (by decide)
  · exact transfer piece265 (by decide) (by decide)
  · exact transfer piece266 (by decide) (by decide)

private theorem piece268 : checked node707 4 none ![(0,6),(1,14),(8,8),(15,28)] := splitPiece (transfer piece251 (by decide) (by decide)) (transfer piece267 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece269 : checked node1 4 none ![(7,13),(1,14),(8,8),(15,28)] := by decide

private theorem piece270 : checked node708 4 none ![(0,13),(1,14),(8,8),(15,28)] := splitPiece (transfer piece268 (by decide) (by decide)) (transfer piece269 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece271 : checked node709 4 none ![(0,13),(15,27),(8,8),(15,28)] := by decide

private theorem piece272 : checked node710 4 none ![(0,13),(1,27),(8,8),(15,28)] := splitPiece (transfer piece270 (by decide) (by decide)) (transfer piece271 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece273 : checked node1 4 none ![(14,27),(1,27),(8,8),(15,28)] := by decide

private theorem piece274 : checked node711 4 none ![(0,27),(1,27),(8,8),(15,28)] := splitPiece (transfer piece272 (by decide) (by decide)) (transfer piece273 (by decide) (by decide))

private theorem piece275 : checked node712 4 (some (0,![(0,27),(1,27),(9,28),(21,28)])) ![(0,27),(1,27),(8,8),(15,28)] := endPiece (transfer piece274 (by decide) (by decide))

private theorem piece276 : checked node713 5 none ![(0,27),(1,27),(13,27),(28,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece164 (by decide) (by decide)
  · exact transfer piece250 (by decide) (by decide)
  · exact transfer piece275 (by decide) (by decide)
  · trivial

private theorem piece277 : checked node714 5 (some (0,![(0,27),(1,27),(17,23),(0,27)])) ![(0,27),(1,27),(13,27),(28,28)] := endPiece (transfer piece276 (by decide) (by decide))

private theorem piece278 : checked node715 6 none ![(0,27),(1,27),(20,20),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece277 (by decide) (by decide)

private theorem piece279 : checked node716 6 (some (0,![(0,27),(1,27),(1,28),(0,13)])) ![(0,27),(1,27),(20,20),(0,19)] := endPiece (transfer piece278 (by decide) (by decide))

private theorem piece280 : checked node717 7 none ![(0,27),(1,27),(1,28),(6,6)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece17 (by decide) (by decide)
  · exact transfer piece163 (by decide) (by decide)
  · exact transfer piece279 (by decide) (by decide)
  · trivial

private theorem piece281 : checked node718 7 (some (0,![(0,27),(1,27),(1,28),(0,28)])) ![(0,27),(1,27),(1,28),(6,6)] := endPiece (transfer piece280 (by decide) (by decide))

private theorem piece282 : checked node719 8 none ![(0,27),(1,27),(1,28),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece16 (by decide) (by decide)
  · exact transfer piece281 (by decide) (by decide)

private theorem dead : checked node719 8 none (cap) := transfer piece282 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![2,4,8,14] : Fin 4 → ℝ) i) : 2*L ≤ 28*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<14) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node719 8 dead T (h.shift n0)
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
    U<(7/1:ℝ)*a ∨ U<(7/2:ℝ)*b ∨ U<(7/4:ℝ)*c ∨ U<(1/1:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/28) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossMetric14

end Patrolling
