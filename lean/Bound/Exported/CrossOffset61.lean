import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace CrossOffset61

private def cap : CenteredBox 4 := ![(0,25),(1,25),(1,26),(0,26)]

def pos (i : Fin 1) (j : Fin 14) : ℕ :=
  (#[#[0,122,244,440,562,814,1004,1132,1384,1506,1506,1886,2014,2136]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[122,318,630,1004]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 27) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,17,17,21,21,23,23,25],
    #[0,0,0,0,0,0,3,3,5,5,7,7,9,9,11,11,13,13,15,15,15,15,21,21,21,21,21],
    #[0,0,0,0,0,0,0,0,0,0,3,3,5,5,7,7,9,9,11,11,11,11,15,15,17,17,21],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,7,7,11,11,13,13,15]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 27) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,21,21,23,23,25,25,26,26],
    #[5,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,21,21,21,21,26,26,26,26,26,26],
    #[9,9,9,11,11,13,13,15,15,17,17,21,21,21,21,23,23,25,25,25,25,26,26,26,26,26,26],
    #[11,13,13,15,15,17,17,21,21,21,21,23,23,25,25,26,26,26,26,26,26,26,26,26,26,26,26]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[61,159,315,502]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 27) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,17,17,21,21,23,23,25],
    #[0,0,0,0,1,1,5,5,5,5,9,9,11,11,11,11,15,15,15,15,15,15,21,21,21,21,23],
    #[0,0,0,0,0,0,3,3,5,5,7,7,9,9,11,11,13,13,15,15,15,15,21,21,21,21,21],
    #[0,0,0,0,0,0,0,0,1,1,5,5,7,7,9,9,11,11,13,13,13,13,17,17,21,21,21]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 27) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,21,21,23,23,25,25,26,26],
    #[3,5,5,5,5,9,9,9,9,11,11,15,15,15,15,21,21,21,21,21,21,25,25,26,26,26,26],
    #[5,5,5,7,7,9,9,11,11,13,13,15,15,17,17,21,21,21,21,21,21,26,26,26,26,26,26],
    #[7,9,9,9,9,11,11,13,13,15,15,17,17,21,21,21,21,23,23,23,23,26,26,26,26,26,26]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 13 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 13 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .ask 9 ![.empty, .empty, node3, .empty]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node5]

private def node7 : MidTree 4 := .endState node6

private def node8 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, node3]

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 1 ![node7, .empty, node9, .empty]

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 3 ![node1, node11, node9, .empty]

private def node13 : MidTree 4 := .ask 1 ![node1, .empty, .empty, .empty]

private def node14 : MidTree 4 := .split 1 5 node12 node13

private def node15 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, .empty]

private def node16 : MidTree 4 := .split 0 1 node15 node0

private def node17 : MidTree 4 := .split 3 23 node16 node16

private def node18 : MidTree 4 := .split 2 17 node17 node17

private def node19 : MidTree 4 := .split 0 3 node18 node0

private def node20 : MidTree 4 := .split 2 23 node17 node17

private def node21 : MidTree 4 := .split 0 3 node20 node0

private def node22 : MidTree 4 := .split 2 20 node19 node21

private def node23 : MidTree 4 := .midState node22

private def node24 : MidTree 4 := .ask 5 ![.empty, node23, .empty, .empty]

private def node25 : MidTree 4 := .split 2 18 node14 node24

private def node26 : MidTree 4 := .endState node25

private def node27 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node26]

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .ask 7 ![.empty, .empty, node3, .empty]

private def node30 : MidTree 4 := .endState node29

private def node31 : MidTree 4 := .ask 1 ![node7, .empty, node9, node30]

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .ask 3 ![.empty, node32, node9, .empty]

private def node34 : MidTree 4 := .endState node33

private def node35 : MidTree 4 := .ask 9 ![.empty, .empty, node28, node34]

private def node36 : MidTree 4 := .endState node35

private def node37 : MidTree 4 := .split 3 13 node2 node0

private def node38 : MidTree 4 := .endState node37

private def node39 : MidTree 4 := .ask 1 ![node38, .empty, .empty, node3]

private def node40 : MidTree 4 := .endState node39

private def node41 : MidTree 4 := .ask 5 ![.empty, .empty, node40, node3]

private def node42 : MidTree 4 := .endState node41

private def node43 : MidTree 4 := .ask 7 ![.empty, node42, .empty, node3]

private def node44 : MidTree 4 := .endState node43

private def node45 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node46 : MidTree 4 := .split 1 11 node17 node45

private def node47 : MidTree 4 := .split 2 18 node46 node46

private def node48 : MidTree 4 := .split 0 3 node47 node0

private def node49 : MidTree 4 := .split 0 3 node45 node0

private def node50 : MidTree 4 := .split 1 14 node48 node49

private def node51 : MidTree 4 := .midState node50

private def node52 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node51]

private def node53 : MidTree 4 := .endState node52

private def node54 : MidTree 4 := .midState node0

private def node55 : MidTree 4 := .ask 5 ![node38, .empty, node40, node3]

private def node56 : MidTree 4 := .endState node55

private def node57 : MidTree 4 := .ask 7 ![.empty, node56, .empty, node3]

private def node58 : MidTree 4 := .endState node57

private def node59 : MidTree 4 := .ask 1 ![node38, .empty, node58, node3]

private def node60 : MidTree 4 := .endState node59

private def node61 : MidTree 4 := .ask 2 ![node54, .empty, node60, .empty]

private def node62 : MidTree 4 := .endState node61

private def node63 : MidTree 4 := .ask 9 ![.empty, .empty, node53, node62]

private def node64 : MidTree 4 := .endState node63

private def node65 : MidTree 4 := .ask 7 ![.empty, node64, node3, .empty]

private def node66 : MidTree 4 := .endState node65

private def node67 : MidTree 4 := .ask 1 ![.empty, node36, node44, node66]

private def node68 : MidTree 4 := .endState node67

private def node69 : MidTree 4 := .ask 9 ![.empty, .empty, node38, node1]

private def node70 : MidTree 4 := .endState node69

private def node71 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, .empty]

private def node72 : MidTree 4 := .split 3 11 node71 node0

private def node73 : MidTree 4 := .split 3 11 node2 node0

private def node74 : MidTree 4 := .split 1 13 node72 node73

private def node75 : MidTree 4 := .endState node74

private def node76 : MidTree 4 := .ask 7 ![.empty, node70, node75, node1]

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .ask 6 ![.empty, .empty, node38, node1]

private def node79 : MidTree 4 := .endState node78

private def node80 : MidTree 4 := .ask 9 ![.empty, node79, node38, node1]

private def node81 : MidTree 4 := .endState node80

private def node82 : MidTree 4 := .ask 3 ![.empty, node11, node9, .empty]

private def node83 : MidTree 4 := .midState node8

private def node84 : MidTree 4 := .ask 1 ![node1, .empty, node83, .empty]

private def node85 : MidTree 4 := .split 1 6 node82 node84

private def node86 : MidTree 4 := .split 0 1 node85 node0

private def node87 : MidTree 4 := .split 0 3 node86 node0

private def node88 : MidTree 4 := .split 1 6 node82 node13

private def node89 : MidTree 4 := .split 0 1 node88 node0

private def node90 : MidTree 4 := .split 0 3 node89 node0

private def node91 : MidTree 4 := .split 2 12 node87 node90

private def node92 : MidTree 4 := .ask 1 ![node1, .empty, node58, .empty]

private def node93 : MidTree 4 := .split 1 8 node91 node92

private def node94 : MidTree 4 := .split 0 6 node93 node0

private def node95 : MidTree 4 := .ask 7 ![node38, .empty, .empty, node3]

private def node96 : MidTree 4 := .endState node95

private def node97 : MidTree 4 := .ask 1 ![node7, .empty, node96, .empty]

private def node98 : MidTree 4 := .endState node97

private def node99 : MidTree 4 := .ask 3 ![node1, node98, .empty, .empty]

private def node100 : MidTree 4 := .split 2 16 node94 node99

private def node101 : MidTree 4 := .split 3 14 node2 node0

private def node102 : MidTree 4 := .endState node101

private def node103 : MidTree 4 := .ask 7 ![node102, node56, .empty, node3]

private def node104 : MidTree 4 := .endState node103

private def node105 : MidTree 4 := .ask 1 ![node1, .empty, node104, .empty]

private def node106 : MidTree 4 := .split 1 12 node100 node105

private def node107 : MidTree 4 := .split 0 12 node106 node0

private def node108 : MidTree 4 := .endState node107

private def node109 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node108]

private def node110 : MidTree 4 := .endState node109

private def node111 : MidTree 4 := .split 1 4 node101 node101

private def node112 : MidTree 4 := .split 2 7 node111 node111

private def node113 : MidTree 4 := .split 2 7 node101 node101

private def node114 : MidTree 4 := .split 1 8 node112 node113

private def node115 : MidTree 4 := .split 3 18 node114 node0

private def node116 : MidTree 4 := .endState node115

private def node117 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, .empty]

private def node118 : MidTree 4 := .split 2 3 node37 node37

private def node119 : MidTree 4 := .split 2 5 node118 node37

private def node120 : MidTree 4 := .split 3 10 node117 node119

private def node121 : MidTree 4 := .split 2 13 node37 node37

private def node122 : MidTree 4 := .split 3 10 node2 node121

private def node123 : MidTree 4 := .split 2 9 node120 node122

private def node124 : MidTree 4 := .split 3 15 node123 node0

private def node125 : MidTree 4 := .midState node124

private def node126 : MidTree 4 := .midState node2

private def node127 : MidTree 4 := .ask 3 ![node125, .empty, node9, node126]

private def node128 : MidTree 4 := .endState node127

private def node129 : MidTree 4 := .ask 1 ![node116, node128, node58, .empty]

private def node130 : MidTree 4 := .split 2 5 node101 node101

private def node131 : MidTree 4 := .split 1 7 node130 node130

private def node132 : MidTree 4 := .split 3 18 node131 node0

private def node133 : MidTree 4 := .split 2 13 node101 node101

private def node134 : MidTree 4 := .split 1 7 node133 node133

private def node135 : MidTree 4 := .split 3 18 node134 node0

private def node136 : MidTree 4 := .split 2 9 node132 node135

private def node137 : MidTree 4 := .endState node136

private def node138 : MidTree 4 := .ask 1 ![node137, .empty, node83, .empty]

private def node139 : MidTree 4 := .split 1 6 node33 node138

private def node140 : MidTree 4 := .split 0 1 node139 node0

private def node141 : MidTree 4 := .split 1 7 node113 node113

private def node142 : MidTree 4 := .split 3 18 node141 node0

private def node143 : MidTree 4 := .endState node142

private def node144 : MidTree 4 := .endState node71

private def node145 : MidTree 4 := .ask 8 ![.empty, .empty, node144, .empty]

private def node146 : MidTree 4 := .endState node145

private def node147 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node146]

private def node148 : MidTree 4 := .endState node147

private def node149 : MidTree 4 := .split 0 2 node15 node0

private def node150 : MidTree 4 := .midState node149

private def node151 : MidTree 4 := .split 1 9 node7 node150

private def node152 : MidTree 4 := .split 3 14 node151 node1

private def node153 : MidTree 4 := .split 2 15 node102 node152

private def node154 : MidTree 4 := .split 1 7 node148 node153

private def node155 : MidTree 4 := .split 3 18 node154 node1

private def node156 : MidTree 4 := .split 2 11 node143 node155

private def node157 : MidTree 4 := .ask 1 ![node156, .empty, .empty, .empty]

private def node158 : MidTree 4 := .split 1 6 node33 node157

private def node159 : MidTree 4 := .split 0 1 node158 node0

private def node160 : MidTree 4 := .split 2 9 node140 node159

private def node161 : MidTree 4 := .split 0 3 node160 node0

private def node162 : MidTree 4 := .split 1 10 node130 node130

private def node163 : MidTree 4 := .split 3 18 node162 node0

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .split 3 18 node149 node149

private def node166 : MidTree 4 := .split 1 11 node165 node165

private def node167 : MidTree 4 := .split 1 11 node149 node149

private def node168 : MidTree 4 := .split 3 20 node166 node167

private def node169 : MidTree 4 := .midState node168

private def node170 : MidTree 4 := .split 2 15 node102 node169

private def node171 : MidTree 4 := .split 1 10 node7 node170

private def node172 : MidTree 4 := .split 3 18 node171 node1

private def node173 : MidTree 4 := .split 2 10 node164 node172

private def node174 : MidTree 4 := .ask 1 ![node173, .empty, node58, .empty]

private def node175 : MidTree 4 := .split 1 8 node161 node174

private def node176 : MidTree 4 := .split 2 6 node129 node175

private def node177 : MidTree 4 := .split 0 6 node176 node0

private def node178 : MidTree 4 := .split 1 12 node101 node101

private def node179 : MidTree 4 := .split 2 5 node178 node178

private def node180 : MidTree 4 := .split 1 16 node179 node130

private def node181 : MidTree 4 := .split 3 18 node180 node0

private def node182 : MidTree 4 := .endState node181

private def node183 : MidTree 4 := .endState node178

private def node184 : MidTree 4 := .split 1 12 node165 node165

private def node185 : MidTree 4 := .split 1 12 node149 node149

private def node186 : MidTree 4 := .split 3 20 node184 node185

private def node187 : MidTree 4 := .split 3 20 node165 node149

private def node188 : MidTree 4 := .split 1 14 node186 node187

private def node189 : MidTree 4 := .midState node188

private def node190 : MidTree 4 := .split 2 15 node183 node189

private def node191 : MidTree 4 := .split 1 16 node165 node165

private def node192 : MidTree 4 := .split 1 16 node149 node149

private def node193 : MidTree 4 := .split 3 20 node191 node192

private def node194 : MidTree 4 := .split 1 18 node193 node187

private def node195 : MidTree 4 := .midState node194

private def node196 : MidTree 4 := .split 2 15 node102 node195

private def node197 : MidTree 4 := .split 1 16 node190 node196

private def node198 : MidTree 4 := .split 3 18 node197 node1

private def node199 : MidTree 4 := .split 2 10 node182 node198

private def node200 : MidTree 4 := .ask 7 ![node38, node56, .empty, node3]

private def node201 : MidTree 4 := .endState node200

private def node202 : MidTree 4 := .ask 1 ![node199, .empty, node201, .empty]

private def node203 : MidTree 4 := .split 1 12 node177 node202

private def node204 : MidTree 4 := .split 2 9 node101 node101

private def node205 : MidTree 4 := .split 1 7 node204 node204

private def node206 : MidTree 4 := .split 3 18 node205 node0

private def node207 : MidTree 4 := .endState node206

private def node208 : MidTree 4 := .split 2 17 node102 node152

private def node209 : MidTree 4 := .split 1 7 node148 node208

private def node210 : MidTree 4 := .split 3 18 node209 node1

private def node211 : MidTree 4 := .split 2 13 node207 node210

private def node212 : MidTree 4 := .ask 1 ![node211, .empty, .empty, .empty]

private def node213 : MidTree 4 := .split 1 6 node33 node212

private def node214 : MidTree 4 := .split 0 1 node213 node0

private def node215 : MidTree 4 := .ask 3 ![.empty, node32, .empty, .empty]

private def node216 : MidTree 4 := .split 2 14 node214 node215

private def node217 : MidTree 4 := .split 0 3 node216 node0

private def node218 : MidTree 4 := .split 2 14 node16 node16

private def node219 : MidTree 4 := .split 0 3 node218 node0

private def node220 : MidTree 4 := .split 1 8 node217 node219

private def node221 : MidTree 4 := .ask 3 ![node54, node32, .empty, .empty]

private def node222 : MidTree 4 := .split 2 16 node220 node221

private def node223 : MidTree 4 := .split 0 6 node222 node0

private def node224 : MidTree 4 := .split 2 14 node16 node45

private def node225 : MidTree 4 := .split 1 16 node224 node224

private def node226 : MidTree 4 := .split 0 3 node225 node0

private def node227 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node228 : MidTree 4 := .split 2 16 node226 node227

private def node229 : MidTree 4 := .split 0 6 node228 node0

private def node230 : MidTree 4 := .split 1 12 node223 node229

private def node231 : MidTree 4 := .split 2 11 node203 node230

private def node232 : MidTree 4 := .endState node231

private def node233 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node232]

private def node234 : MidTree 4 := .split 2 17 node16 node16

private def node235 : MidTree 4 := .split 1 12 node234 node234

private def node236 : MidTree 4 := .split 0 3 node235 node0

private def node237 : MidTree 4 := .split 2 23 node16 node16

private def node238 : MidTree 4 := .split 1 12 node237 node237

private def node239 : MidTree 4 := .split 0 3 node238 node0

private def node240 : MidTree 4 := .split 2 20 node236 node239

private def node241 : MidTree 4 := .split 0 6 node240 node0

private def node242 : MidTree 4 := .split 2 13 node233 node241

private def node243 : MidTree 4 := .split 0 12 node242 node0

private def node244 : MidTree 4 := .endState node243

private def node245 : MidTree 4 := .ask 8 ![node81, .empty, node110, node244]

private def node246 : MidTree 4 := .endState node245

private def node247 : MidTree 4 := .ask 6 ![node77, node246, node3, .empty]

private def node248 : MidTree 4 := .endState node247

private def node249 : MidTree 4 := .ask 0 ![node68, .empty, .empty, node248]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 13 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 13)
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
private theorem piece0 : checked node36 8 (some (0,![(0,1),(1,25),(1,26),(0,26)])) ![(0,1),(2,2),(1,26),(0,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node44 8 (some (0,![(0,1),(1,25),(1,26),(0,26)])) ![(0,1),(1,25),(2,2),(0,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node66 8 (some (0,![(0,1),(1,25),(1,26),(0,26)])) ![(0,1),(1,25),(1,26),(2,2)] := by decide

private theorem piece3 : checked node67 9 none ![(0,0),(1,25),(1,26),(0,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)

private theorem piece4 : checked node68 9 (some (0,![(0,25),(1,25),(1,26),(0,26)])) ![(0,0),(1,25),(1,26),(0,26)] := endPiece (transfer piece3 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece5 : checked node77 8 (some (0,![(0,25),(1,25),(1,26),(0,7)])) ![(12,12),(1,25),(1,26),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node81 7 (some (0,![(0,25),(11,15),(1,26),(0,17)])) ![(16,16),(9,15),(1,26),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node94 6 none ![(0,12),(5,12),(9,16),(26,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node99 6 none ![(0,12),(5,12),(17,23),(26,26)] := by decide

private theorem piece9 : checked node100 6 none ![(0,12),(5,12),(9,23),(26,26)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece10 : checked node105 6 none ![(0,12),(13,21),(9,23),(26,26)] := by decide

private theorem piece11 : checked node106 6 none ![(0,12),(5,21),(9,23),(26,26)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece12 : checked node0 6 none ![(13,25),(5,21),(9,23),(26,26)] := by decide

private theorem piece13 : checked node107 6 none ![(0,25),(5,21),(9,23),(26,26)] := splitPiece (transfer piece11 (by decide) (by decide)) (transfer piece12 (by decide) (by decide))

private theorem piece14 : checked node108 6 (some (0,![(0,25),(5,21),(13,21),(0,26)])) ![(0,25),(5,21),(9,23),(26,26)] := endPiece (transfer piece13 (by decide) (by decide))

private theorem piece15 : checked node109 7 none ![(0,25),(9,15),(16,16),(0,23)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece14 (by decide) (by decide)

private theorem piece16 : checked node110 7 (some (0,![(0,25),(11,15),(1,26),(0,17)])) ![(0,25),(9,15),(16,16),(0,23)] := endPiece (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node129 6 none ![(0,6),(5,12),(1,6),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node140 6 none ![(0,3),(5,8),(7,9),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node159 6 none ![(0,3),(5,8),(10,11),(22,22)] := by decide

private theorem piece20 : checked node160 6 none ![(0,3),(5,8),(7,11),(22,22)] := splitPiece (transfer piece18 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece21 : checked node0 6 none ![(4,6),(5,8),(7,11),(22,22)] := by decide

private theorem piece22 : checked node161 6 none ![(0,6),(5,8),(7,11),(22,22)] := splitPiece (transfer piece20 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node174 6 none ![(0,6),(9,12),(7,11),(22,22)] := by decide

private theorem piece24 : checked node175 6 none ![(0,6),(5,12),(7,11),(22,22)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece23 (by decide) (by decide))

private theorem piece25 : checked node176 6 none ![(0,6),(5,12),(1,11),(22,22)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece26 : checked node0 6 none ![(7,13),(5,12),(1,11),(22,22)] := by decide

private theorem piece27 : checked node177 6 none ![(0,13),(5,12),(1,11),(22,22)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece28 : checked node182 5 (some (0,![(0,15),(11,25),(1,15),(17,26)])) ![(2,2),(9,25),(1,10),(11,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node198 5 (some (0,![(0,15),(11,25),(1,15),(17,26)])) ![(2,2),(9,25),(11,21),(11,26)] := by decide

private theorem piece30 : checked node199 5 (some (0,![(0,15),(11,25),(1,15),(17,26)])) ![(2,2),(9,25),(1,21),(11,26)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node201 5 (some (0,![(0,15),(11,25),(1,15),(17,26)])) ![(0,15),(9,25),(2,2),(11,26)] := by decide

private theorem piece32 : checked node202 6 none ![(0,13),(13,21),(1,11),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece30 (by decide) (by decide)
  · trivial
  · exact transfer piece31 (by decide) (by decide)
  · trivial

private theorem piece33 : checked node203 6 none ![(0,13),(5,21),(1,11),(22,22)] := splitPiece (transfer piece27 (by decide) (by decide)) (transfer piece32 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece34 : checked node217 6 none ![(0,6),(5,8),(12,16),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece35 : checked node219 6 none ![(0,6),(9,12),(12,16),(22,22)] := by decide

private theorem piece36 : checked node220 6 none ![(0,6),(5,12),(12,16),(22,22)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece37 : checked node221 6 none ![(0,6),(5,12),(17,21),(22,22)] := by decide

private theorem piece38 : checked node222 6 none ![(0,6),(5,12),(12,21),(22,22)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece39 : checked node0 6 none ![(7,13),(5,12),(12,21),(22,22)] := by decide

private theorem piece40 : checked node223 6 none ![(0,13),(5,12),(12,21),(22,22)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece41 : checked node229 6 none ![(0,13),(13,21),(12,21),(22,22)] := by decide

private theorem piece42 : checked node230 6 none ![(0,13),(5,21),(12,21),(22,22)] := splitPiece (transfer piece40 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

private theorem piece43 : checked node231 6 none ![(0,13),(5,21),(1,21),(22,22)] := splitPiece (transfer piece33 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node232 6 (some (0,![(0,13),(5,21),(1,17),(11,21)])) ![(0,13),(5,21),(1,21),(22,22)] := endPiece (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node233 7 none ![(0,12),(9,15),(1,13),(16,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece44 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece46 : checked node241 7 none ![(0,12),(9,15),(14,26),(16,16)] := by decide

private theorem piece47 : checked node242 7 none ![(0,12),(9,15),(1,26),(16,16)] := splitPiece (transfer piece45 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece48 : checked node0 7 none ![(13,25),(9,15),(1,26),(16,16)] := by decide

private theorem piece49 : checked node243 7 none ![(0,25),(9,15),(1,26),(16,16)] := splitPiece (transfer piece47 (by decide) (by decide)) (transfer piece48 (by decide) (by decide))

private theorem piece50 : checked node244 7 (some (0,![(0,25),(11,15),(1,26),(0,17)])) ![(0,25),(9,15),(1,26),(16,16)] := endPiece (transfer piece49 (by decide) (by decide))

private theorem piece51 : checked node245 8 none ![(0,25),(12,12),(1,26),(0,11)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece6 (by decide) (by decide)
  · trivial
  · exact transfer piece16 (by decide) (by decide)
  · exact transfer piece50 (by decide) (by decide)

private theorem piece52 : checked node246 8 (some (0,![(0,25),(1,25),(1,26),(0,7)])) ![(0,25),(12,12),(1,26),(0,11)] := endPiece (transfer piece51 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece53 : checked node3 8 (some (0,![(0,25),(1,25),(1,26),(0,7)])) ![(0,25),(1,25),(12,12),(0,11)] := by decide

private theorem piece54 : checked node247 9 none ![(0,25),(1,25),(1,26),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece5 (by decide) (by decide)
  · exact transfer piece52 (by decide) (by decide)
  · exact transfer piece53 (by decide) (by decide)
  · trivial

private theorem piece55 : checked node248 9 (some (0,![(0,25),(1,25),(1,26),(0,26)])) ![(0,25),(1,25),(1,26),(0,0)] := endPiece (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node249 10 none ![(0,25),(1,25),(1,26),(0,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece4 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece55 (by decide) (by decide)

private theorem dead : checked node249 10 none (cap) := transfer piece56 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![122,318,630,1004] : Fin 4 → ℝ) i) : 2*L ≤ 2136*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<13) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node249 10 dead T (h.shift n0)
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
    U<(534/61:ℝ)*a ∨ U<(178/53:ℝ)*b ∨ U<(178/105:ℝ)*c ∨ U<(267/251:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/2136) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossOffset61

end Patrolling
