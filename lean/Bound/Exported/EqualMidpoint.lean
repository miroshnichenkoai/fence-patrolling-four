import Bound.MidpointCertificate

namespace Patrolling

private def node0 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node1]

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, .empty]

private def node5 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, .empty]

private def node6 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node7 : MidTree 4 := .split 2 19 node5 node6

private def node8 : MidTree 4 := .split 2 13 node4 node7

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node9]

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, .empty]

private def node13 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, node1]

private def node14 : MidTree 4 := .endState node4

private def node15 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node14]

private def node16 : MidTree 4 := .split 0 4 node13 node15

private def node17 : MidTree 4 := .split 3 6 node12 node16

private def node18 : MidTree 4 := .split 0 9 node17 node2

private def node19 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node20 : MidTree 4 := .split 0 4 node13 node19

private def node21 : MidTree 4 := .split 3 20 node20 node20

private def node22 : MidTree 4 := .split 0 9 node21 node19

private def node23 : MidTree 4 := .split 3 13 node18 node22

private def node24 : MidTree 4 := .endState node23

private def node25 : MidTree 4 := .ask 4 ![node11, .empty, node24, node1]

private def node26 : MidTree 4 := .endState node25

private def node27 : MidTree 4 := .ask 4 ![node3, node24, .empty, node1]

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .ask 2 ![node3, node26, node28, node1]

private def node30 : MidTree 4 := .midState node19

private def node31 : MidTree 4 := .midState node0

private def node32 : MidTree 4 := .ask 10 ![.empty, .empty, node31, .empty]

private def node33 : MidTree 4 := .endState node32

private def node34 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node33]

private def node35 : MidTree 4 := .endState node34

private def node36 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, .empty]

private def node37 : MidTree 4 := .split 2 22 node0 node4

private def node38 : MidTree 4 := .split 0 6 node37 node37

private def node39 : MidTree 4 := .split 2 18 node36 node38

private def node40 : MidTree 4 := .endState node39

private def node41 : MidTree 4 := .endState node19

private def node42 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, node41]

private def node43 : MidTree 4 := .split 2 22 node0 node42

private def node44 : MidTree 4 := .split 1 8 node43 node43

private def node45 : MidTree 4 := .split 3 6 node44 node44

private def node46 : MidTree 4 := .split 2 17 node0 node45

private def node47 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node41]

private def node48 : MidTree 4 := .split 2 22 node47 node42

private def node49 : MidTree 4 := .split 1 8 node48 node48

private def node50 : MidTree 4 := .split 3 19 node49 node19

private def node51 : MidTree 4 := .split 2 17 node2 node50

private def node52 : MidTree 4 := .split 3 12 node46 node51

private def node53 : MidTree 4 := .endState node52

private def node54 : MidTree 4 := .ask 7 ![node53, .empty, node3, node41]

private def node55 : MidTree 4 := .midState node54

private def node56 : MidTree 4 := .split 0 12 node40 node55

private def node57 : MidTree 4 := .ask 2 ![node35, .empty, .empty, node56]

private def node58 : MidTree 4 := .endState node57

private def node59 : MidTree 4 := .ask 4 ![node30, node58, .empty, .empty]

private def node60 : MidTree 4 := .endState node59

private def node61 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node60]

private def node62 : MidTree 4 := .endState node61

private def node63 : MidTree 4 := .endState node5

private def node64 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node63]

private def node65 : MidTree 4 := .endState node64

private def node66 : MidTree 4 := .endState node12

private def node67 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node66]

private def node68 : MidTree 4 := .split 0 6 node13 node67

private def node69 : MidTree 4 := .split 3 6 node12 node68

private def node70 : MidTree 4 := .split 0 12 node69 node2

private def node71 : MidTree 4 := .split 0 6 node13 node19

private def node72 : MidTree 4 := .split 0 12 node71 node19

private def node73 : MidTree 4 := .split 3 13 node70 node72

private def node74 : MidTree 4 := .endState node73

private def node75 : MidTree 4 := .ask 4 ![node65, node74, .empty, node1]

private def node76 : MidTree 4 := .endState node75

private def node77 : MidTree 4 := .split 0 1 node37 node37

private def node78 : MidTree 4 := .split 1 6 node77 node77

private def node79 : MidTree 4 := .split 2 23 node78 node4

private def node80 : MidTree 4 := .split 0 4 node37 node37

private def node81 : MidTree 4 := .split 1 6 node80 node80

private def node82 : MidTree 4 := .split 2 23 node81 node4

private def node83 : MidTree 4 := .split 0 2 node79 node82

private def node84 : MidTree 4 := .split 1 10 node37 node37

private def node85 : MidTree 4 := .split 0 1 node84 node84

private def node86 : MidTree 4 := .split 2 23 node85 node4

private def node87 : MidTree 4 := .split 0 4 node84 node84

private def node88 : MidTree 4 := .split 2 23 node87 node4

private def node89 : MidTree 4 := .split 0 2 node86 node88

private def node90 : MidTree 4 := .split 1 8 node83 node89

private def node91 : MidTree 4 := .split 2 20 node5 node90

private def node92 : MidTree 4 := .split 0 7 node37 node37

private def node93 : MidTree 4 := .split 1 6 node92 node92

private def node94 : MidTree 4 := .split 2 23 node93 node4

private def node95 : MidTree 4 := .split 0 10 node37 node37

private def node96 : MidTree 4 := .split 1 6 node95 node95

private def node97 : MidTree 4 := .split 2 23 node96 node4

private def node98 : MidTree 4 := .split 0 8 node94 node97

private def node99 : MidTree 4 := .split 0 7 node84 node84

private def node100 : MidTree 4 := .split 2 23 node99 node4

private def node101 : MidTree 4 := .split 0 10 node84 node84

private def node102 : MidTree 4 := .split 2 23 node101 node4

private def node103 : MidTree 4 := .split 0 8 node100 node102

private def node104 : MidTree 4 := .split 1 8 node98 node103

private def node105 : MidTree 4 := .split 2 20 node5 node104

private def node106 : MidTree 4 := .split 0 5 node91 node105

private def node107 : MidTree 4 := .split 2 14 node4 node106

private def node108 : MidTree 4 := .endState node107

private def node109 : MidTree 4 := .endState node36

private def node110 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node109]

private def node111 : MidTree 4 := .split 1 4 node37 node37

private def node112 : MidTree 4 := .split 3 1 node111 node111

private def node113 : MidTree 4 := .split 2 23 node112 node4

private def node114 : MidTree 4 := .split 1 7 node37 node37

private def node115 : MidTree 4 := .split 3 1 node114 node114

private def node116 : MidTree 4 := .split 2 23 node115 node4

private def node117 : MidTree 4 := .split 1 5 node113 node116

private def node118 : MidTree 4 := .split 1 4 node43 node43

private def node119 : MidTree 4 := .split 2 23 node118 node12

private def node120 : MidTree 4 := .split 1 7 node43 node43

private def node121 : MidTree 4 := .split 2 23 node120 node12

private def node122 : MidTree 4 := .split 1 5 node119 node121

private def node123 : MidTree 4 := .split 3 3 node117 node122

private def node124 : MidTree 4 := .split 3 1 node84 node84

private def node125 : MidTree 4 := .split 3 1 node37 node37

private def node126 : MidTree 4 := .split 1 11 node124 node125

private def node127 : MidTree 4 := .split 2 23 node126 node4

private def node128 : MidTree 4 := .split 1 10 node43 node43

private def node129 : MidTree 4 := .split 1 11 node128 node43

private def node130 : MidTree 4 := .split 2 23 node129 node12

private def node131 : MidTree 4 := .split 3 3 node127 node130

private def node132 : MidTree 4 := .split 1 8 node123 node131

private def node133 : MidTree 4 := .split 3 9 node118 node118

private def node134 : MidTree 4 := .split 2 23 node133 node42

private def node135 : MidTree 4 := .split 3 9 node120 node120

private def node136 : MidTree 4 := .split 2 23 node135 node42

private def node137 : MidTree 4 := .split 1 5 node134 node136

private def node138 : MidTree 4 := .split 3 9 node129 node129

private def node139 : MidTree 4 := .split 2 23 node138 node42

private def node140 : MidTree 4 := .split 1 8 node137 node139

private def node141 : MidTree 4 := .split 3 6 node132 node140

private def node142 : MidTree 4 := .split 2 20 node0 node141

private def node143 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node31]

private def node144 : MidTree 4 := .split 1 4 node48 node48

private def node145 : MidTree 4 := .split 3 14 node144 node19

private def node146 : MidTree 4 := .split 2 23 node145 node42

private def node147 : MidTree 4 := .split 1 7 node48 node48

private def node148 : MidTree 4 := .split 3 14 node147 node19

private def node149 : MidTree 4 := .split 2 23 node148 node42

private def node150 : MidTree 4 := .split 1 5 node146 node149

private def node151 : MidTree 4 := .split 3 16 node150 node19

private def node152 : MidTree 4 := .split 1 10 node48 node48

private def node153 : MidTree 4 := .split 3 14 node152 node19

private def node154 : MidTree 4 := .split 3 14 node48 node19

private def node155 : MidTree 4 := .split 1 11 node153 node154

private def node156 : MidTree 4 := .split 2 23 node155 node42

private def node157 : MidTree 4 := .split 3 16 node156 node19

private def node158 : MidTree 4 := .split 1 8 node151 node157

private def node159 : MidTree 4 := .split 3 19 node158 node19

private def node160 : MidTree 4 := .split 2 20 node143 node159

private def node161 : MidTree 4 := .split 3 12 node142 node160

private def node162 : MidTree 4 := .split 2 13 node110 node161

private def node163 : MidTree 4 := .endState node162

private def node164 : MidTree 4 := .ask 7 ![node163, .empty, node3, node41]

private def node165 : MidTree 4 := .midState node164

private def node166 : MidTree 4 := .split 0 11 node108 node165

private def node167 : MidTree 4 := .ask 2 ![node35, .empty, node76, node166]

private def node168 : MidTree 4 := .endState node167

private def node169 : MidTree 4 := .endState node110

private def node170 : MidTree 4 := .ask 2 ![node169, .empty, .empty, node14]

private def node171 : MidTree 4 := .split 1 8 node13 node170

private def node172 : MidTree 4 := .split 0 1 node171 node171

private def node173 : MidTree 4 := .split 3 11 node0 node172

private def node174 : MidTree 4 := .ask 2 ![node65, .empty, .empty, node66]

private def node175 : MidTree 4 := .split 1 9 node173 node174

private def node176 : MidTree 4 := .split 3 11 node0 node171

private def node177 : MidTree 4 := .split 1 9 node176 node174

private def node178 : MidTree 4 := .split 0 2 node175 node177

private def node179 : MidTree 4 := .split 3 15 node172 node172

private def node180 : MidTree 4 := .split 1 9 node179 node174

private def node181 : MidTree 4 := .split 3 15 node171 node171

private def node182 : MidTree 4 := .split 1 9 node181 node174

private def node183 : MidTree 4 := .split 0 2 node180 node182

private def node184 : MidTree 4 := .split 3 13 node178 node183

private def node185 : MidTree 4 := .split 0 4 node184 node67

private def node186 : MidTree 4 := .split 1 6 node16 node185

private def node187 : MidTree 4 := .ask 2 ![node169, .empty, .empty, .empty]

private def node188 : MidTree 4 := .split 1 8 node13 node187

private def node189 : MidTree 4 := .split 0 1 node188 node188

private def node190 : MidTree 4 := .split 3 20 node189 node189

private def node191 : MidTree 4 := .ask 2 ![node65, .empty, .empty, .empty]

private def node192 : MidTree 4 := .split 1 9 node190 node191

private def node193 : MidTree 4 := .split 3 20 node188 node188

private def node194 : MidTree 4 := .split 1 9 node193 node191

private def node195 : MidTree 4 := .split 0 2 node192 node194

private def node196 : MidTree 4 := .split 3 24 node189 node189

private def node197 : MidTree 4 := .split 1 9 node196 node191

private def node198 : MidTree 4 := .split 3 24 node188 node188

private def node199 : MidTree 4 := .split 1 9 node198 node191

private def node200 : MidTree 4 := .split 0 2 node197 node199

private def node201 : MidTree 4 := .split 3 22 node195 node200

private def node202 : MidTree 4 := .split 0 4 node201 node19

private def node203 : MidTree 4 := .split 1 6 node20 node202

private def node204 : MidTree 4 := .split 3 17 node186 node203

private def node205 : MidTree 4 := .split 0 9 node204 node2

private def node206 : MidTree 4 := .ask 2 ![node3, .empty, .empty, node1]

private def node207 : MidTree 4 := .split 1 11 node205 node206

private def node208 : MidTree 4 := .endState node207

private def node209 : MidTree 4 := .ask 4 ![node30, node168, node208, .empty]

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .ask 11 ![.empty, .empty, node62, node210]

private def node212 : MidTree 4 := .ask 3 ![node30, .empty, .empty, .empty]

private def node213 : MidTree 4 := .endState node212

private def node214 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node213]

private def node215 : MidTree 4 := .endState node214

private def node216 : MidTree 4 := .endState node143

private def node217 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node1]

private def node218 : MidTree 4 := .split 0 3 node217 node2

private def node219 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, node1]

private def node220 : MidTree 4 := .split 1 18 node218 node219

private def node221 : MidTree 4 := .split 3 7 node0 node220

private def node222 : MidTree 4 := .split 0 6 node221 node2

private def node223 : MidTree 4 := .split 0 3 node217 node19

private def node224 : MidTree 4 := .split 1 18 node223 node219

private def node225 : MidTree 4 := .split 3 20 node224 node224

private def node226 : MidTree 4 := .split 0 6 node225 node19

private def node227 : MidTree 4 := .split 3 13 node222 node226

private def node228 : MidTree 4 := .endState node227

private def node229 : MidTree 4 := .ask 2 ![node216, .empty, node228, node1]

private def node230 : MidTree 4 := .midState node229

private def node231 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node232 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node233 : MidTree 4 := .split 0 4 node232 node19

private def node234 : MidTree 4 := .split 2 15 node233 node233

private def node235 : MidTree 4 := .split 1 16 node234 node234

private def node236 : MidTree 4 := .split 0 2 node231 node235

private def node237 : MidTree 4 := .split 1 16 node233 node233

private def node238 : MidTree 4 := .split 0 2 node231 node237

private def node239 : MidTree 4 := .split 2 17 node236 node238

private def node240 : MidTree 4 := .split 0 2 node231 node234

private def node241 : MidTree 4 := .split 0 2 node231 node233

private def node242 : MidTree 4 := .split 2 17 node240 node241

private def node243 : MidTree 4 := .split 1 18 node239 node242

private def node244 : MidTree 4 := .split 0 5 node243 node19

private def node245 : MidTree 4 := .split 2 23 node237 node237

private def node246 : MidTree 4 := .split 0 2 node231 node245

private def node247 : MidTree 4 := .split 2 23 node233 node233

private def node248 : MidTree 4 := .split 0 2 node231 node247

private def node249 : MidTree 4 := .split 1 18 node246 node248

private def node250 : MidTree 4 := .split 0 5 node249 node19

private def node251 : MidTree 4 := .split 2 20 node244 node250

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .split 2 13 node230 node252

private def node254 : MidTree 4 := .ask 11 ![.empty, .empty, node215, node253]

private def node255 : MidTree 4 := .endState node254

private def node256 : MidTree 4 := .ask 9 ![.empty, node255, node31, .empty]

private def node257 : MidTree 4 := .endState node256

private def node258 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node257]

private def node259 : MidTree 4 := .endState node258

private def node260 : MidTree 4 := .endState node47

private def node261 : MidTree 4 := .ask 11 ![.empty, .empty, node260, node41]

private def node262 : MidTree 4 := .ask 11 ![.empty, .empty, node260, .empty]

private def node263 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, node41]

private def node264 : MidTree 4 := .split 1 18 node262 node263

private def node265 : MidTree 4 := .split 3 1 node264 node264

private def node266 : MidTree 4 := .split 2 24 node265 node265

private def node267 : MidTree 4 := .split 1 19 node266 node263

private def node268 : MidTree 4 := .split 2 24 node264 node264

private def node269 : MidTree 4 := .split 1 19 node268 node263

private def node270 : MidTree 4 := .split 3 3 node267 node269

private def node271 : MidTree 4 := .split 1 21 node270 node263

private def node272 : MidTree 4 := .split 2 21 node0 node271

private def node273 : MidTree 4 := .split 1 18 node261 node263

private def node274 : MidTree 4 := .split 3 8 node264 node273

private def node275 : MidTree 4 := .split 2 24 node274 node274

private def node276 : MidTree 4 := .split 1 19 node275 node263

private def node277 : MidTree 4 := .split 2 24 node273 node273

private def node278 : MidTree 4 := .split 1 19 node277 node263

private def node279 : MidTree 4 := .split 3 10 node276 node278

private def node280 : MidTree 4 := .split 1 21 node279 node263

private def node281 : MidTree 4 := .split 2 21 node47 node280

private def node282 : MidTree 4 := .split 3 6 node272 node281

private def node283 : MidTree 4 := .split 1 16 node261 node282

private def node284 : MidTree 4 := .split 2 16 node2 node283

private def node285 : MidTree 4 := .endState node284

private def node286 : MidTree 4 := .split 2 20 node0 node263

private def node287 : MidTree 4 := .split 2 20 node143 node263

private def node288 : MidTree 4 := .split 3 6 node286 node287

private def node289 : MidTree 4 := .split 2 13 node2 node288

private def node290 : MidTree 4 := .split 3 13 node289 node19

private def node291 : MidTree 4 := .endState node290

private def node292 : MidTree 4 := .ask 9 ![.empty, node291, node3, node41]

private def node293 : MidTree 4 := .endState node292

private def node294 : MidTree 4 := .split 0 4 node217 node2

private def node295 : MidTree 4 := .split 1 18 node294 node13

private def node296 : MidTree 4 := .split 3 7 node0 node295

private def node297 : MidTree 4 := .split 0 8 node296 node2

private def node298 : MidTree 4 := .split 0 4 node217 node19

private def node299 : MidTree 4 := .split 1 18 node298 node13

private def node300 : MidTree 4 := .split 3 20 node299 node299

private def node301 : MidTree 4 := .split 0 8 node300 node19

private def node302 : MidTree 4 := .split 3 13 node297 node301

private def node303 : MidTree 4 := .endState node302

private def node304 : MidTree 4 := .ask 2 ![node216, .empty, node303, node1]

private def node305 : MidTree 4 := .midState node304

private def node306 : MidTree 4 := .split 2 17 node237 node237

private def node307 : MidTree 4 := .split 0 2 node231 node306

private def node308 : MidTree 4 := .split 2 17 node233 node233

private def node309 : MidTree 4 := .split 0 2 node231 node308

private def node310 : MidTree 4 := .split 1 18 node307 node309

private def node311 : MidTree 4 := .split 2 20 node310 node249

private def node312 : MidTree 4 := .split 0 5 node311 node19

private def node313 : MidTree 4 := .endState node312

private def node314 : MidTree 4 := .split 2 14 node305 node313

private def node315 : MidTree 4 := .split 0 11 node314 node41

private def node316 : MidTree 4 := .ask 11 ![node293, .empty, node215, node315]

private def node317 : MidTree 4 := .endState node316

private def node318 : MidTree 4 := .ask 9 ![node285, node317, node31, .empty]

private def node319 : MidTree 4 := .endState node318

private def node320 : MidTree 4 := .ask 0 ![node259, .empty, .empty, node319]

private def node321 : MidTree 4 := .split 1 13 node211 node320

private def node322 : MidTree 4 := .split 2 13 node29 node321

private def node323 : MidTree 4 := .split 2 23 node265 node265

private def node324 : MidTree 4 := .split 1 16 node262 node323

private def node325 : MidTree 4 := .split 2 23 node264 node264

private def node326 : MidTree 4 := .split 1 16 node262 node325

private def node327 : MidTree 4 := .split 3 3 node324 node326

private def node328 : MidTree 4 := .split 1 19 node327 node263

private def node329 : MidTree 4 := .split 2 20 node0 node328

private def node330 : MidTree 4 := .split 2 23 node274 node274

private def node331 : MidTree 4 := .split 1 16 node261 node330

private def node332 : MidTree 4 := .split 2 23 node273 node273

private def node333 : MidTree 4 := .split 1 16 node261 node332

private def node334 : MidTree 4 := .split 3 10 node331 node333

private def node335 : MidTree 4 := .split 1 19 node334 node263

private def node336 : MidTree 4 := .split 2 20 node143 node335

private def node337 : MidTree 4 := .split 3 6 node329 node336

private def node338 : MidTree 4 := .split 1 13 node261 node337

private def node339 : MidTree 4 := .split 2 13 node2 node338

private def node340 : MidTree 4 := .split 3 13 node339 node19

private def node341 : MidTree 4 := .endState node340

private def node342 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node30]

private def node343 : MidTree 4 := .endState node342

private def node344 : MidTree 4 := .ask 11 ![.empty, .empty, node343, .empty]

private def node345 : MidTree 4 := .split 0 10 node263 node344

private def node346 : MidTree 4 := .split 3 1 node345 node345

private def node347 : MidTree 4 := .split 0 11 node346 node262

private def node348 : MidTree 4 := .split 2 23 node347 node347

private def node349 : MidTree 4 := .split 0 11 node345 node262

private def node350 : MidTree 4 := .split 2 23 node349 node349

private def node351 : MidTree 4 := .split 3 3 node348 node350

private def node352 : MidTree 4 := .split 0 13 node351 node262

private def node353 : MidTree 4 := .split 2 20 node5 node352

private def node354 : MidTree 4 := .ask 11 ![.empty, .empty, node343, node41]

private def node355 : MidTree 4 := .split 0 10 node263 node354

private def node356 : MidTree 4 := .split 3 8 node345 node355

private def node357 : MidTree 4 := .split 0 11 node356 node261

private def node358 : MidTree 4 := .split 2 23 node357 node357

private def node359 : MidTree 4 := .split 0 11 node355 node261

private def node360 : MidTree 4 := .split 2 23 node359 node359

private def node361 : MidTree 4 := .split 3 10 node358 node360

private def node362 : MidTree 4 := .split 0 13 node361 node261

private def node363 : MidTree 4 := .split 2 20 node143 node362

private def node364 : MidTree 4 := .split 3 6 node353 node363

private def node365 : MidTree 4 := .split 0 17 node364 node288

private def node366 : MidTree 4 := .split 2 13 node2 node365

private def node367 : MidTree 4 := .split 3 13 node366 node19

private def node368 : MidTree 4 := .endState node367

private def node369 : MidTree 4 := .ask 9 ![node341, node368, node3, node41]

private def node370 : MidTree 4 := .split 0 12 node322 node369

private def node371 : MidTree 4 := .ask 0 ![node259, .empty, .empty, .empty]

private def node372 : MidTree 4 := .split 1 13 node211 node371

private def node373 : MidTree 4 := .split 2 13 node29 node372

private def node374 : MidTree 4 := .split 0 12 node373 node19

private def node375 : MidTree 4 := .split 3 13 node370 node374

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified : node375.check 13 ![2,2,2,7] ![1,1,1,4] (equalGuardCells 13) 7 none (equalGuardCells 13) = true := by decide

theorem equal_mid_2227_dead (s : CenteredState 4 13) : ¬ MidSurvives 13 ![2,2,2,7] ![1,1,1,4] (equalGuardCells 13) 7 s := by
  intro h; exact node375.sound _ _ _ _ _ verified h.1 h

end Patrolling
