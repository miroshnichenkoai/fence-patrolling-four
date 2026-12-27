import Bound.MidpointCertificate

namespace Patrolling

private def node0 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 22 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 19 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .split 3 24 node0 node1

private def node7 : MidTree 4 := .split 0 26 node6 node6

private def node8 : MidTree 4 := .split 1 22 node7 node7

private def node9 : MidTree 4 := .split 3 20 node0 node8

private def node10 : MidTree 4 := .split 0 34 node6 node6

private def node11 : MidTree 4 := .split 1 22 node10 node10

private def node12 : MidTree 4 := .split 3 20 node0 node11

private def node13 : MidTree 4 := .split 0 30 node9 node12

private def node14 : MidTree 4 := .split 1 32 node7 node7

private def node15 : MidTree 4 := .split 3 20 node0 node14

private def node16 : MidTree 4 := .split 1 32 node10 node10

private def node17 : MidTree 4 := .split 3 20 node0 node16

private def node18 : MidTree 4 := .split 0 30 node15 node17

private def node19 : MidTree 4 := .split 1 27 node13 node18

private def node20 : MidTree 4 := .split 3 13 node0 node19

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .ask 19 ![.empty, .empty, node21, .empty]

private def node23 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node4]

private def node24 : MidTree 4 := .split 1 29 node22 node23

private def node25 : MidTree 4 := .split 3 21 node0 node1

private def node26 : MidTree 4 := .split 1 22 node25 node25

private def node27 : MidTree 4 := .split 0 30 node26 node26

private def node28 : MidTree 4 := .split 3 25 node27 node1

private def node29 : MidTree 4 := .split 1 32 node25 node25

private def node30 : MidTree 4 := .split 0 30 node29 node29

private def node31 : MidTree 4 := .split 3 25 node30 node1

private def node32 : MidTree 4 := .split 1 27 node28 node31

private def node33 : MidTree 4 := .split 3 16 node0 node32

private def node34 : MidTree 4 := .endState node33

private def node35 : MidTree 4 := .ask 19 ![.empty, .empty, node34, .empty]

private def node36 : MidTree 4 := .split 1 29 node35 node23

private def node37 : MidTree 4 := .split 3 5 node24 node36

private def node38 : MidTree 4 := .split 1 34 node37 node23

private def node39 : MidTree 4 := .split 2 35 node0 node38

private def node40 : MidTree 4 := .split 1 22 node6 node6

private def node41 : MidTree 4 := .split 0 30 node40 node40

private def node42 : MidTree 4 := .split 3 29 node41 node1

private def node43 : MidTree 4 := .split 1 32 node6 node6

private def node44 : MidTree 4 := .split 0 30 node43 node43

private def node45 : MidTree 4 := .split 3 29 node44 node1

private def node46 : MidTree 4 := .split 1 27 node42 node45

private def node47 : MidTree 4 := .split 3 19 node0 node46

private def node48 : MidTree 4 := .endState node47

private def node49 : MidTree 4 := .ask 19 ![.empty, .empty, node48, node4]

private def node50 : MidTree 4 := .split 1 29 node49 node23

private def node51 : MidTree 4 := .split 1 29 node5 node23

private def node52 : MidTree 4 := .split 3 17 node50 node51

private def node53 : MidTree 4 := .split 1 34 node52 node23

private def node54 : MidTree 4 := .split 2 35 node0 node53

private def node55 : MidTree 4 := .split 3 11 node39 node54

private def node56 : MidTree 4 := .split 1 23 node5 node55

private def node57 : MidTree 4 := .split 2 23 node0 node56

private def node58 : MidTree 4 := .split 3 23 node57 node1

private def node59 : MidTree 4 := .endState node58

private def node60 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, .empty]

private def node61 : MidTree 4 := .split 0 14 node25 node25

private def node62 : MidTree 4 := .split 1 30 node61 node61

private def node63 : MidTree 4 := .split 3 25 node62 node1

private def node64 : MidTree 4 := .split 0 26 node25 node25

private def node65 : MidTree 4 := .split 1 30 node64 node64

private def node66 : MidTree 4 := .split 3 25 node65 node1

private def node67 : MidTree 4 := .split 0 20 node63 node66

private def node68 : MidTree 4 := .split 3 16 node0 node67

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .ask 19 ![.empty, .empty, node69, .empty]

private def node71 : MidTree 4 := .split 1 26 node6 node6

private def node72 : MidTree 4 := .split 0 21 node71 node71

private def node73 : MidTree 4 := .split 3 20 node0 node72

private def node74 : MidTree 4 := .split 1 34 node6 node6

private def node75 : MidTree 4 := .split 0 21 node74 node74

private def node76 : MidTree 4 := .split 3 20 node0 node75

private def node77 : MidTree 4 := .split 1 30 node73 node76

private def node78 : MidTree 4 := .split 0 31 node71 node71

private def node79 : MidTree 4 := .split 3 20 node0 node78

private def node80 : MidTree 4 := .split 0 31 node74 node74

private def node81 : MidTree 4 := .split 3 20 node0 node80

private def node82 : MidTree 4 := .split 1 30 node79 node81

private def node83 : MidTree 4 := .split 0 26 node77 node82

private def node84 : MidTree 4 := .split 3 13 node0 node83

private def node85 : MidTree 4 := .endState node84

private def node86 : MidTree 4 := .ask 19 ![.empty, .empty, node85, .empty]

private def node87 : MidTree 4 := .endState node0

private def node88 : MidTree 4 := .ask 19 ![.empty, .empty, node87, .empty]

private def node89 : MidTree 4 := .split 0 30 node88 node23

private def node90 : MidTree 4 := .split 0 25 node71 node71

private def node91 : MidTree 4 := .split 3 20 node0 node90

private def node92 : MidTree 4 := .split 0 25 node74 node74

private def node93 : MidTree 4 := .split 3 20 node0 node92

private def node94 : MidTree 4 := .split 1 30 node91 node93

private def node95 : MidTree 4 := .split 0 33 node71 node71

private def node96 : MidTree 4 := .split 3 20 node0 node95

private def node97 : MidTree 4 := .split 0 33 node74 node74

private def node98 : MidTree 4 := .split 3 20 node0 node97

private def node99 : MidTree 4 := .split 1 30 node96 node98

private def node100 : MidTree 4 := .split 0 29 node94 node99

private def node101 : MidTree 4 := .split 3 13 node0 node100

private def node102 : MidTree 4 := .endState node101

private def node103 : MidTree 4 := .ask 19 ![.empty, .empty, node102, .empty]

private def node104 : MidTree 4 := .split 0 30 node103 node23

private def node105 : MidTree 4 := .split 3 2 node89 node104

private def node106 : MidTree 4 := .split 2 38 node0 node105

private def node107 : MidTree 4 := .split 0 28 node86 node106

private def node108 : MidTree 4 := .split 2 44 node89 node89

private def node109 : MidTree 4 := .split 2 44 node104 node104

private def node110 : MidTree 4 := .split 3 2 node108 node109

private def node111 : MidTree 4 := .split 0 28 node86 node110

private def node112 : MidTree 4 := .split 2 41 node107 node111

private def node113 : MidTree 4 := .split 0 21 node25 node25

private def node114 : MidTree 4 := .split 1 30 node113 node113

private def node115 : MidTree 4 := .split 3 25 node114 node1

private def node116 : MidTree 4 := .split 0 31 node25 node25

private def node117 : MidTree 4 := .split 1 30 node116 node116

private def node118 : MidTree 4 := .split 3 25 node117 node1

private def node119 : MidTree 4 := .split 0 26 node115 node118

private def node120 : MidTree 4 := .split 3 16 node0 node119

private def node121 : MidTree 4 := .endState node120

private def node122 : MidTree 4 := .ask 19 ![.empty, .empty, node121, .empty]

private def node123 : MidTree 4 := .split 1 30 node2 node2

private def node124 : MidTree 4 := .split 0 29 node123 node123

private def node125 : MidTree 4 := .split 3 14 node0 node124

private def node126 : MidTree 4 := .endState node125

private def node127 : MidTree 4 := .ask 19 ![.empty, .empty, node126, .empty]

private def node128 : MidTree 4 := .split 0 30 node127 node23

private def node129 : MidTree 4 := .split 0 25 node25 node25

private def node130 : MidTree 4 := .split 1 30 node129 node129

private def node131 : MidTree 4 := .split 3 25 node130 node1

private def node132 : MidTree 4 := .split 1 30 node25 node25

private def node133 : MidTree 4 := .split 3 25 node132 node1

private def node134 : MidTree 4 := .split 0 29 node131 node133

private def node135 : MidTree 4 := .split 3 16 node0 node134

private def node136 : MidTree 4 := .endState node135

private def node137 : MidTree 4 := .ask 19 ![.empty, .empty, node136, .empty]

private def node138 : MidTree 4 := .split 0 30 node137 node23

private def node139 : MidTree 4 := .split 3 8 node128 node138

private def node140 : MidTree 4 := .split 2 38 node0 node139

private def node141 : MidTree 4 := .split 0 28 node122 node140

private def node142 : MidTree 4 := .split 2 44 node128 node128

private def node143 : MidTree 4 := .split 2 44 node138 node138

private def node144 : MidTree 4 := .split 3 8 node142 node143

private def node145 : MidTree 4 := .split 0 28 node122 node144

private def node146 : MidTree 4 := .split 2 41 node141 node145

private def node147 : MidTree 4 := .split 3 5 node112 node146

private def node148 : MidTree 4 := .split 0 24 node70 node147

private def node149 : MidTree 4 := .split 2 35 node60 node148

private def node150 : MidTree 4 := .split 0 21 node6 node6

private def node151 : MidTree 4 := .split 1 30 node150 node150

private def node152 : MidTree 4 := .split 1 30 node6 node6

private def node153 : MidTree 4 := .split 0 26 node151 node152

private def node154 : MidTree 4 := .split 3 29 node153 node1

private def node155 : MidTree 4 := .split 3 19 node0 node154

private def node156 : MidTree 4 := .endState node155

private def node157 : MidTree 4 := .ask 19 ![.empty, .empty, node156, node4]

private def node158 : MidTree 4 := .split 0 25 node2 node2

private def node159 : MidTree 4 := .split 1 30 node158 node158

private def node160 : MidTree 4 := .split 0 29 node159 node123

private def node161 : MidTree 4 := .split 3 26 node160 node1

private def node162 : MidTree 4 := .split 3 17 node0 node161

private def node163 : MidTree 4 := .endState node162

private def node164 : MidTree 4 := .ask 19 ![.empty, .empty, node163, .empty]

private def node165 : MidTree 4 := .split 0 30 node164 node23

private def node166 : MidTree 4 := .split 0 29 node152 node152

private def node167 : MidTree 4 := .split 3 29 node166 node1

private def node168 : MidTree 4 := .split 3 19 node0 node167

private def node169 : MidTree 4 := .endState node168

private def node170 : MidTree 4 := .ask 19 ![.empty, .empty, node169, node4]

private def node171 : MidTree 4 := .split 0 30 node170 node23

private def node172 : MidTree 4 := .split 3 14 node165 node171

private def node173 : MidTree 4 := .split 2 38 node0 node172

private def node174 : MidTree 4 := .split 0 28 node157 node173

private def node175 : MidTree 4 := .split 2 44 node165 node165

private def node176 : MidTree 4 := .split 2 44 node171 node171

private def node177 : MidTree 4 := .split 3 14 node175 node176

private def node178 : MidTree 4 := .split 0 28 node157 node177

private def node179 : MidTree 4 := .split 2 41 node174 node178

private def node180 : MidTree 4 := .split 3 23 node0 node1

private def node181 : MidTree 4 := .split 1 26 node180 node180

private def node182 : MidTree 4 := .split 0 25 node181 node181

private def node183 : MidTree 4 := .split 3 26 node182 node1

private def node184 : MidTree 4 := .split 1 34 node180 node180

private def node185 : MidTree 4 := .split 0 25 node184 node184

private def node186 : MidTree 4 := .split 3 26 node185 node1

private def node187 : MidTree 4 := .split 1 30 node183 node186

private def node188 : MidTree 4 := .split 0 33 node181 node181

private def node189 : MidTree 4 := .split 3 26 node188 node1

private def node190 : MidTree 4 := .split 0 33 node184 node184

private def node191 : MidTree 4 := .split 3 26 node190 node1

private def node192 : MidTree 4 := .split 1 30 node189 node191

private def node193 : MidTree 4 := .split 0 29 node187 node192

private def node194 : MidTree 4 := .split 3 31 node193 node1

private def node195 : MidTree 4 := .split 3 20 node0 node194

private def node196 : MidTree 4 := .endState node195

private def node197 : MidTree 4 := .ask 19 ![.empty, .empty, node196, node4]

private def node198 : MidTree 4 := .split 0 30 node197 node23

private def node199 : MidTree 4 := .split 0 30 node5 node23

private def node200 : MidTree 4 := .split 3 20 node198 node199

private def node201 : MidTree 4 := .split 2 38 node0 node200

private def node202 : MidTree 4 := .split 0 28 node5 node201

private def node203 : MidTree 4 := .split 2 44 node198 node198

private def node204 : MidTree 4 := .split 2 44 node199 node199

private def node205 : MidTree 4 := .split 3 20 node203 node204

private def node206 : MidTree 4 := .split 0 28 node5 node205

private def node207 : MidTree 4 := .split 2 41 node202 node206

private def node208 : MidTree 4 := .split 3 17 node179 node207

private def node209 : MidTree 4 := .split 0 24 node5 node208

private def node210 : MidTree 4 := .split 2 35 node0 node209

private def node211 : MidTree 4 := .split 3 11 node149 node210

private def node212 : MidTree 4 := .split 2 23 node0 node211

private def node213 : MidTree 4 := .split 3 23 node212 node1

private def node214 : MidTree 4 := .endState node213

private def node215 : MidTree 4 := .endState node180

private def node216 : MidTree 4 := .ask 15 ![node59, node214, node215, node4]

private def node217 : MidTree 4 := .endState node216

private def node218 : MidTree 4 := .midState node0

private def node219 : MidTree 4 := .ask 17 ![.empty, .empty, node218, .empty]

private def node220 : MidTree 4 := .split 0 20 node25 node25

private def node221 : MidTree 4 := .split 1 24 node220 node220

private def node222 : MidTree 4 := .split 3 25 node221 node1

private def node223 : MidTree 4 := .split 0 32 node25 node25

private def node224 : MidTree 4 := .split 1 24 node223 node223

private def node225 : MidTree 4 := .split 3 25 node224 node1

private def node226 : MidTree 4 := .split 0 26 node222 node225

private def node227 : MidTree 4 := .split 3 16 node0 node226

private def node228 : MidTree 4 := .endState node227

private def node229 : MidTree 4 := .ask 19 ![.empty, .empty, node228, .empty]

private def node230 : MidTree 4 := .split 0 22 node219 node229

private def node231 : MidTree 4 := .split 2 35 node60 node230

private def node232 : MidTree 4 := .split 0 18 node180 node180

private def node233 : MidTree 4 := .split 3 27 node232 node1

private def node234 : MidTree 4 := .split 3 18 node0 node233

private def node235 : MidTree 4 := .midState node234

private def node236 : MidTree 4 := .midState node1

private def node237 : MidTree 4 := .ask 17 ![.empty, .empty, node235, node236]

private def node238 : MidTree 4 := .split 0 22 node237 node5

private def node239 : MidTree 4 := .split 2 35 node0 node238

private def node240 : MidTree 4 := .split 3 11 node231 node239

private def node241 : MidTree 4 := .split 2 23 node0 node240

private def node242 : MidTree 4 := .split 3 23 node241 node1

private def node243 : MidTree 4 := .endState node242

private def node244 : MidTree 4 := .ask 12 ![node217, node243, node215, node4]

private def node245 : MidTree 4 := .endState node244

private def node246 : MidTree 4 := .midState node180

private def node247 : MidTree 4 := .ask 17 ![.empty, .empty, node246, node236]

private def node248 : MidTree 4 := .midState node247

private def node249 : MidTree 4 := .ask 11 ![node245, node248, node215, node4]

private def node250 : MidTree 4 := .endState node249

private def node251 : MidTree 4 := .split 3 21 node60 node1

private def node252 : MidTree 4 := .midState node60

private def node253 : MidTree 4 := .ask 16 ![.empty, .empty, node252, .empty]

private def node254 : MidTree 4 := .split 0 26 node180 node180

private def node255 : MidTree 4 := .split 3 15 node0 node254

private def node256 : MidTree 4 := .endState node255

private def node257 : MidTree 4 := .ask 19 ![.empty, .empty, node256, .empty]

private def node258 : MidTree 4 := .split 0 22 node253 node257

private def node259 : MidTree 4 := .split 0 18 node25 node25

private def node260 : MidTree 4 := .split 3 25 node259 node1

private def node261 : MidTree 4 := .split 3 16 node0 node260

private def node262 : MidTree 4 := .midState node261

private def node263 : MidTree 4 := .ask 17 ![.empty, .empty, node262, node236]

private def node264 : MidTree 4 := .endState node25

private def node265 : MidTree 4 := .ask 19 ![.empty, .empty, node264, node4]

private def node266 : MidTree 4 := .split 0 22 node263 node265

private def node267 : MidTree 4 := .split 3 10 node258 node266

private def node268 : MidTree 4 := .split 2 35 node60 node267

private def node269 : MidTree 4 := .split 3 21 node268 node1

private def node270 : MidTree 4 := .split 2 23 node251 node269

private def node271 : MidTree 4 := .endState node270

private def node272 : MidTree 4 := .split 1 23 node251 node25

private def node273 : MidTree 4 := .endState node272

private def node274 : MidTree 4 := .ask 12 ![node217, node271, node273, node4]

private def node275 : MidTree 4 := .endState node274

private def node276 : MidTree 4 := .midState node219

private def node277 : MidTree 4 := .ask 11 ![node275, node276, node87, .empty]

private def node278 : MidTree 4 := .endState node277

private def node279 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node278]

private def node280 : MidTree 4 := .endState node279

private def node281 : MidTree 4 := .ask 12 ![node215, .empty, .empty, node87]

private def node282 : MidTree 4 := .endState node281

private def node283 : MidTree 4 := .ask 8 ![node215, node282, .empty, node87]

private def node284 : MidTree 4 := .endState node283

private def node285 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, .empty]

private def node286 : MidTree 4 := .split 3 22 node60 node1

private def node287 : MidTree 4 := .split 1 8 node286 node286

private def node288 : MidTree 4 := .split 2 12 node287 node287

private def node289 : MidTree 4 := .split 3 14 node285 node288

private def node290 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, .empty]

private def node291 : MidTree 4 := .split 1 24 node286 node286

private def node292 : MidTree 4 := .split 2 12 node291 node291

private def node293 : MidTree 4 := .split 3 14 node290 node292

private def node294 : MidTree 4 := .split 1 16 node289 node293

private def node295 : MidTree 4 := .ask 19 ![.empty, .empty, node215, node4]

private def node296 : MidTree 4 := .split 1 14 node2 node2

private def node297 : MidTree 4 := .split 0 30 node296 node296

private def node298 : MidTree 4 := .split 3 26 node297 node1

private def node299 : MidTree 4 := .split 1 26 node2 node2

private def node300 : MidTree 4 := .split 0 30 node299 node299

private def node301 : MidTree 4 := .split 3 26 node300 node1

private def node302 : MidTree 4 := .split 1 20 node298 node301

private def node303 : MidTree 4 := .split 3 17 node0 node302

private def node304 : MidTree 4 := .endState node303

private def node305 : MidTree 4 := .ask 19 ![.empty, .empty, node304, .empty]

private def node306 : MidTree 4 := .split 0 26 node2 node2

private def node307 : MidTree 4 := .split 1 21 node306 node306

private def node308 : MidTree 4 := .split 3 19 node0 node307

private def node309 : MidTree 4 := .split 0 34 node2 node2

private def node310 : MidTree 4 := .split 1 21 node309 node309

private def node311 : MidTree 4 := .split 3 19 node0 node310

private def node312 : MidTree 4 := .split 0 30 node308 node311

private def node313 : MidTree 4 := .split 1 31 node306 node306

private def node314 : MidTree 4 := .split 3 19 node0 node313

private def node315 : MidTree 4 := .split 1 31 node309 node309

private def node316 : MidTree 4 := .split 3 19 node0 node315

private def node317 : MidTree 4 := .split 0 30 node314 node316

private def node318 : MidTree 4 := .split 1 26 node312 node317

private def node319 : MidTree 4 := .split 3 12 node0 node318

private def node320 : MidTree 4 := .endState node319

private def node321 : MidTree 4 := .ask 19 ![.empty, .empty, node320, .empty]

private def node322 : MidTree 4 := .split 1 30 node88 node23

private def node323 : MidTree 4 := .split 1 25 node306 node306

private def node324 : MidTree 4 := .split 3 19 node0 node323

private def node325 : MidTree 4 := .split 1 25 node309 node309

private def node326 : MidTree 4 := .split 3 19 node0 node325

private def node327 : MidTree 4 := .split 0 30 node324 node326

private def node328 : MidTree 4 := .split 1 33 node2 node2

private def node329 : MidTree 4 := .split 0 26 node328 node328

private def node330 : MidTree 4 := .split 3 19 node0 node329

private def node331 : MidTree 4 := .split 1 33 node309 node309

private def node332 : MidTree 4 := .split 3 19 node0 node331

private def node333 : MidTree 4 := .split 0 30 node330 node332

private def node334 : MidTree 4 := .split 1 29 node327 node333

private def node335 : MidTree 4 := .split 3 12 node0 node334

private def node336 : MidTree 4 := .endState node335

private def node337 : MidTree 4 := .ask 19 ![.empty, .empty, node336, .empty]

private def node338 : MidTree 4 := .split 1 30 node337 node23

private def node339 : MidTree 4 := .split 3 1 node322 node338

private def node340 : MidTree 4 := .split 2 38 node0 node339

private def node341 : MidTree 4 := .split 1 28 node321 node340

private def node342 : MidTree 4 := .split 0 30 node2 node2

private def node343 : MidTree 4 := .split 1 26 node342 node342

private def node344 : MidTree 4 := .split 3 14 node0 node343

private def node345 : MidTree 4 := .endState node344

private def node346 : MidTree 4 := .ask 19 ![.empty, .empty, node345, .empty]

private def node347 : MidTree 4 := .split 1 25 node7 node7

private def node348 : MidTree 4 := .split 3 20 node0 node347

private def node349 : MidTree 4 := .split 1 25 node10 node10

private def node350 : MidTree 4 := .split 3 20 node0 node349

private def node351 : MidTree 4 := .split 0 30 node348 node350

private def node352 : MidTree 4 := .split 1 33 node6 node6

private def node353 : MidTree 4 := .split 0 26 node352 node352

private def node354 : MidTree 4 := .split 3 20 node0 node353

private def node355 : MidTree 4 := .split 1 33 node10 node10

private def node356 : MidTree 4 := .split 3 20 node0 node355

private def node357 : MidTree 4 := .split 0 30 node354 node356

private def node358 : MidTree 4 := .split 1 29 node351 node357

private def node359 : MidTree 4 := .split 3 13 node0 node358

private def node360 : MidTree 4 := .endState node359

private def node361 : MidTree 4 := .ask 19 ![.empty, .empty, node360, .empty]

private def node362 : MidTree 4 := .split 1 30 node361 node23

private def node363 : MidTree 4 := .split 1 29 node342 node342

private def node364 : MidTree 4 := .split 3 14 node0 node363

private def node365 : MidTree 4 := .endState node364

private def node366 : MidTree 4 := .ask 19 ![.empty, .empty, node365, .empty]

private def node367 : MidTree 4 := .split 1 30 node366 node23

private def node368 : MidTree 4 := .split 3 5 node362 node367

private def node369 : MidTree 4 := .split 2 38 node0 node368

private def node370 : MidTree 4 := .split 1 28 node346 node369

private def node371 : MidTree 4 := .split 3 3 node341 node370

private def node372 : MidTree 4 := .split 2 44 node339 node339

private def node373 : MidTree 4 := .split 1 28 node321 node372

private def node374 : MidTree 4 := .split 2 44 node368 node368

private def node375 : MidTree 4 := .split 1 28 node346 node374

private def node376 : MidTree 4 := .split 3 3 node373 node375

private def node377 : MidTree 4 := .split 2 41 node371 node376

private def node378 : MidTree 4 := .split 1 21 node2 node2

private def node379 : MidTree 4 := .split 0 30 node378 node378

private def node380 : MidTree 4 := .split 3 26 node379 node1

private def node381 : MidTree 4 := .split 1 31 node2 node2

private def node382 : MidTree 4 := .split 0 30 node381 node381

private def node383 : MidTree 4 := .split 3 26 node382 node1

private def node384 : MidTree 4 := .split 1 26 node380 node383

private def node385 : MidTree 4 := .split 3 17 node0 node384

private def node386 : MidTree 4 := .endState node385

private def node387 : MidTree 4 := .ask 19 ![.empty, .empty, node386, .empty]

private def node388 : MidTree 4 := .split 1 29 node180 node180

private def node389 : MidTree 4 := .split 3 15 node0 node388

private def node390 : MidTree 4 := .endState node389

private def node391 : MidTree 4 := .ask 19 ![.empty, .empty, node390, .empty]

private def node392 : MidTree 4 := .split 1 30 node391 node23

private def node393 : MidTree 4 := .split 1 25 node25 node25

private def node394 : MidTree 4 := .split 0 30 node393 node393

private def node395 : MidTree 4 := .split 3 25 node394 node1

private def node396 : MidTree 4 := .split 0 30 node25 node25

private def node397 : MidTree 4 := .split 3 25 node396 node1

private def node398 : MidTree 4 := .split 1 29 node395 node397

private def node399 : MidTree 4 := .split 3 16 node0 node398

private def node400 : MidTree 4 := .endState node399

private def node401 : MidTree 4 := .ask 19 ![.empty, .empty, node400, .empty]

private def node402 : MidTree 4 := .split 1 30 node401 node23

private def node403 : MidTree 4 := .split 3 9 node392 node402

private def node404 : MidTree 4 := .split 2 38 node0 node403

private def node405 : MidTree 4 := .split 1 25 node2 node2

private def node406 : MidTree 4 := .split 0 30 node405 node405

private def node407 : MidTree 4 := .split 1 29 node406 node342

private def node408 : MidTree 4 := .split 3 26 node407 node1

private def node409 : MidTree 4 := .split 3 17 node0 node408

private def node410 : MidTree 4 := .endState node409

private def node411 : MidTree 4 := .ask 19 ![.empty, .empty, node410, .empty]

private def node412 : MidTree 4 := .split 1 30 node411 node23

private def node413 : MidTree 4 := .split 2 38 node0 node412

private def node414 : MidTree 4 := .split 3 11 node404 node413

private def node415 : MidTree 4 := .split 1 28 node387 node414

private def node416 : MidTree 4 := .split 2 44 node403 node403

private def node417 : MidTree 4 := .split 2 44 node412 node412

private def node418 : MidTree 4 := .split 3 11 node416 node417

private def node419 : MidTree 4 := .split 1 28 node387 node418

private def node420 : MidTree 4 := .split 2 41 node415 node419

private def node421 : MidTree 4 := .split 3 7 node377 node420

private def node422 : MidTree 4 := .split 1 24 node305 node421

private def node423 : MidTree 4 := .split 2 35 node60 node422

private def node424 : MidTree 4 := .split 1 21 node6 node6

private def node425 : MidTree 4 := .split 0 30 node424 node424

private def node426 : MidTree 4 := .split 0 30 node6 node6

private def node427 : MidTree 4 := .split 1 26 node425 node426

private def node428 : MidTree 4 := .split 3 29 node427 node1

private def node429 : MidTree 4 := .split 3 19 node0 node428

private def node430 : MidTree 4 := .endState node429

private def node431 : MidTree 4 := .ask 19 ![.empty, .empty, node430, node4]

private def node432 : MidTree 4 := .split 0 30 node180 node180

private def node433 : MidTree 4 := .split 1 29 node432 node432

private def node434 : MidTree 4 := .split 3 28 node433 node1

private def node435 : MidTree 4 := .split 3 18 node0 node434

private def node436 : MidTree 4 := .endState node435

private def node437 : MidTree 4 := .ask 19 ![.empty, .empty, node436, .empty]

private def node438 : MidTree 4 := .split 1 30 node437 node23

private def node439 : MidTree 4 := .split 1 29 node426 node426

private def node440 : MidTree 4 := .split 3 29 node439 node1

private def node441 : MidTree 4 := .split 3 19 node0 node440

private def node442 : MidTree 4 := .endState node441

private def node443 : MidTree 4 := .ask 19 ![.empty, .empty, node442, node4]

private def node444 : MidTree 4 := .split 1 30 node443 node23

private def node445 : MidTree 4 := .split 3 16 node438 node444

private def node446 : MidTree 4 := .split 2 38 node0 node445

private def node447 : MidTree 4 := .split 1 28 node431 node446

private def node448 : MidTree 4 := .split 1 25 node254 node254

private def node449 : MidTree 4 := .split 3 26 node448 node1

private def node450 : MidTree 4 := .split 0 34 node180 node180

private def node451 : MidTree 4 := .split 1 25 node450 node450

private def node452 : MidTree 4 := .split 3 26 node451 node1

private def node453 : MidTree 4 := .split 0 30 node449 node452

private def node454 : MidTree 4 := .split 1 33 node180 node180

private def node455 : MidTree 4 := .split 0 26 node454 node454

private def node456 : MidTree 4 := .split 3 26 node455 node1

private def node457 : MidTree 4 := .split 1 33 node450 node450

private def node458 : MidTree 4 := .split 3 26 node457 node1

private def node459 : MidTree 4 := .split 0 30 node456 node458

private def node460 : MidTree 4 := .split 1 29 node453 node459

private def node461 : MidTree 4 := .split 3 31 node460 node1

private def node462 : MidTree 4 := .split 3 20 node0 node461

private def node463 : MidTree 4 := .endState node462

private def node464 : MidTree 4 := .ask 19 ![.empty, .empty, node463, node4]

private def node465 : MidTree 4 := .split 1 30 node464 node23

private def node466 : MidTree 4 := .split 1 30 node265 node23

private def node467 : MidTree 4 := .split 3 20 node465 node466

private def node468 : MidTree 4 := .split 2 38 node0 node467

private def node469 : MidTree 4 := .split 1 28 node265 node468

private def node470 : MidTree 4 := .split 3 18 node447 node469

private def node471 : MidTree 4 := .split 2 44 node445 node445

private def node472 : MidTree 4 := .split 1 28 node431 node471

private def node473 : MidTree 4 := .split 2 44 node467 node467

private def node474 : MidTree 4 := .split 1 28 node265 node473

private def node475 : MidTree 4 := .split 3 18 node472 node474

private def node476 : MidTree 4 := .split 2 41 node470 node475

private def node477 : MidTree 4 := .split 3 22 node476 node1

private def node478 : MidTree 4 := .split 1 24 node295 node477

private def node479 : MidTree 4 := .split 2 35 node291 node478

private def node480 : MidTree 4 := .split 3 14 node423 node479

private def node481 : MidTree 4 := .split 1 16 node295 node480

private def node482 : MidTree 4 := .split 2 23 node294 node481

private def node483 : MidTree 4 := .endState node482

private def node484 : MidTree 4 := .split 0 22 node286 node286

private def node485 : MidTree 4 := .split 2 12 node484 node484

private def node486 : MidTree 4 := .split 3 14 node285 node485

private def node487 : MidTree 4 := .split 0 38 node2 node2

private def node488 : MidTree 4 := .split 2 12 node487 node487

private def node489 : MidTree 4 := .split 3 14 node0 node488

private def node490 : MidTree 4 := .split 0 30 node486 node489

private def node491 : MidTree 4 := .endState node490

private def node492 : MidTree 4 := .endState node60

private def node493 : MidTree 4 := .split 0 13 node180 node180

private def node494 : MidTree 4 := .split 1 23 node493 node493

private def node495 : MidTree 4 := .split 3 26 node494 node1

private def node496 : MidTree 4 := .split 0 19 node180 node180

private def node497 : MidTree 4 := .split 1 23 node496 node496

private def node498 : MidTree 4 := .split 3 26 node497 node1

private def node499 : MidTree 4 := .split 0 16 node495 node498

private def node500 : MidTree 4 := .split 1 31 node493 node493

private def node501 : MidTree 4 := .split 3 26 node500 node1

private def node502 : MidTree 4 := .split 1 31 node496 node496

private def node503 : MidTree 4 := .split 3 26 node502 node1

private def node504 : MidTree 4 := .split 0 16 node501 node503

private def node505 : MidTree 4 := .split 1 27 node499 node504

private def node506 : MidTree 4 := .split 3 31 node505 node1

private def node507 : MidTree 4 := .split 0 25 node180 node180

private def node508 : MidTree 4 := .split 1 23 node507 node507

private def node509 : MidTree 4 := .split 3 26 node508 node1

private def node510 : MidTree 4 := .split 1 23 node180 node180

private def node511 : MidTree 4 := .split 3 26 node510 node1

private def node512 : MidTree 4 := .split 0 28 node509 node511

private def node513 : MidTree 4 := .split 1 31 node507 node507

private def node514 : MidTree 4 := .split 3 26 node513 node1

private def node515 : MidTree 4 := .split 1 31 node180 node180

private def node516 : MidTree 4 := .split 3 26 node515 node1

private def node517 : MidTree 4 := .split 0 28 node514 node516

private def node518 : MidTree 4 := .split 1 27 node512 node517

private def node519 : MidTree 4 := .split 3 31 node518 node1

private def node520 : MidTree 4 := .split 0 22 node506 node519

private def node521 : MidTree 4 := .split 3 20 node60 node520

private def node522 : MidTree 4 := .endState node521

private def node523 : MidTree 4 := .ask 18 ![.empty, .empty, node522, node4]

private def node524 : MidTree 4 := .midState node523

private def node525 : MidTree 4 := .split 0 20 node2 node2

private def node526 : MidTree 4 := .split 1 30 node525 node525

private def node527 : MidTree 4 := .split 3 26 node526 node1

private def node528 : MidTree 4 := .split 0 32 node2 node2

private def node529 : MidTree 4 := .split 1 30 node528 node528

private def node530 : MidTree 4 := .split 3 26 node529 node1

private def node531 : MidTree 4 := .split 0 26 node527 node530

private def node532 : MidTree 4 := .split 3 17 node0 node531

private def node533 : MidTree 4 := .endState node532

private def node534 : MidTree 4 := .ask 19 ![.empty, .empty, node533, .empty]

private def node535 : MidTree 4 := .endState node534

private def node536 : MidTree 4 := .split 0 22 node524 node535

private def node537 : MidTree 4 := .split 2 35 node492 node536

private def node538 : MidTree 4 := .endState node484

private def node539 : MidTree 4 := .endState node295

private def node540 : MidTree 4 := .split 0 22 node524 node539

private def node541 : MidTree 4 := .split 2 35 node538 node540

private def node542 : MidTree 4 := .split 3 14 node537 node541

private def node543 : MidTree 4 := .ask 11 ![.empty, .empty, node215, node4]

private def node544 : MidTree 4 := .endState node543

private def node545 : MidTree 4 := .split 0 30 node542 node544

private def node546 : MidTree 4 := .split 2 23 node491 node545

private def node547 : MidTree 4 := .split 0 22 node287 node287

private def node548 : MidTree 4 := .split 3 14 node285 node547

private def node549 : MidTree 4 := .split 0 22 node291 node291

private def node550 : MidTree 4 := .split 3 14 node290 node549

private def node551 : MidTree 4 := .split 1 16 node548 node550

private def node552 : MidTree 4 := .split 1 8 node487 node487

private def node553 : MidTree 4 := .split 3 14 node0 node552

private def node554 : MidTree 4 := .split 1 24 node2 node2

private def node555 : MidTree 4 := .split 0 38 node554 node554

private def node556 : MidTree 4 := .split 3 14 node0 node555

private def node557 : MidTree 4 := .split 1 16 node553 node556

private def node558 : MidTree 4 := .split 0 30 node551 node557

private def node559 : MidTree 4 := .endState node558

private def node560 : MidTree 4 := .ask 15 ![node483, node546, node559, .empty]

private def node561 : MidTree 4 := .split 0 22 node253 node560

private def node562 : MidTree 4 := .endState node561

private def node563 : MidTree 4 := .ask 4 ![node280, .empty, node284, node562]

private def node564 : MidTree 4 := .endState node563

private def node565 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, node87]

private def node566 : MidTree 4 := .endState node6

private def node567 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node568 : MidTree 4 := .endState node567

private def node569 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node568]

private def node570 : MidTree 4 := .split 1 15 node565 node569

private def node571 : MidTree 4 := .split 0 2 node570 node570

private def node572 : MidTree 4 := .endState node290

private def node573 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node572]

private def node574 : MidTree 4 := .split 1 18 node571 node573

private def node575 : MidTree 4 := .split 1 13 node180 node180

private def node576 : MidTree 4 := .split 2 16 node575 node575

private def node577 : MidTree 4 := .split 2 16 node180 node180

private def node578 : MidTree 4 := .split 1 17 node576 node577

private def node579 : MidTree 4 := .split 3 18 node290 node578

private def node580 : MidTree 4 := .split 3 27 node579 node1

private def node581 : MidTree 4 := .endState node580

private def node582 : MidTree 4 := .ask 4 ![node581, .empty, .empty, .empty]

private def node583 : MidTree 4 := .split 1 15 node565 node582

private def node584 : MidTree 4 := .split 0 2 node583 node583

private def node585 : MidTree 4 := .split 1 16 node180 node180

private def node586 : MidTree 4 := .split 2 16 node585 node585

private def node587 : MidTree 4 := .split 3 18 node290 node586

private def node588 : MidTree 4 := .split 2 16 node181 node181

private def node589 : MidTree 4 := .split 3 18 node290 node588

private def node590 : MidTree 4 := .split 1 21 node587 node589

private def node591 : MidTree 4 := .split 3 27 node590 node1

private def node592 : MidTree 4 := .endState node591

private def node593 : MidTree 4 := .ask 4 ![node592, .empty, .empty, .empty]

private def node594 : MidTree 4 := .split 1 18 node584 node593

private def node595 : MidTree 4 := .split 3 29 node574 node594

private def node596 : MidTree 4 := .split 0 8 node570 node1

private def node597 : MidTree 4 := .split 1 18 node596 node573

private def node598 : MidTree 4 := .split 0 8 node583 node1

private def node599 : MidTree 4 := .split 1 18 node598 node593

private def node600 : MidTree 4 := .split 3 29 node597 node599

private def node601 : MidTree 4 := .split 0 5 node595 node600

private def node602 : MidTree 4 := .split 1 17 node286 node286

private def node603 : MidTree 4 := .split 3 30 node602 node1

private def node604 : MidTree 4 := .endState node603

private def node605 : MidTree 4 := .ask 4 ![node604, .empty, .empty, .empty]

private def node606 : MidTree 4 := .split 1 15 node565 node605

private def node607 : MidTree 4 := .split 0 2 node606 node606

private def node608 : MidTree 4 := .split 2 12 node6 node6

private def node609 : MidTree 4 := .split 1 13 node608 node608

private def node610 : MidTree 4 := .split 3 27 node609 node1

private def node611 : MidTree 4 := .split 2 20 node6 node6

private def node612 : MidTree 4 := .split 1 13 node611 node611

private def node613 : MidTree 4 := .split 3 27 node612 node1

private def node614 : MidTree 4 := .split 2 16 node610 node613

private def node615 : MidTree 4 := .split 1 21 node608 node608

private def node616 : MidTree 4 := .split 3 27 node615 node1

private def node617 : MidTree 4 := .split 1 21 node611 node611

private def node618 : MidTree 4 := .split 3 27 node617 node1

private def node619 : MidTree 4 := .split 2 16 node616 node618

private def node620 : MidTree 4 := .split 1 17 node614 node619

private def node621 : MidTree 4 := .split 3 33 node620 node1

private def node622 : MidTree 4 := .endState node621

private def node623 : MidTree 4 := .ask 4 ![node622, .empty, .empty, .empty]

private def node624 : MidTree 4 := .split 1 15 node565 node623

private def node625 : MidTree 4 := .split 0 2 node624 node624

private def node626 : MidTree 4 := .split 3 41 node607 node625

private def node627 : MidTree 4 := .split 1 21 node286 node286

private def node628 : MidTree 4 := .split 3 30 node627 node1

private def node629 : MidTree 4 := .endState node628

private def node630 : MidTree 4 := .ask 4 ![node629, .empty, .empty, .empty]

private def node631 : MidTree 4 := .split 1 18 node626 node630

private def node632 : MidTree 4 := .split 0 8 node606 node1

private def node633 : MidTree 4 := .split 0 8 node624 node1

private def node634 : MidTree 4 := .split 3 41 node632 node633

private def node635 : MidTree 4 := .split 1 18 node634 node630

private def node636 : MidTree 4 := .split 0 5 node631 node635

private def node637 : MidTree 4 := .split 3 35 node601 node636

private def node638 : MidTree 4 := .split 1 12 node565 node637

private def node639 : MidTree 4 := .split 0 11 node638 node1

private def node640 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node87]

private def node641 : MidTree 4 := .split 1 23 node639 node640

private def node642 : MidTree 4 := .split 0 22 node641 node1

private def node643 : MidTree 4 := .split 3 23 node0 node642

private def node644 : MidTree 4 := .endState node643

private def node645 : MidTree 4 := .ask 6 ![node236, .empty, .empty, .empty]

private def node646 : MidTree 4 := .midState node645

private def node647 : MidTree 4 := .split 1 23 node6 node6

private def node648 : MidTree 4 := .endState node647

private def node649 : MidTree 4 := .split 3 29 node251 node1

private def node650 : MidTree 4 := .midState node649

private def node651 : MidTree 4 := .ask 6 ![node650, .empty, .empty, node218]

private def node652 : MidTree 4 := .split 2 24 node573 node651

private def node653 : MidTree 4 := .split 2 20 node286 node286

private def node654 : MidTree 4 := .split 3 30 node653 node1

private def node655 : MidTree 4 := .endState node654

private def node656 : MidTree 4 := .ask 4 ![node655, .empty, .empty, .empty]

private def node657 : MidTree 4 := .split 2 24 node656 node645

private def node658 : MidTree 4 := .split 3 35 node652 node657

private def node659 : MidTree 4 := .split 0 11 node658 node1

private def node660 : MidTree 4 := .split 3 24 node0 node659

private def node661 : MidTree 4 := .split 0 22 node660 node6

private def node662 : MidTree 4 := .endState node661

private def node663 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, .empty]

private def node664 : MidTree 4 := .endState node663

private def node665 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node664]

private def node666 : MidTree 4 := .split 2 16 node565 node665

private def node667 : MidTree 4 := .split 2 13 node180 node180

private def node668 : MidTree 4 := .split 1 16 node667 node667

private def node669 : MidTree 4 := .split 3 18 node290 node668

private def node670 : MidTree 4 := .split 2 23 node180 node180

private def node671 : MidTree 4 := .split 1 16 node670 node670

private def node672 : MidTree 4 := .split 3 18 node290 node671

private def node673 : MidTree 4 := .split 2 18 node669 node672

private def node674 : MidTree 4 := .split 3 27 node673 node1

private def node675 : MidTree 4 := .endState node674

private def node676 : MidTree 4 := .ask 4 ![node675, .empty, .empty, .empty]

private def node677 : MidTree 4 := .split 2 16 node565 node676

private def node678 : MidTree 4 := .split 3 29 node666 node677

private def node679 : MidTree 4 := .split 0 5 node678 node678

private def node680 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node492]

private def node681 : MidTree 4 := .split 2 20 node679 node680

private def node682 : MidTree 4 := .split 2 18 node286 node286

private def node683 : MidTree 4 := .split 3 30 node682 node1

private def node684 : MidTree 4 := .endState node683

private def node685 : MidTree 4 := .ask 4 ![node684, .empty, .empty, .empty]

private def node686 : MidTree 4 := .split 2 16 node565 node685

private def node687 : MidTree 4 := .split 1 12 node6 node6

private def node688 : MidTree 4 := .split 2 13 node687 node687

private def node689 : MidTree 4 := .split 3 27 node688 node1

private def node690 : MidTree 4 := .split 1 20 node6 node6

private def node691 : MidTree 4 := .split 2 13 node690 node690

private def node692 : MidTree 4 := .split 3 27 node691 node1

private def node693 : MidTree 4 := .split 1 16 node689 node692

private def node694 : MidTree 4 := .split 2 23 node687 node687

private def node695 : MidTree 4 := .split 3 27 node694 node1

private def node696 : MidTree 4 := .split 2 23 node690 node690

private def node697 : MidTree 4 := .split 3 27 node696 node1

private def node698 : MidTree 4 := .split 1 16 node695 node697

private def node699 : MidTree 4 := .split 2 18 node693 node698

private def node700 : MidTree 4 := .split 3 33 node699 node1

private def node701 : MidTree 4 := .endState node700

private def node702 : MidTree 4 := .ask 4 ![node701, .empty, .empty, .empty]

private def node703 : MidTree 4 := .split 2 16 node565 node702

private def node704 : MidTree 4 := .split 3 41 node686 node703

private def node705 : MidTree 4 := .split 0 5 node704 node704

private def node706 : MidTree 4 := .split 2 24 node286 node286

private def node707 : MidTree 4 := .split 3 30 node706 node1

private def node708 : MidTree 4 := .endState node707

private def node709 : MidTree 4 := .ask 4 ![node708, .empty, .empty, .empty]

private def node710 : MidTree 4 := .split 2 20 node705 node709

private def node711 : MidTree 4 := .split 3 35 node681 node710

private def node712 : MidTree 4 := .split 0 11 node711 node1

private def node713 : MidTree 4 := .split 0 22 node712 node1

private def node714 : MidTree 4 := .split 3 23 node0 node713

private def node715 : MidTree 4 := .endState node714

private def node716 : MidTree 4 := .ask 8 ![node215, node715, node644, node87]

private def node717 : MidTree 4 := .endState node716

private def node718 : MidTree 4 := .ask 10 ![node648, node662, node717, node87]

private def node719 : MidTree 4 := .endState node718

private def node720 : MidTree 4 := .ask 12 ![node4, node646, node719, .empty]

private def node721 : MidTree 4 := .endState node720

private def node722 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, node721]

private def node723 : MidTree 4 := .endState node722

private def node724 : MidTree 4 := .ask 19 ![.empty, .empty, node723, .empty]

private def node725 : MidTree 4 := .split 2 13 node40 node40

private def node726 : MidTree 4 := .split 3 31 node725 node1

private def node727 : MidTree 4 := .split 1 38 node6 node6

private def node728 : MidTree 4 := .split 2 13 node727 node727

private def node729 : MidTree 4 := .split 3 31 node728 node1

private def node730 : MidTree 4 := .split 1 30 node726 node729

private def node731 : MidTree 4 := .endState node730

private def node732 : MidTree 4 := .split 2 13 node251 node251

private def node733 : MidTree 4 := .split 1 16 node732 node732

private def node734 : MidTree 4 := .split 1 16 node251 node251

private def node735 : MidTree 4 := .split 2 18 node733 node734

private def node736 : MidTree 4 := .split 3 16 node285 node735

private def node737 : MidTree 4 := .split 3 26 node736 node1

private def node738 : MidTree 4 := .endState node737

private def node739 : MidTree 4 := .ask 4 ![node738, .empty, .empty, node664]

private def node740 : MidTree 4 := .split 2 16 node565 node739

private def node741 : MidTree 4 := .split 3 28 node666 node740

private def node742 : MidTree 4 := .split 0 4 node741 node741

private def node743 : MidTree 4 := .ask 21 ![.empty, .empty, .empty, .empty]

private def node744 : MidTree 4 := .endState node743

private def node745 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node744]

private def node746 : MidTree 4 := .split 2 19 node742 node745

private def node747 : MidTree 4 := .split 3 24 node0 node746

private def node748 : MidTree 4 := .split 0 8 node747 node6

private def node749 : MidTree 4 := .split 2 13 node281 node748

private def node750 : MidTree 4 := .split 2 6 node6 node6

private def node751 : MidTree 4 := .split 1 16 node750 node750

private def node752 : MidTree 4 := .split 3 19 node743 node751

private def node753 : MidTree 4 := .split 2 16 node6 node6

private def node754 : MidTree 4 := .split 1 16 node753 node753

private def node755 : MidTree 4 := .split 3 19 node743 node754

private def node756 : MidTree 4 := .split 2 11 node752 node755

private def node757 : MidTree 4 := .split 3 28 node756 node1

private def node758 : MidTree 4 := .endState node757

private def node759 : MidTree 4 := .ask 12 ![node758, .empty, .empty, node87]

private def node760 : MidTree 4 := .split 2 13 node6 node6

private def node761 : MidTree 4 := .split 1 16 node760 node760

private def node762 : MidTree 4 := .split 3 19 node743 node761

private def node763 : MidTree 4 := .split 2 23 node6 node6

private def node764 : MidTree 4 := .split 1 16 node763 node763

private def node765 : MidTree 4 := .split 3 19 node743 node764

private def node766 : MidTree 4 := .split 2 18 node762 node765

private def node767 : MidTree 4 := .split 3 28 node766 node1

private def node768 : MidTree 4 := .endState node767

private def node769 : MidTree 4 := .ask 4 ![node768, .empty, .empty, .empty]

private def node770 : MidTree 4 := .split 2 16 node565 node769

private def node771 : MidTree 4 := .split 3 35 node770 node686

private def node772 : MidTree 4 := .split 0 4 node771 node771

private def node773 : MidTree 4 := .split 2 18 node6 node6

private def node774 : MidTree 4 := .split 1 16 node773 node773

private def node775 : MidTree 4 := .split 3 19 node743 node774

private def node776 : MidTree 4 := .split 2 28 node6 node6

private def node777 : MidTree 4 := .split 1 16 node776 node776

private def node778 : MidTree 4 := .split 3 19 node743 node777

private def node779 : MidTree 4 := .split 2 23 node775 node778

private def node780 : MidTree 4 := .split 3 28 node779 node1

private def node781 : MidTree 4 := .endState node780

private def node782 : MidTree 4 := .ask 4 ![node781, .empty, .empty, .empty]

private def node783 : MidTree 4 := .split 2 19 node772 node782

private def node784 : MidTree 4 := .split 1 12 node286 node286

private def node785 : MidTree 4 := .split 2 13 node784 node784

private def node786 : MidTree 4 := .split 3 25 node785 node1

private def node787 : MidTree 4 := .split 1 20 node286 node286

private def node788 : MidTree 4 := .split 2 13 node787 node787

private def node789 : MidTree 4 := .split 3 25 node788 node1

private def node790 : MidTree 4 := .split 1 16 node786 node789

private def node791 : MidTree 4 := .split 2 23 node784 node784

private def node792 : MidTree 4 := .split 3 25 node791 node1

private def node793 : MidTree 4 := .split 2 23 node787 node787

private def node794 : MidTree 4 := .split 3 25 node793 node1

private def node795 : MidTree 4 := .split 1 16 node792 node794

private def node796 : MidTree 4 := .split 2 18 node790 node795

private def node797 : MidTree 4 := .split 3 32 node796 node1

private def node798 : MidTree 4 := .endState node797

private def node799 : MidTree 4 := .ask 4 ![node798, .empty, .empty, .empty]

private def node800 : MidTree 4 := .split 2 16 node565 node799

private def node801 : MidTree 4 := .ask 4 ![node4, .empty, .empty, .empty]

private def node802 : MidTree 4 := .split 2 16 node565 node801

private def node803 : MidTree 4 := .split 3 43 node800 node802

private def node804 : MidTree 4 := .split 0 4 node803 node803

private def node805 : MidTree 4 := .split 2 18 node784 node784

private def node806 : MidTree 4 := .split 3 25 node805 node1

private def node807 : MidTree 4 := .split 2 18 node787 node787

private def node808 : MidTree 4 := .split 3 25 node807 node1

private def node809 : MidTree 4 := .split 1 16 node806 node808

private def node810 : MidTree 4 := .split 2 28 node784 node784

private def node811 : MidTree 4 := .split 3 25 node810 node1

private def node812 : MidTree 4 := .split 2 28 node787 node787

private def node813 : MidTree 4 := .split 3 25 node812 node1

private def node814 : MidTree 4 := .split 1 16 node811 node813

private def node815 : MidTree 4 := .split 2 23 node809 node814

private def node816 : MidTree 4 := .split 3 32 node815 node1

private def node817 : MidTree 4 := .endState node816

private def node818 : MidTree 4 := .ask 4 ![node817, .empty, .empty, .empty]

private def node819 : MidTree 4 := .split 2 19 node804 node818

private def node820 : MidTree 4 := .split 3 39 node783 node819

private def node821 : MidTree 4 := .split 0 8 node820 node1

private def node822 : MidTree 4 := .split 2 13 node759 node821

private def node823 : MidTree 4 := .split 3 31 node749 node822

private def node824 : MidTree 4 := .endState node823

private def node825 : MidTree 4 := .split 1 16 node565 node569

private def node826 : MidTree 4 := .split 0 2 node825 node825

private def node827 : MidTree 4 := .split 2 16 node251 node251

private def node828 : MidTree 4 := .split 1 17 node827 node827

private def node829 : MidTree 4 := .split 3 16 node285 node828

private def node830 : MidTree 4 := .split 3 26 node829 node1

private def node831 : MidTree 4 := .endState node830

private def node832 : MidTree 4 := .ask 4 ![node831, .empty, .empty, node568]

private def node833 : MidTree 4 := .split 1 16 node565 node832

private def node834 : MidTree 4 := .split 0 2 node833 node833

private def node835 : MidTree 4 := .split 3 28 node826 node834

private def node836 : MidTree 4 := .endState node285

private def node837 : MidTree 4 := .ask 4 ![node566, .empty, .empty, node836]

private def node838 : MidTree 4 := .split 1 18 node835 node837

private def node839 : MidTree 4 := .split 0 6 node825 node825

private def node840 : MidTree 4 := .split 0 6 node833 node833

private def node841 : MidTree 4 := .split 3 28 node839 node840

private def node842 : MidTree 4 := .split 1 18 node841 node837

private def node843 : MidTree 4 := .split 0 4 node838 node842

private def node844 : MidTree 4 := .split 3 24 node0 node843

private def node845 : MidTree 4 := .ask 4 ![node215, .empty, .empty, node87]

private def node846 : MidTree 4 := .split 1 22 node844 node845

private def node847 : MidTree 4 := .split 0 8 node846 node40

private def node848 : MidTree 4 := .split 1 13 node6 node6

private def node849 : MidTree 4 := .split 2 16 node848 node848

private def node850 : MidTree 4 := .split 1 17 node849 node753

private def node851 : MidTree 4 := .split 3 19 node743 node850

private def node852 : MidTree 4 := .split 3 28 node851 node1

private def node853 : MidTree 4 := .endState node852

private def node854 : MidTree 4 := .ask 4 ![node853, .empty, .empty, .empty]

private def node855 : MidTree 4 := .split 1 16 node565 node854

private def node856 : MidTree 4 := .split 0 2 node855 node855

private def node857 : MidTree 4 := .split 1 16 node565 node605

private def node858 : MidTree 4 := .split 0 2 node857 node857

private def node859 : MidTree 4 := .split 3 35 node856 node858

private def node860 : MidTree 4 := .split 1 15 node6 node6

private def node861 : MidTree 4 := .split 2 16 node860 node860

private def node862 : MidTree 4 := .split 3 19 node743 node861

private def node863 : MidTree 4 := .split 1 25 node6 node6

private def node864 : MidTree 4 := .split 2 16 node863 node863

private def node865 : MidTree 4 := .split 3 19 node743 node864

private def node866 : MidTree 4 := .split 1 20 node862 node865

private def node867 : MidTree 4 := .split 3 28 node866 node1

private def node868 : MidTree 4 := .endState node867

private def node869 : MidTree 4 := .ask 4 ![node868, .empty, .empty, .empty]

private def node870 : MidTree 4 := .split 1 18 node859 node869

private def node871 : MidTree 4 := .split 0 6 node855 node855

private def node872 : MidTree 4 := .split 0 6 node857 node857

private def node873 : MidTree 4 := .split 3 35 node871 node872

private def node874 : MidTree 4 := .split 1 18 node873 node869

private def node875 : MidTree 4 := .split 0 4 node870 node874

private def node876 : MidTree 4 := .split 2 12 node286 node286

private def node877 : MidTree 4 := .split 1 13 node876 node876

private def node878 : MidTree 4 := .split 3 25 node877 node1

private def node879 : MidTree 4 := .split 1 13 node653 node653

private def node880 : MidTree 4 := .split 3 25 node879 node1

private def node881 : MidTree 4 := .split 2 16 node878 node880

private def node882 : MidTree 4 := .split 1 21 node876 node876

private def node883 : MidTree 4 := .split 3 25 node882 node1

private def node884 : MidTree 4 := .split 1 21 node653 node653

private def node885 : MidTree 4 := .split 3 25 node884 node1

private def node886 : MidTree 4 := .split 2 16 node883 node885

private def node887 : MidTree 4 := .split 1 17 node881 node886

private def node888 : MidTree 4 := .split 3 32 node887 node1

private def node889 : MidTree 4 := .endState node888

private def node890 : MidTree 4 := .ask 4 ![node889, .empty, .empty, .empty]

private def node891 : MidTree 4 := .split 1 16 node565 node890

private def node892 : MidTree 4 := .split 0 2 node891 node891

private def node893 : MidTree 4 := .split 1 16 node565 node801

private def node894 : MidTree 4 := .split 0 2 node893 node893

private def node895 : MidTree 4 := .split 3 43 node892 node894

private def node896 : MidTree 4 := .split 1 15 node876 node876

private def node897 : MidTree 4 := .split 3 25 node896 node1

private def node898 : MidTree 4 := .split 1 15 node653 node653

private def node899 : MidTree 4 := .split 3 25 node898 node1

private def node900 : MidTree 4 := .split 2 16 node897 node899

private def node901 : MidTree 4 := .split 1 25 node876 node876

private def node902 : MidTree 4 := .split 3 25 node901 node1

private def node903 : MidTree 4 := .split 1 25 node653 node653

private def node904 : MidTree 4 := .split 3 25 node903 node1

private def node905 : MidTree 4 := .split 2 16 node902 node904

private def node906 : MidTree 4 := .split 1 20 node900 node905

private def node907 : MidTree 4 := .split 3 32 node906 node1

private def node908 : MidTree 4 := .endState node907

private def node909 : MidTree 4 := .ask 4 ![node908, .empty, .empty, .empty]

private def node910 : MidTree 4 := .split 1 18 node895 node909

private def node911 : MidTree 4 := .split 0 6 node891 node891

private def node912 : MidTree 4 := .split 0 6 node893 node893

private def node913 : MidTree 4 := .split 3 43 node911 node912

private def node914 : MidTree 4 := .split 1 18 node913 node909

private def node915 : MidTree 4 := .split 0 4 node910 node914

private def node916 : MidTree 4 := .split 3 39 node875 node915

private def node917 : MidTree 4 := .split 2 16 node690 node690

private def node918 : MidTree 4 := .split 3 19 node743 node917

private def node919 : MidTree 4 := .split 2 16 node43 node43

private def node920 : MidTree 4 := .split 3 19 node0 node919

private def node921 : MidTree 4 := .split 1 26 node918 node920

private def node922 : MidTree 4 := .split 3 28 node921 node1

private def node923 : MidTree 4 := .endState node922

private def node924 : MidTree 4 := .ask 4 ![node923, .empty, .empty, .empty]

private def node925 : MidTree 4 := .split 1 22 node916 node924

private def node926 : MidTree 4 := .split 0 8 node925 node1

private def node927 : MidTree 4 := .split 3 31 node847 node926

private def node928 : MidTree 4 := .split 1 30 node927 node845

private def node929 : MidTree 4 := .endState node928

private def node930 : MidTree 4 := .ask 8 ![node731, node824, node929, .empty]

private def node931 : MidTree 4 := .split 2 23 node40 node40

private def node932 : MidTree 4 := .split 3 31 node931 node1

private def node933 : MidTree 4 := .split 2 23 node727 node727

private def node934 : MidTree 4 := .split 3 31 node933 node1

private def node935 : MidTree 4 := .split 1 30 node932 node934

private def node936 : MidTree 4 := .endState node935

private def node937 : MidTree 4 := .ask 4 ![node936, .empty, .empty, .empty]

private def node938 : MidTree 4 := .split 2 18 node930 node937

private def node939 : MidTree 4 := .split 0 9 node938 node1

private def node940 : MidTree 4 := .split 2 27 node939 node645

private def node941 : MidTree 4 := .split 0 18 node940 node1

private def node942 : MidTree 4 := .endState node941

private def node943 : MidTree 4 := .ask 19 ![.empty, .empty, node723, node942]

private def node944 : MidTree 4 := .endState node943

private def node945 : MidTree 4 := .endState node845

private def node946 : MidTree 4 := .ask 4 ![node280, .empty, .empty, .empty]

private def node947 : MidTree 4 := .endState node946

private def node948 : MidTree 4 := .ask 15 ![.empty, node944, node945, node947]

private def node949 : MidTree 4 := .split 1 23 node724 node948

private def node950 : MidTree 4 := .split 2 23 node0 node949

private def node951 : MidTree 4 := .split 2 6 node180 node180

private def node952 : MidTree 4 := .split 0 22 node951 node951

private def node953 : MidTree 4 := .split 3 28 node952 node1

private def node954 : MidTree 4 := .split 2 18 node180 node180

private def node955 : MidTree 4 := .split 0 22 node954 node954

private def node956 : MidTree 4 := .split 3 28 node955 node1

private def node957 : MidTree 4 := .split 2 12 node953 node956

private def node958 : MidTree 4 := .split 0 38 node951 node951

private def node959 : MidTree 4 := .split 3 28 node958 node1

private def node960 : MidTree 4 := .split 0 38 node954 node954

private def node961 : MidTree 4 := .split 3 28 node960 node1

private def node962 : MidTree 4 := .split 2 12 node959 node961

private def node963 : MidTree 4 := .split 0 30 node957 node962

private def node964 : MidTree 4 := .split 3 18 node0 node963

private def node965 : MidTree 4 := .split 0 18 node2 node2

private def node966 : MidTree 4 := .split 3 14 node0 node965

private def node967 : MidTree 4 := .midState node966

private def node968 : MidTree 4 := .ask 17 ![.empty, .empty, node967, node236]

private def node969 : MidTree 4 := .split 0 20 node6 node6

private def node970 : MidTree 4 := .split 1 24 node969 node969

private def node971 : MidTree 4 := .split 3 29 node970 node1

private def node972 : MidTree 4 := .split 0 32 node6 node6

private def node973 : MidTree 4 := .split 1 24 node972 node972

private def node974 : MidTree 4 := .split 3 29 node973 node1

private def node975 : MidTree 4 := .split 0 26 node971 node974

private def node976 : MidTree 4 := .split 3 19 node0 node975

private def node977 : MidTree 4 := .endState node976

private def node978 : MidTree 4 := .ask 19 ![.empty, .empty, node977, node4]

private def node979 : MidTree 4 := .split 0 22 node968 node978

private def node980 : MidTree 4 := .split 3 9 node258 node979

private def node981 : MidTree 4 := .split 2 35 node60 node980

private def node982 : MidTree 4 := .split 1 20 node180 node180

private def node983 : MidTree 4 := .split 3 15 node0 node982

private def node984 : MidTree 4 := .endState node983

private def node985 : MidTree 4 := .ask 19 ![.empty, .empty, node984, .empty]

private def node986 : MidTree 4 := .split 2 37 node0 node322

private def node987 : MidTree 4 := .split 2 37 node0 node338

private def node988 : MidTree 4 := .split 3 2 node986 node987

private def node989 : MidTree 4 := .split 1 28 node321 node988

private def node990 : MidTree 4 := .split 2 35 node60 node989

private def node991 : MidTree 4 := .split 3 15 node0 node181

private def node992 : MidTree 4 := .endState node991

private def node993 : MidTree 4 := .ask 19 ![.empty, .empty, node992, .empty]

private def node994 : MidTree 4 := .split 2 37 node0 node367

private def node995 : MidTree 4 := .split 2 37 node0 node392

private def node996 : MidTree 4 := .split 3 7 node994 node995

private def node997 : MidTree 4 := .split 1 28 node993 node996

private def node998 : MidTree 4 := .split 2 35 node60 node997

private def node999 : MidTree 4 := .split 3 4 node990 node998

private def node1000 : MidTree 4 := .split 2 41 node322 node322

private def node1001 : MidTree 4 := .split 2 41 node338 node338

private def node1002 : MidTree 4 := .split 3 2 node1000 node1001

private def node1003 : MidTree 4 := .split 3 2 node322 node338

private def node1004 : MidTree 4 := .split 2 43 node1002 node1003

private def node1005 : MidTree 4 := .split 1 28 node321 node1004

private def node1006 : MidTree 4 := .split 2 41 node367 node367

private def node1007 : MidTree 4 := .split 2 41 node392 node392

private def node1008 : MidTree 4 := .split 3 7 node1006 node1007

private def node1009 : MidTree 4 := .split 3 7 node367 node392

private def node1010 : MidTree 4 := .split 2 43 node1008 node1009

private def node1011 : MidTree 4 := .split 1 28 node993 node1010

private def node1012 : MidTree 4 := .split 3 4 node1005 node1011

private def node1013 : MidTree 4 := .split 2 39 node999 node1012

private def node1014 : MidTree 4 := .split 1 24 node985 node1013

private def node1015 : MidTree 4 := .split 1 11 node180 node180

private def node1016 : MidTree 4 := .split 0 26 node1015 node1015

private def node1017 : MidTree 4 := .split 3 26 node1016 node1

private def node1018 : MidTree 4 := .split 1 17 node180 node180

private def node1019 : MidTree 4 := .split 0 26 node1018 node1018

private def node1020 : MidTree 4 := .split 3 26 node1019 node1

private def node1021 : MidTree 4 := .split 1 14 node1017 node1020

private def node1022 : MidTree 4 := .split 0 34 node1015 node1015

private def node1023 : MidTree 4 := .split 3 26 node1022 node1

private def node1024 : MidTree 4 := .split 0 34 node1018 node1018

private def node1025 : MidTree 4 := .split 3 26 node1024 node1

private def node1026 : MidTree 4 := .split 1 14 node1023 node1025

private def node1027 : MidTree 4 := .split 0 30 node1021 node1026

private def node1028 : MidTree 4 := .split 3 31 node1027 node1

private def node1029 : MidTree 4 := .split 0 26 node510 node510

private def node1030 : MidTree 4 := .split 3 26 node1029 node1

private def node1031 : MidTree 4 := .split 3 26 node254 node1

private def node1032 : MidTree 4 := .split 1 26 node1030 node1031

private def node1033 : MidTree 4 := .split 0 34 node510 node510

private def node1034 : MidTree 4 := .split 3 26 node1033 node1

private def node1035 : MidTree 4 := .split 3 26 node450 node1

private def node1036 : MidTree 4 := .split 1 26 node1034 node1035

private def node1037 : MidTree 4 := .split 0 30 node1032 node1036

private def node1038 : MidTree 4 := .split 3 31 node1037 node1

private def node1039 : MidTree 4 := .split 1 20 node1028 node1038

private def node1040 : MidTree 4 := .split 3 20 node0 node1039

private def node1041 : MidTree 4 := .endState node1040

private def node1042 : MidTree 4 := .ask 19 ![.empty, .empty, node1041, node4]

private def node1043 : MidTree 4 := .split 2 37 node0 node402

private def node1044 : MidTree 4 := .split 2 37 node0 node412

private def node1045 : MidTree 4 := .split 3 12 node1043 node1044

private def node1046 : MidTree 4 := .split 1 28 node387 node1045

private def node1047 : MidTree 4 := .split 2 35 node60 node1046

private def node1048 : MidTree 4 := .split 1 21 node254 node254

private def node1049 : MidTree 4 := .split 3 26 node1048 node1

private def node1050 : MidTree 4 := .split 1 21 node450 node450

private def node1051 : MidTree 4 := .split 3 26 node1050 node1

private def node1052 : MidTree 4 := .split 0 30 node1049 node1051

private def node1053 : MidTree 4 := .split 1 31 node254 node254

private def node1054 : MidTree 4 := .split 3 26 node1053 node1

private def node1055 : MidTree 4 := .split 1 31 node450 node450

private def node1056 : MidTree 4 := .split 3 26 node1055 node1

private def node1057 : MidTree 4 := .split 0 30 node1054 node1056

private def node1058 : MidTree 4 := .split 1 26 node1052 node1057

private def node1059 : MidTree 4 := .split 3 31 node1058 node1

private def node1060 : MidTree 4 := .split 3 20 node0 node1059

private def node1061 : MidTree 4 := .endState node1060

private def node1062 : MidTree 4 := .ask 19 ![.empty, .empty, node1061, node4]

private def node1063 : MidTree 4 := .split 2 37 node0 node444

private def node1064 : MidTree 4 := .split 2 37 node0 node465

private def node1065 : MidTree 4 := .split 3 17 node1063 node1064

private def node1066 : MidTree 4 := .split 1 28 node1062 node1065

private def node1067 : MidTree 4 := .split 2 35 node60 node1066

private def node1068 : MidTree 4 := .split 3 14 node1047 node1067

private def node1069 : MidTree 4 := .split 2 41 node402 node402

private def node1070 : MidTree 4 := .split 2 41 node412 node412

private def node1071 : MidTree 4 := .split 3 12 node1069 node1070

private def node1072 : MidTree 4 := .split 3 12 node402 node412

private def node1073 : MidTree 4 := .split 2 43 node1071 node1072

private def node1074 : MidTree 4 := .split 1 28 node387 node1073

private def node1075 : MidTree 4 := .split 2 41 node444 node444

private def node1076 : MidTree 4 := .split 2 41 node465 node465

private def node1077 : MidTree 4 := .split 3 17 node1075 node1076

private def node1078 : MidTree 4 := .split 3 17 node444 node465

private def node1079 : MidTree 4 := .split 2 43 node1077 node1078

private def node1080 : MidTree 4 := .split 1 28 node1062 node1079

private def node1081 : MidTree 4 := .split 3 14 node1074 node1080

private def node1082 : MidTree 4 := .split 2 39 node1068 node1081

private def node1083 : MidTree 4 := .split 1 24 node1042 node1082

private def node1084 : MidTree 4 := .split 3 9 node1014 node1083

private def node1085 : MidTree 4 := .split 2 31 node743 node1084

private def node1086 : MidTree 4 := .split 2 24 node6 node6

private def node1087 : MidTree 4 := .split 1 24 node1086 node1086

private def node1088 : MidTree 4 := .split 3 29 node1087 node1

private def node1089 : MidTree 4 := .split 2 37 node0 node466

private def node1090 : MidTree 4 := .split 3 22 node1089 node1

private def node1091 : MidTree 4 := .split 1 28 node5 node1090

private def node1092 : MidTree 4 := .split 2 35 node0 node1091

private def node1093 : MidTree 4 := .split 3 24 node1092 node1

private def node1094 : MidTree 4 := .split 2 41 node466 node466

private def node1095 : MidTree 4 := .split 3 22 node1094 node1

private def node1096 : MidTree 4 := .split 3 22 node466 node1

private def node1097 : MidTree 4 := .split 2 43 node1095 node1096

private def node1098 : MidTree 4 := .split 1 28 node5 node1097

private def node1099 : MidTree 4 := .split 3 24 node1098 node1

private def node1100 : MidTree 4 := .split 2 39 node1093 node1099

private def node1101 : MidTree 4 := .split 1 24 node295 node1100

private def node1102 : MidTree 4 := .split 3 29 node1101 node1

private def node1103 : MidTree 4 := .split 2 31 node1088 node1102

private def node1104 : MidTree 4 := .split 3 19 node1085 node1103

private def node1105 : MidTree 4 := .endState node1104

private def node1106 : MidTree 4 := .split 3 15 node0 node507

private def node1107 : MidTree 4 := .endState node1106

private def node1108 : MidTree 4 := .ask 19 ![.empty, .empty, node1107, .empty]

private def node1109 : MidTree 4 := .split 2 37 node0 node89

private def node1110 : MidTree 4 := .split 0 25 node299 node299

private def node1111 : MidTree 4 := .split 3 19 node0 node1110

private def node1112 : MidTree 4 := .split 1 34 node2 node2

private def node1113 : MidTree 4 := .split 0 25 node1112 node1112

private def node1114 : MidTree 4 := .split 3 19 node0 node1113

private def node1115 : MidTree 4 := .split 1 30 node1111 node1114

private def node1116 : MidTree 4 := .split 0 33 node299 node299

private def node1117 : MidTree 4 := .split 3 19 node0 node1116

private def node1118 : MidTree 4 := .split 0 33 node1112 node1112

private def node1119 : MidTree 4 := .split 3 19 node0 node1118

private def node1120 : MidTree 4 := .split 1 30 node1117 node1119

private def node1121 : MidTree 4 := .split 0 29 node1115 node1120

private def node1122 : MidTree 4 := .split 3 12 node0 node1121

private def node1123 : MidTree 4 := .endState node1122

private def node1124 : MidTree 4 := .ask 19 ![.empty, .empty, node1123, .empty]

private def node1125 : MidTree 4 := .split 0 30 node1124 node23

private def node1126 : MidTree 4 := .split 2 37 node0 node1125

private def node1127 : MidTree 4 := .split 3 2 node1109 node1126

private def node1128 : MidTree 4 := .split 0 31 node1127 node23

private def node1129 : MidTree 4 := .split 2 35 node60 node1128

private def node1130 : MidTree 4 := .split 2 37 node0 node128

private def node1131 : MidTree 4 := .split 0 29 node180 node180

private def node1132 : MidTree 4 := .split 3 15 node0 node1131

private def node1133 : MidTree 4 := .endState node1132

private def node1134 : MidTree 4 := .ask 19 ![.empty, .empty, node1133, .empty]

private def node1135 : MidTree 4 := .split 0 30 node1134 node23

private def node1136 : MidTree 4 := .split 2 37 node0 node1135

private def node1137 : MidTree 4 := .split 3 7 node1130 node1136

private def node1138 : MidTree 4 := .split 0 31 node1137 node23

private def node1139 : MidTree 4 := .split 2 35 node60 node1138

private def node1140 : MidTree 4 := .split 3 4 node1129 node1139

private def node1141 : MidTree 4 := .split 0 28 node1108 node1140

private def node1142 : MidTree 4 := .split 2 41 node89 node89

private def node1143 : MidTree 4 := .split 2 41 node1125 node1125

private def node1144 : MidTree 4 := .split 3 2 node1142 node1143

private def node1145 : MidTree 4 := .split 0 31 node1144 node23

private def node1146 : MidTree 4 := .split 3 2 node89 node1125

private def node1147 : MidTree 4 := .split 0 31 node1146 node23

private def node1148 : MidTree 4 := .split 2 43 node1145 node1147

private def node1149 : MidTree 4 := .split 2 41 node128 node128

private def node1150 : MidTree 4 := .split 2 41 node1135 node1135

private def node1151 : MidTree 4 := .split 3 7 node1149 node1150

private def node1152 : MidTree 4 := .split 0 31 node1151 node23

private def node1153 : MidTree 4 := .split 3 7 node128 node1135

private def node1154 : MidTree 4 := .split 0 31 node1153 node23

private def node1155 : MidTree 4 := .split 2 43 node1152 node1154

private def node1156 : MidTree 4 := .split 3 4 node1148 node1155

private def node1157 : MidTree 4 := .split 0 28 node1108 node1156

private def node1158 : MidTree 4 := .split 2 39 node1141 node1157

private def node1159 : MidTree 4 := .split 0 17 node180 node180

private def node1160 : MidTree 4 := .split 1 26 node1159 node1159

private def node1161 : MidTree 4 := .split 3 26 node1160 node1

private def node1162 : MidTree 4 := .split 3 26 node181 node1

private def node1163 : MidTree 4 := .split 0 20 node1161 node1162

private def node1164 : MidTree 4 := .split 1 34 node1159 node1159

private def node1165 : MidTree 4 := .split 3 26 node1164 node1

private def node1166 : MidTree 4 := .split 3 26 node184 node1

private def node1167 : MidTree 4 := .split 0 20 node1165 node1166

private def node1168 : MidTree 4 := .split 1 30 node1163 node1167

private def node1169 : MidTree 4 := .split 3 31 node1168 node1

private def node1170 : MidTree 4 := .split 0 30 node181 node181

private def node1171 : MidTree 4 := .split 3 26 node1170 node1

private def node1172 : MidTree 4 := .split 0 30 node184 node184

private def node1173 : MidTree 4 := .split 3 26 node1172 node1

private def node1174 : MidTree 4 := .split 1 30 node1171 node1173

private def node1175 : MidTree 4 := .split 3 31 node1174 node1

private def node1176 : MidTree 4 := .split 0 25 node1169 node1175

private def node1177 : MidTree 4 := .split 3 20 node0 node1176

private def node1178 : MidTree 4 := .endState node1177

private def node1179 : MidTree 4 := .ask 19 ![.empty, .empty, node1178, node4]

private def node1180 : MidTree 4 := .split 2 37 node0 node138

private def node1181 : MidTree 4 := .split 2 37 node0 node165

private def node1182 : MidTree 4 := .split 3 12 node1180 node1181

private def node1183 : MidTree 4 := .split 0 31 node1182 node23

private def node1184 : MidTree 4 := .split 2 35 node60 node1183

private def node1185 : MidTree 4 := .split 2 37 node0 node171

private def node1186 : MidTree 4 := .split 2 37 node0 node198

private def node1187 : MidTree 4 := .split 3 17 node1185 node1186

private def node1188 : MidTree 4 := .split 0 31 node1187 node23

private def node1189 : MidTree 4 := .split 2 35 node60 node1188

private def node1190 : MidTree 4 := .split 3 14 node1184 node1189

private def node1191 : MidTree 4 := .split 0 28 node1179 node1190

private def node1192 : MidTree 4 := .split 2 41 node138 node138

private def node1193 : MidTree 4 := .split 2 41 node165 node165

private def node1194 : MidTree 4 := .split 3 12 node1192 node1193

private def node1195 : MidTree 4 := .split 0 31 node1194 node23

private def node1196 : MidTree 4 := .split 3 12 node138 node165

private def node1197 : MidTree 4 := .split 0 31 node1196 node23

private def node1198 : MidTree 4 := .split 2 43 node1195 node1197

private def node1199 : MidTree 4 := .split 2 41 node171 node171

private def node1200 : MidTree 4 := .split 2 41 node198 node198

private def node1201 : MidTree 4 := .split 3 17 node1199 node1200

private def node1202 : MidTree 4 := .split 0 31 node1201 node23

private def node1203 : MidTree 4 := .split 3 17 node171 node198

private def node1204 : MidTree 4 := .split 0 31 node1203 node23

private def node1205 : MidTree 4 := .split 2 43 node1202 node1204

private def node1206 : MidTree 4 := .split 3 14 node1198 node1205

private def node1207 : MidTree 4 := .split 0 28 node1179 node1206

private def node1208 : MidTree 4 := .split 2 39 node1191 node1207

private def node1209 : MidTree 4 := .split 3 9 node1158 node1208

private def node1210 : MidTree 4 := .split 0 34 node1209 node23

private def node1211 : MidTree 4 := .split 2 31 node0 node1210

private def node1212 : MidTree 4 := .split 0 28 node6 node6

private def node1213 : MidTree 4 := .split 2 24 node1212 node1212

private def node1214 : MidTree 4 := .split 3 29 node1213 node1

private def node1215 : MidTree 4 := .split 0 40 node6 node6

private def node1216 : MidTree 4 := .split 2 24 node1215 node1215

private def node1217 : MidTree 4 := .split 3 29 node1216 node1

private def node1218 : MidTree 4 := .split 0 34 node1214 node1217

private def node1219 : MidTree 4 := .split 0 30 node265 node23

private def node1220 : MidTree 4 := .split 2 37 node0 node1219

private def node1221 : MidTree 4 := .split 3 22 node1220 node1

private def node1222 : MidTree 4 := .split 0 31 node1221 node23

private def node1223 : MidTree 4 := .split 2 35 node0 node1222

private def node1224 : MidTree 4 := .split 3 24 node1223 node1

private def node1225 : MidTree 4 := .split 0 28 node295 node1224

private def node1226 : MidTree 4 := .split 2 41 node1219 node1219

private def node1227 : MidTree 4 := .split 3 22 node1226 node1

private def node1228 : MidTree 4 := .split 0 31 node1227 node23

private def node1229 : MidTree 4 := .split 3 22 node1219 node1

private def node1230 : MidTree 4 := .split 0 31 node1229 node23

private def node1231 : MidTree 4 := .split 2 43 node1228 node1230

private def node1232 : MidTree 4 := .split 3 24 node1231 node1

private def node1233 : MidTree 4 := .split 0 28 node295 node1232

private def node1234 : MidTree 4 := .split 2 39 node1225 node1233

private def node1235 : MidTree 4 := .split 3 29 node1234 node1

private def node1236 : MidTree 4 := .split 0 34 node1235 node23

private def node1237 : MidTree 4 := .split 2 31 node1218 node1236

private def node1238 : MidTree 4 := .split 3 19 node1211 node1237

private def node1239 : MidTree 4 := .endState node1238

private def node1240 : MidTree 4 := .split 1 24 node1212 node1212

private def node1241 : MidTree 4 := .split 3 29 node1240 node1

private def node1242 : MidTree 4 := .split 1 24 node1215 node1215

private def node1243 : MidTree 4 := .split 3 29 node1242 node1

private def node1244 : MidTree 4 := .split 0 34 node1241 node1243

private def node1245 : MidTree 4 := .split 3 19 node0 node1244

private def node1246 : MidTree 4 := .endState node1245

private def node1247 : MidTree 4 := .ask 15 ![node1105, node1239, node1246, node4]

private def node1248 : MidTree 4 := .split 0 30 node981 node1247

private def node1249 : MidTree 4 := .split 2 29 node180 node180

private def node1250 : MidTree 4 := .split 0 22 node1249 node1249

private def node1251 : MidTree 4 := .split 3 28 node1250 node1

private def node1252 : MidTree 4 := .split 0 22 node247 node295

private def node1253 : MidTree 4 := .split 3 28 node1252 node1

private def node1254 : MidTree 4 := .split 2 35 node1251 node1253

private def node1255 : MidTree 4 := .split 1 14 node25 node25

private def node1256 : MidTree 4 := .split 0 30 node1255 node1255

private def node1257 : MidTree 4 := .split 3 25 node1256 node1

private def node1258 : MidTree 4 := .split 1 26 node25 node25

private def node1259 : MidTree 4 := .split 0 30 node1258 node1258

private def node1260 : MidTree 4 := .split 3 25 node1259 node1

private def node1261 : MidTree 4 := .split 1 20 node1257 node1260

private def node1262 : MidTree 4 := .split 3 16 node0 node1261

private def node1263 : MidTree 4 := .endState node1262

private def node1264 : MidTree 4 := .ask 19 ![.empty, .empty, node1263, .empty]

private def node1265 : MidTree 4 := .split 1 21 node7 node7

private def node1266 : MidTree 4 := .split 3 20 node0 node1265

private def node1267 : MidTree 4 := .split 1 21 node10 node10

private def node1268 : MidTree 4 := .split 3 20 node0 node1267

private def node1269 : MidTree 4 := .split 0 30 node1266 node1268

private def node1270 : MidTree 4 := .split 1 31 node7 node7

private def node1271 : MidTree 4 := .split 3 20 node0 node1270

private def node1272 : MidTree 4 := .split 1 31 node10 node10

private def node1273 : MidTree 4 := .split 3 20 node0 node1272

private def node1274 : MidTree 4 := .split 0 30 node1271 node1273

private def node1275 : MidTree 4 := .split 1 26 node1269 node1274

private def node1276 : MidTree 4 := .split 3 13 node0 node1275

private def node1277 : MidTree 4 := .endState node1276

private def node1278 : MidTree 4 := .ask 19 ![.empty, .empty, node1277, .empty]

private def node1279 : MidTree 4 := .split 2 37 node0 node362

private def node1280 : MidTree 4 := .split 3 2 node986 node1279

private def node1281 : MidTree 4 := .split 1 28 node1278 node1280

private def node1282 : MidTree 4 := .split 2 35 node60 node1281

private def node1283 : MidTree 4 := .split 1 21 node25 node25

private def node1284 : MidTree 4 := .split 0 30 node1283 node1283

private def node1285 : MidTree 4 := .split 3 25 node1284 node1

private def node1286 : MidTree 4 := .split 1 31 node25 node25

private def node1287 : MidTree 4 := .split 0 30 node1286 node1286

private def node1288 : MidTree 4 := .split 3 25 node1287 node1

private def node1289 : MidTree 4 := .split 1 26 node1285 node1288

private def node1290 : MidTree 4 := .split 3 16 node0 node1289

private def node1291 : MidTree 4 := .endState node1290

private def node1292 : MidTree 4 := .ask 19 ![.empty, .empty, node1291, .empty]

private def node1293 : MidTree 4 := .split 3 8 node994 node1043

private def node1294 : MidTree 4 := .split 1 28 node1292 node1293

private def node1295 : MidTree 4 := .split 2 35 node60 node1294

private def node1296 : MidTree 4 := .split 3 5 node1282 node1295

private def node1297 : MidTree 4 := .split 2 41 node362 node362

private def node1298 : MidTree 4 := .split 3 2 node1000 node1297

private def node1299 : MidTree 4 := .split 3 2 node322 node362

private def node1300 : MidTree 4 := .split 2 43 node1298 node1299

private def node1301 : MidTree 4 := .split 1 28 node1278 node1300

private def node1302 : MidTree 4 := .split 3 8 node1006 node1069

private def node1303 : MidTree 4 := .split 3 8 node367 node402

private def node1304 : MidTree 4 := .split 2 43 node1302 node1303

private def node1305 : MidTree 4 := .split 1 28 node1292 node1304

private def node1306 : MidTree 4 := .split 3 5 node1301 node1305

private def node1307 : MidTree 4 := .split 2 39 node1296 node1306

private def node1308 : MidTree 4 := .split 1 24 node1264 node1307

private def node1309 : MidTree 4 := .split 3 14 node1044 node1063

private def node1310 : MidTree 4 := .split 1 28 node431 node1309

private def node1311 : MidTree 4 := .split 2 35 node60 node1310

private def node1312 : MidTree 4 := .split 1 30 node5 node23

private def node1313 : MidTree 4 := .split 2 37 node0 node1312

private def node1314 : MidTree 4 := .split 3 20 node1064 node1313

private def node1315 : MidTree 4 := .split 1 28 node5 node1314

private def node1316 : MidTree 4 := .split 2 35 node0 node1315

private def node1317 : MidTree 4 := .split 3 17 node1311 node1316

private def node1318 : MidTree 4 := .split 3 14 node1070 node1075

private def node1319 : MidTree 4 := .split 3 14 node412 node444

private def node1320 : MidTree 4 := .split 2 43 node1318 node1319

private def node1321 : MidTree 4 := .split 1 28 node431 node1320

private def node1322 : MidTree 4 := .split 2 41 node1312 node1312

private def node1323 : MidTree 4 := .split 3 20 node1076 node1322

private def node1324 : MidTree 4 := .split 3 20 node465 node1312

private def node1325 : MidTree 4 := .split 2 43 node1323 node1324

private def node1326 : MidTree 4 := .split 1 28 node5 node1325

private def node1327 : MidTree 4 := .split 3 17 node1321 node1326

private def node1328 : MidTree 4 := .split 2 39 node1317 node1327

private def node1329 : MidTree 4 := .split 1 24 node5 node1328

private def node1330 : MidTree 4 := .split 3 11 node1308 node1329

private def node1331 : MidTree 4 := .split 2 31 node0 node1330

private def node1332 : MidTree 4 := .split 3 23 node1331 node1

private def node1333 : MidTree 4 := .endState node1332

private def node1334 : MidTree 4 := .split 1 30 node220 node220

private def node1335 : MidTree 4 := .split 3 25 node1334 node1

private def node1336 : MidTree 4 := .split 1 30 node396 node396

private def node1337 : MidTree 4 := .split 3 25 node1336 node1

private def node1338 : MidTree 4 := .split 0 25 node1335 node1337

private def node1339 : MidTree 4 := .split 3 16 node0 node1338

private def node1340 : MidTree 4 := .endState node1339

private def node1341 : MidTree 4 := .ask 19 ![.empty, .empty, node1340, .empty]

private def node1342 : MidTree 4 := .split 2 37 node0 node104

private def node1343 : MidTree 4 := .split 3 2 node1109 node1342

private def node1344 : MidTree 4 := .split 0 31 node1343 node23

private def node1345 : MidTree 4 := .split 2 35 node60 node1344

private def node1346 : MidTree 4 := .split 3 8 node1130 node1180

private def node1347 : MidTree 4 := .split 0 31 node1346 node23

private def node1348 : MidTree 4 := .split 2 35 node60 node1347

private def node1349 : MidTree 4 := .split 3 5 node1345 node1348

private def node1350 : MidTree 4 := .split 0 28 node1341 node1349

private def node1351 : MidTree 4 := .split 2 41 node104 node104

private def node1352 : MidTree 4 := .split 3 2 node1142 node1351

private def node1353 : MidTree 4 := .split 0 31 node1352 node23

private def node1354 : MidTree 4 := .split 0 31 node105 node23

private def node1355 : MidTree 4 := .split 2 43 node1353 node1354

private def node1356 : MidTree 4 := .split 3 8 node1149 node1192

private def node1357 : MidTree 4 := .split 0 31 node1356 node23

private def node1358 : MidTree 4 := .split 0 31 node139 node23

private def node1359 : MidTree 4 := .split 2 43 node1357 node1358

private def node1360 : MidTree 4 := .split 3 5 node1355 node1359

private def node1361 : MidTree 4 := .split 0 28 node1341 node1360

private def node1362 : MidTree 4 := .split 2 39 node1350 node1361

private def node1363 : MidTree 4 := .split 0 34 node1362 node23

private def node1364 : MidTree 4 := .split 3 14 node1181 node1185

private def node1365 : MidTree 4 := .split 0 31 node1364 node23

private def node1366 : MidTree 4 := .split 2 35 node60 node1365

private def node1367 : MidTree 4 := .split 2 37 node0 node199

private def node1368 : MidTree 4 := .split 3 20 node1186 node1367

private def node1369 : MidTree 4 := .split 0 31 node1368 node23

private def node1370 : MidTree 4 := .split 2 35 node0 node1369

private def node1371 : MidTree 4 := .split 3 17 node1366 node1370

private def node1372 : MidTree 4 := .split 0 28 node5 node1371

private def node1373 : MidTree 4 := .split 3 14 node1193 node1199

private def node1374 : MidTree 4 := .split 0 31 node1373 node23

private def node1375 : MidTree 4 := .split 0 31 node172 node23

private def node1376 : MidTree 4 := .split 2 43 node1374 node1375

private def node1377 : MidTree 4 := .split 2 41 node199 node199

private def node1378 : MidTree 4 := .split 3 20 node1200 node1377

private def node1379 : MidTree 4 := .split 0 31 node1378 node23

private def node1380 : MidTree 4 := .split 0 31 node200 node23

private def node1381 : MidTree 4 := .split 2 43 node1379 node1380

private def node1382 : MidTree 4 := .split 3 17 node1376 node1381

private def node1383 : MidTree 4 := .split 0 28 node5 node1382

private def node1384 : MidTree 4 := .split 2 39 node1372 node1383

private def node1385 : MidTree 4 := .split 0 34 node1384 node23

private def node1386 : MidTree 4 := .split 3 11 node1363 node1385

private def node1387 : MidTree 4 := .split 2 31 node0 node1386

private def node1388 : MidTree 4 := .split 3 23 node1387 node1

private def node1389 : MidTree 4 := .endState node1388

private def node1390 : MidTree 4 := .ask 15 ![node1333, node1389, node215, node4]

private def node1391 : MidTree 4 := .split 0 30 node1254 node1390

private def node1392 : MidTree 4 := .split 3 18 node1248 node1391

private def node1393 : MidTree 4 := .split 2 23 node964 node1392

private def node1394 : MidTree 4 := .endState node1393

private def node1395 : MidTree 4 := .split 1 6 node180 node180

private def node1396 : MidTree 4 := .split 0 22 node1395 node1395

private def node1397 : MidTree 4 := .split 3 28 node1396 node1

private def node1398 : MidTree 4 := .split 1 18 node180 node180

private def node1399 : MidTree 4 := .split 0 22 node1398 node1398

private def node1400 : MidTree 4 := .split 3 28 node1399 node1

private def node1401 : MidTree 4 := .split 1 12 node1397 node1400

private def node1402 : MidTree 4 := .split 0 38 node1395 node1395

private def node1403 : MidTree 4 := .split 3 28 node1402 node1

private def node1404 : MidTree 4 := .split 0 38 node1398 node1398

private def node1405 : MidTree 4 := .split 3 28 node1404 node1

private def node1406 : MidTree 4 := .split 1 12 node1403 node1405

private def node1407 : MidTree 4 := .split 0 30 node1401 node1406

private def node1408 : MidTree 4 := .split 3 18 node0 node1407

private def node1409 : MidTree 4 := .split 0 22 node388 node388

private def node1410 : MidTree 4 := .split 3 28 node1409 node1

private def node1411 : MidTree 4 := .split 1 40 node180 node180

private def node1412 : MidTree 4 := .split 0 22 node1411 node1411

private def node1413 : MidTree 4 := .split 3 28 node1412 node1

private def node1414 : MidTree 4 := .split 1 34 node1410 node1413

private def node1415 : MidTree 4 := .split 0 38 node388 node388

private def node1416 : MidTree 4 := .split 3 28 node1415 node1

private def node1417 : MidTree 4 := .split 0 38 node1411 node1411

private def node1418 : MidTree 4 := .split 3 28 node1417 node1

private def node1419 : MidTree 4 := .split 1 34 node1416 node1418

private def node1420 : MidTree 4 := .split 0 30 node1414 node1419

private def node1421 : MidTree 4 := .split 3 18 node0 node1420

private def node1422 : MidTree 4 := .split 1 23 node1408 node1421

private def node1423 : MidTree 4 := .endState node1422

private def node1424 : MidTree 4 := .ask 12 ![node217, node1394, node1423, node4]

private def node1425 : MidTree 4 := .split 0 22 node950 node1424

private def node1426 : MidTree 4 := .endState node1425

private def node1427 : MidTree 4 := .ask 8 ![node250, node564, node644, node1426]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified : node1427.check 23 ![4,4,4,11] ![2,2,2,6] (equalGuardCells 23) 9 none (equalGuardCells 23) = true := by decide

theorem equal_mid_44411_dead (s : CenteredState 4 23) : ¬ MidSurvives 23 ![4,4,4,11] ![2,2,2,6] (equalGuardCells 23) 9 s := by
  intro h; exact node1427.sound _ _ _ _ _ verified h.1 h

end Patrolling
