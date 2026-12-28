/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public import QED.FourLoop.LoopC.NumC.Point.Changes
public meta import QED.FourLoop.LoopC.NumC.Point.Changes

/-!
# The table of moves for the point `x = 1` of group IV(c)

The moves of labels to another sector and the symmetries of the sectors which the certificates at
`x = 1` use, for each change of the momenta with the powers of the numerators that occur.

* `mvPoint`, `mvPoint_ok`: the table, and that it passes the test for the changes `chPoint`.

The number of a move has the number of the change in its lowest 8 bits. This file was written by a
program.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Point

/-- The changes whose number has the remainder 0 modulo 4. -/
noncomputable def mv0 : MTab := moves% moveTab 14 chPoint "
0 - 4 - f l m n 8 - l m 12 - d l m n 16 - g l m n 20 - l m 24 - d l m n 28 - a l 32 - 36 - b l m n
40 - 44 - h i l m n 48 - m n 52 - d e de ee l m em n 56 - d m 60 - i l m n 64 - m n 68 - 72 - f 76
- c e k l m n 80 - 84 - a i m n 88 - c g l m n 92 - d h l 96 - a 100 - 104 - h l m n 108 - 112 -
116 - b 120 - b c k l m n 124 - d f l m n 128 - d e h m n 132 - a c e f l m n 136 a c 140 - b c i
l m n 144 - 148 - e l m n 152 - 156 - c g l m 160 - 164 - 168 - 172 - d 176 - a d m 180 - a h i l
m n 184 - 188 - c d l m n 192 - 196 - 200 - 204 - e m 208 - m n 212 - d g i m 216 - 220 - 224 - c
m 228 - 232 - a 236 - j k l m n 240 - b f i 244 - a c e h l m n 248 - a c f k n"

theorem mv0_ok : mv0.ok 14 8 false chPoint = true := by
  decide +kernel

/-- The changes whose number has the remainder 1 modulo 4. -/
noncomputable def mv1 : MTab := moves% moveTab 14 chPoint "
1 - 5 - e l m n 9 - k l m n 13 - d l m n 17 - a b l m n 21 - 25 - 29 - h l 33 - l 37 h m 41 - e l
m n 45 - a i l 49 - b c h l m n 53 - b c e l m n 57 - b c l m 61 - i 65 - d e g m n 69 - 73 - 77 -
a b e l m n 81 - c h l 85 - a b i l m n 89 - 93 - d 97 - d h l 101 - c l m n 105 - 109 - 113 - 117
- d h m 121 - b c l m 125 - d l m 129 - b c g l m n 133 - 137 - 141 - 145 - g l n 149 - 153 - a b
k l m n 157 - g m n 161 - 165 - c e 169 - 173 - 177 - 181 - l m n 185 - 189 - c f j k l m n 193 -
197 - 201 - 205 - e h i l 209 - 213 - a b d g l n 217 - 221 - 225 - h 229 - 233 - 237 - a b d 241
- f i l 245 - k m n"

theorem mv1_ok : mv1.ok 14 8 false chPoint = true := by
  decide +kernel

/-- The changes whose number has the remainder 2 modulo 4. -/
noncomputable def mv2 : MTab := moves% moveTab 14 chPoint "
2 - h l m n 6 - b c l m n 10 - j l m n 14 - d l m n 18 - f l m n 22 - d l m n 26 - j l 30 - 34 -
38 - l 42 - 46 - a b l m n 50 - a c h l m n 54 - d m 58 - h l m 62 - i l 66 - d j 70 - a k l m 74
- a c 78 - d 82 - d n 86 - 90 - d g m n 94 - g j l m n 98 - 102 - 106 - 110 - 114 - h m 118 - 122
- f j l m 126 - d f l m n 130 - m n 134 - a 138 - k l m n 142 - d g m n 146 - m 150 - c g j k l m
n 154 - 158 - c g k l m 162 - 166 - a c 170 - 174 - 178 - h l m n 182 - a e i l m n 186 - 190 - k
m 194 - 198 - 202 - e h l 206 - a b l 210 - f m 214 - c m n 218 - n 222 - c e l 226 - 230 - 234 -
g i m 238 - g 242 - f l 246 - a"

theorem mv2_ok : mv2.ok 14 8 false chPoint = true := by
  decide +kernel

/-- The changes whose number has the remainder 3 modulo 4. -/
noncomputable def mv3 : MTab := moves% moveTab 14 chPoint "
3 - g l m n 7 - e l m 11 - i l m n 15 - d l 19 - 23 - h l m 27 - 31 - d 35 - h l m n 39 - b c l m
n 43 - 47 - a i m 51 - a c h l m n 55 - k l 59 - 63 - c g i l m n 67 - 71 - 75 - 79 - 83 - g h l m
n 87 - 91 - 95 - i l m n 99 - h l 103 - b d e 107 m 111 - b h l m n 115 - e h l m n 119 - c e l m
n 123 - a e g j l m n 127 - l 131 - a 135 - 139 - 143 - d 147 - d m 151 - b f k l m n 155 - 159 -
163 - 167 - c 171 - 175 - d m 179 - a d m 183 - a 187 - c d l m n 191 - d e l m 195 - d k l m 199
- 203 - b e j l 207 - 211 - 215 - a c i l m n 219 - 223 - 227 - 231 - 235 - d 239 - a l 243 - f l
n 247 -"

theorem mv3_ok : mv3.ok 14 8 false chPoint = true := by
  decide +kernel

/-- **The table of moves.** -/
noncomputable def mvPoint : MTab := .nd (.nd mv0 mv2) (.nd mv1 mv3)

/-- **The table passes the test.** -/
theorem mvPoint_ok : mvPoint.ok 14 8 false chPoint = true :=
  have h {l r : MTab} (hl : l.ok 14 8 false chPoint = true) (hr : r.ok 14 8 false chPoint = true) :
      (MTab.nd l r).ok 14 8 false chPoint = true := by rw [MTab.ok, hl, hr]; rfl
  h (h mv0_ok mv2_ok) (h mv1_ok mv3_ok)

end QED.FourLoop.LoopC.NumC.Point

end
