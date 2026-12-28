/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelRelationsThree
public import QED.FourLoop.LoopC.NumC.Point.Moves
public import QED.FourLoop.LoopC.NumC.Point.Rel211.Goal
meta import QED.FourLoop.LoopC.NumC.Point.Changes
import QED.FourLoop.LoopB.Gen.Stages
meta import QED.FourLoop.LoopB.Gen.Stages
meta import QED.FourLoop.LoopC.NumC.Point.Rel211.Text

/-!
# The multipliers of the certificate for the function 211 at `x = 1`

The relations which reduce the combination `goal` to 98 functions at the mass `1`. The command
computes the multipliers from the text and defines the tables without the rows.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Point.Rel211

label_solution one (families := 5, 6, 7) (width := 272) (changes := chPoint) (moves := "
0 - 1 - 2 - h l m n 3 - g l m n 4 - f l m n 5 - e l m n 6 - b c l m n 7 - e l m 8 - l m 9 - k l m
n 10 - j l m n 11 - i l m n 12 - d l m n 13 - d l m n 14 - d l m n 15 - d l 16 - g l m n 17 - a b
l m n 18 - f l m n 19 - 20 - l m 21 - 22 - d l m n 23 - h l m 24 - d l m n 25 - 26 - j l 27 - 28
- a l 29 - h l 30 - 31 - d 32 - 33 - l 34 - 35 - h l m n 36 - b l m n 37 h m 38 - l 39 - b c l m
n 40 - 41 - e l m n 42 - 43 - 44 - h i l m n 45 - a i l 46 - a b l m n 47 - a i m 48 - m n 49 - b
c h l m n 50 - a c h l m n 51 - a c h l m n 52 - d e de ee l m em n 53 - b c e l m n 54 - d m 55
- k l 56 - d m 57 - b c l m 58 - h l m 59 - 60 - i l m n 61 - i 62 - i l 63 - c g i l m n 64 - m
n 65 - d e g m n 66 - d j 67 - 68 - 69 - 70 - a k l m 71 - 72 - f 73 - 74 - a c 75 - 76 - c e k l
m n 77 - a b e l m n 78 - d 79 - 80 - 81 - c h l 82 - d n 83 - g h l m n 84 - a i m n 85 - a b i
l m n 86 - 87 - 88 - c g l m n 89 - 90 - d g m n 91 - 92 - d h l 93 - d 94 - g j l m n 95 - i l m
n 96 - a 97 - d h l 98 - 99 - h l 100 - 101 - c l m n 102 - 103 - b d e 104 - h l m n 105 - 106 -
107 m 108 - 109 - 110 - 111 - b h l m n 112 - 113 - 114 - h m 115 - e h l m n 116 - b 117 - d h m
118 - 119 - c e l m n 120 - b c k l m n 121 - b c l m 122 - f j l m 123 - a e g j l m n 124 - d f
l m n 125 - d l m 126 - d f l m n 127 - l 128 - d e h m n 129 - b c g l m n 130 - m n 131 - a 132
- a c e f l m n 133 - 134 - a 135 - 136 a c 137 - 138 - k l m n 139 - 140 - b c i l m n 141 - 142
- d g m n 143 - d 144 - 145 - g l n 146 - m 147 - d m 148 - e l m n 149 - 150 - c g j k l m n 151
- b f k l m n 152 - 153 - a b k l m n 154 - 155 - 156 - c g l m 157 - g m n 158 - c g k l m 159 -
160 - 161 - 162 - 163 - 164 - 165 - c e 166 - a c 167 - c 168 - 169 - 170 - 171 - 172 - d 173 -
174 - 175 - d m 176 - a d m 177 - 178 - h l m n 179 - a d m 180 - a h i l m n 181 - l m n 182 - a
e i l m n 183 - a 184 - 185 - 186 - 187 - c d l m n 188 - c d l m n 189 - c f j k l m n 190 - k m
191 - d e l m 192 - 193 - 194 - 195 - d k l m 196 - 197 - 198 - 199 - 200 - 201 - 202 - e h l 203
- b e j l 204 - e m 205 - e h i l 206 - a b l 207 - 208 - m n 209 - 210 - f m 211 - 212 - d g i m
213 - a b d g l n 214 - c m n 215 - a c i l m n 216 - 217 - 218 - n 219 - 220 - 221 - 222 - c e l
223 - 224 - c m 225 - h 226 - 227 - 228 - 229 - 230 - 231 - 232 - a 233 - 234 - g i m 235 - d 236
- j k l m n 237 - a b d 238 - g 239 - a l 240 - b f i 241 - f i l 242 - f l 243 - f l n 244 - a c
e h l m n 245 - k m n 246 - a 247 - 248 - a c f k n")
  (text := [text0, text1, text2, text3, text4])
  (target := goal)
  (functions := [
    0x566668878866666, 0x566668878676676, 0x566667986867676, 0x566686776867677,
    0x566668877677676, 0x566667886777676, 0x566678787776666, 0x566667876867776,
    0x566667877867766, 0x566668977767766, 0x566687867867667, 0x666678877696676,
    0x566687667777767, 0x566677876777676, 0x566678776777766, 0x566676877767677,
    0x566687767776677, 0x566677787776667, 0x566687777767667, 0x566677867777676,
    0x566667877767776, 0x566677786777676, 0x566678677767767, 0x566677777686677,
    0x566677776867677, 0x566677777877666, 0x566667876777776, 0x566686776777677,
    0x566687676777767, 0x566677777867667, 0x566667877777676, 0x666676977777676,
    0x666688677777766, 0x566688776777766, 0x566666977777677, 0x666677777696677,
    0x566688777677667, 0x666668777867776, 0x666676877867677, 0x666677777696767,
    0x566697677777667, 0x766666a77777767, 0x666666a77777776, 0x566677776777677,
    0x566677776777776, 0x566677767777677, 0x566677777767767, 0x566677777677677,
    0x566677767777767, 0x666677777777676, 0x566677777777676, 0x566677777777667,
    0x666686777777767, 0x666676877777677, 0x566668777777776, 0x566686777777677,
    0x566677877777676, 0x566687777777676, 0x566677778767767, 0x566677877777667,
    0x666677777867677, 0x666668777777776, 0x666677877777676, 0x666678777777766,
    0x666678777777676, 0x666677777867767, 0x666677877777766, 0x766687677777767,
    0x766687777777667, 0x566677778767776, 0x566677777867767, 0x566677777777677,
    0x566677777777776, 0x566677777777767, 0x666677777777776, 0x666677777777677,
    0x666677777777767, 0x766677777777767, 0x566677777777577, 0x666677777777775,
    0x566677778776667, 0x566678778667767, 0x566676886777677, 0x566678677867767,
    0x566668877777676, 0x566686877767677, 0x666667977867776, 0x666686877867677,
    0x666668877867776, 0x666677777867776, 0x566666a76777777, 0x566666a77767777,
    0x566677777767776, 0x666677777777766, 0x566677776777767, 0x566678767777677,
    0x566687776777776, 0x766677777777757])
  (cut := 200000)

end QED.FourLoop.LoopC.NumC.Point.Rel211

end
