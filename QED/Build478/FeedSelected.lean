/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Rows.EndText
public meta import QED.Build478.GradeRead

/-! # The selected upper coordinates in the original ordering -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478.Closure

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB QED.FourLoop.GroupV.LegsGraded
open Polynomial

noncomputable section

stored_marks selected count 857 "
   0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34
    35 36 37 38 39 40 41 42 44 45 46 47 48 49 50 51 52 53 54 55 57 58 60 61 62 63 64 65 66 67 68
    69 70 71 72 73 74 75 76 77 78 79 80 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101
    102 103 105 107 109 110 111 113 115 116 138 152 155 156 157 158 159 161 164 165 166 169 170
    171 172 173 174 175 176 177 178 179 180 181 186 187 189 190 191 192 193 194 195 196 197 198
    199 200 201 202 203 204 205 206 212 213 214 215 216 217 218 219 220 222 223 224 225 226 227
    228 229 230 231 232 233 234 235 236 237 238 247 251 253 263 273 274 277 290 294 297 299 300
    306 308 310 311 312 318 319 320 327 328 424 429 564 588 589 599 600 604 605 611 675
"

grade_table positions 210 "
0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 3
6 37 38 39 40 41 42 44 45 46 47 48 49 50 51 52 53 54 55 57 58 60 61 62 63 64 65 66 67 68 69 70 71 7
2 73 74 75 76 77 78 79 80 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 105 10
7 109 110 111 113 115 116 138 152 155 156 157 158 159 161 164 165 166 169 170 171 172 173 174 175 1
76 177 178 179 180 181 186 187 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 
206 212 213 214 215 216 217 218 219 220 222 223 224 225 226 227 228 229 230 231 232 233 234 235 236
 237 238 247 251 253 263 273 274 277 290 294 297 299 300 306 308 310 311 312 318 319 320 327 328 42
4 429 564 588 589 599 600 604 605 611 675"


/-- The original path position of a selected upper function. -/
def selectedIndex (i : Fin 210) : Fin 857 :=
  ⟨positions.get i, (show ∀ j : Fin 210, positions.get j < 857 from by
    decide +kernel) i⟩

/-- The chosen functions occupy distinct original positions. -/
theorem selected_injective : Function.Injective selectedIndex := by
  change ∀ i j : Fin 210, selectedIndex i = selectedIndex j → i = j
  decide +kernel

/-- The zero-based embedding of the upper row in the physical ordering. -/
def selectedEmbedding : Fin 210 ↪ Fin 857 := ⟨selectedIndex, selected_injective⟩

/-- Selection is exact in both directions. -/
theorem selected_range (i : Fin 857) :
    selected.get i = true ↔ i ∈ Set.range selectedEmbedding :=
  (show ∀ j : Fin 857, selected.get j = true ↔
    ∃ k : Fin 210, selectedIndex k = j from by decide +kernel) i

end

end QED.FourLoop.GroupV.LegsGraded.Feed478.Closure
