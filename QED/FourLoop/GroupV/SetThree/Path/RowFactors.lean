/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Common
public import QED.FourLoop.GroupV.Path.SectorSound

/-!
# The factors of the denominators in the rows along the path of set 3

The rows of the functions and of their slopes, the elimination of the labels with nine and more
lines and the change of the columns have denominators whose factors are not all in the list
`Common.factors` of the sectors. The list `factors` has the 45 of these factors that are in
`Common.factors`, with the same numbers, and 17 new ones. The number 36 has the same factor as
there, the product of `1 + 3 z` and `3 + 5 z + z ^ 2`: with it the denominators of the values of the
labels can be used for the rows. The numbers that are left have the factor `1`. The factor `e = d -
4` has the number 20, and no other factor vanishes at `e = 0`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.RowFactors

/-- The factor `-3 + 3 z - 10 e + 6 z e + 9 e ^ 2 + 3 z e ^ 2`. -/
def F3 : Factor := ⟨.c 3 1 2 (.c 9 0 2 (.c 6 1 1 (.c 3 1 0 .z))), .c 10 0 1 (.c 3 0 0 .z), 1, 2⟩

/-- The factor `-2 + 3 e + z e`. -/
def F4 : Factor := ⟨.c 1 1 1 (.c 3 0 1 .z), .c 2 0 0 .z, 1, 1⟩

/-- The factor `-1 - z + e + 3 z e`. -/
def F6 : Factor := ⟨.c 3 1 1 (.c 1 0 1 .z), .c 1 1 0 (.c 1 0 0 .z), 1, 1⟩

/-- The factor `-1 + z + 2 z e`. -/
def F7 : Factor := ⟨.c 2 1 1 (.c 1 1 0 .z), .c 1 0 0 .z, 1, 1⟩

/-- The factor `8 + z`. -/
def F10 : Factor := ⟨.c 1 1 0 (.c 8 0 0 .z), .z, 1, 0⟩

/-- The factor `-2 z + e + 3 z e`. -/
def F12 : Factor := ⟨.c 3 1 1 (.c 1 0 1 .z), .c 2 1 0 .z, 1, 1⟩

/-- The factor `2 z + 5 e + z e`. -/
def F13 : Factor := ⟨.c 1 1 1 (.c 5 0 1 (.c 2 1 0 .z)), .z, 1, 1⟩

/-- The factor `-7 + 22 z + z ^ 2`. -/
def F23 : Factor := ⟨.c 1 2 0 (.c 22 1 0 .z), .c 7 0 0 .z, 2, 0⟩

/-- The factor `-4 z + e + 2 z e + z ^ 2 e`. -/
def F26 : Factor := ⟨.c 1 2 1 (.c 2 1 1 (.c 1 0 1 .z)), .c 4 1 0 .z, 2, 1⟩

/-- The factor `4 z + e + 2 z e + z ^ 2 e`. -/
def F27 : Factor := ⟨.c 1 2 1 (.c 2 1 1 (.c 1 0 1 (.c 4 1 0 .z))), .z, 2, 1⟩

/-- The factor `1 + z - z ^ 2 - z ^ 3 - 2 e + 5 z e + 4 z ^ 2 e + z ^ 3 e`. -/
def F28 : Factor := ⟨.c 1 3 1 (.c 4 2 1 (.c 5 1 1 (.c 1 1 0 (.c 1 0 0 .z)))), .c 2 0 1 (.c 1 3 0
    (.c 1 2 0 .z)), 3, 1⟩

/-- A factor of degree 6 in `z` and degree 4 in `e`. -/
def F29 : Factor := ⟨.c 12 5 4 (.c 80 3 4 (.c 36 1 4 (.c 9 0 4 (.c 30 5 3 (.c 225 3 3 (.c 153 1 3
    (.c 39 0 3 (.c 180 4 2 (.c 174 1 2 (.c 50 0 2 (.c 2 6 1 (.c 27 2 1 (.c 10 0 1 (.c 6 6 0 (.c 60
    5 0 (.c 196 4 0 (.c 300 3 0 (.c 90 2 0 .z)))))))))))))))))), .c 71 4 4 (.c 34 2 4 (.c 2 6 3
    (.c 24 4 3 (.c 109 2 3 (.c 6 6 2 (.c 30 5 2 (.c 76 3 2 (.c 68 2 2 (.c 36 5 1 (.c 275 4 1 (.c
    363 3 1 (.c 29 1 1 (.c 96 1 0 (.c 12 0 0 .z)))))))))))))), 6, 4⟩

/-- The factor `1 + 3 z`. -/
def F31 : Factor := ⟨.c 3 1 0 (.c 1 0 0 .z), .z, 1, 0⟩

/-- The factor `1 - 3 z + z ^ 2`. -/
def F32 : Factor := ⟨.c 1 2 0 (.c 1 0 0 .z), .c 3 1 0 .z, 2, 0⟩

/-- The factor `5 + 7 z - 5 z ^ 2 + z ^ 3`. -/
def F33 : Factor := ⟨.c 1 3 0 (.c 7 1 0 (.c 5 0 0 .z)), .c 5 2 0 .z, 3, 0⟩

/-- The factor `43 + 27 z - 7 z ^ 2 + z ^ 3`. -/
def F34 : Factor := ⟨.c 1 3 0 (.c 27 1 0 (.c 43 0 0 .z)), .c 7 2 0 .z, 3, 0⟩

/-- The factor `-6 - 48 z + 45 z ^ 2 + 150 z ^ 3 + 98 z ^ 4 + 30 z ^ 5 + 3 z ^ 6`. -/
def F35 : Factor := ⟨.c 3 6 0 (.c 30 5 0 (.c 98 4 0 (.c 150 3 0 (.c 45 2 0 .z)))), .c 48 1 0 (.c 6
    0 0 .z), 6, 0⟩

/-- The factor `1`, for numbers that are not used. -/
def one : Factor := ⟨.c 1 0 0 .z, .z, 0, 0⟩

/-- The factors as a tree. -/
noncomputable def factorTree : LookupTree Factor :=
  .node Common.F0 (.node Common.F1 (.node F3 (.node F7 (.node Common.F15 (.node F31 (.node
  Common.F63 .nil .nil) .nil) (.node Common.F47 .nil .nil)) (.node F23 (.node Common.F39 .nil
  .nil) (.node Common.F55 .nil .nil))) (.node Common.F11 (.node Common.F19 (.node F35 .nil .nil)
  (.node Common.F51 .nil .nil)) (.node F27 (.node Common.F43 .nil .nil) (.node Common.F59 .nil
  .nil)))) (.node Common.F5 (.node Common.F9 (.node Common.F17 (.node F33 .nil .nil) (.node
  Common.F49 .nil .nil)) (.node Common.F25 (.node Common.F41 .nil .nil) (.node Common.F57 .nil
  .nil))) (.node F13 (.node Common.F21 (.node Common.F37 .nil .nil) (.node Common.F53 .nil .nil))
  (.node F29 (.node Common.F45 .nil .nil) (.node Common.F61 .nil .nil))))) (.node Common.F2 (.node
  F4 (.node Common.F8 (.node Common.F16 (.node F32 .nil .nil) (.node Common.F48 .nil .nil)) (.node
  Common.F24 (.node Common.F40 .nil .nil) (.node Common.F56 .nil .nil))) (.node F12 (.node
  Common.F20 (.node Common.F36 .nil .nil) (.node Common.F52 .nil .nil)) (.node F28 (.node
  Common.F44 .nil .nil) (.node Common.F60 .nil .nil)))) (.node F6 (.node F10 (.node Common.F18
  (.node F34 .nil .nil) (.node Common.F50 .nil .nil)) (.node F26 (.node Common.F42 .nil .nil)
  (.node Common.F58 .nil .nil))) (.node Common.F14 (.node Common.F22 (.node Common.F38 .nil .nil)
  (.node Common.F54 .nil .nil)) (.node Common.F30 (.node one .nil .nil) (.node Common.F62 .nil
  .nil)))))

/-- **The factor with the number `i`.** -/
noncomputable def factors : ℕ → Factor := LookupTree.get one factorTree

/-- The factors are not zero. -/
theorem factors_ok : checkFactors factors 64 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.RowFactors

end
