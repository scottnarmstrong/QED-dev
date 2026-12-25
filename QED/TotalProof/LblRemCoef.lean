/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemParts
import QED.TotalProof.LblRemCoefA
import QED.TotalProof.LblRemCoefB
import QED.TotalProof.LblRemCoefC
import QED.TotalProof.LblRemCoefD

/-!
# The numerators of the light-by-light kernels

`partCoef`: the statement `PartCoef i` for all twelve terms.
-/

public section

namespace QED.TotalProof.Lbl

/-- Part B of the remainder estimate. -/
theorem partCoef (i : Fin 12) : PartCoef i := by
  fin_cases i
  exacts [partCoef_1, partCoef_2, partCoef_3, partCoef_4, partCoef_5, partCoef_6, partCoef_7,
    partCoef_8, partCoef_9, partCoef_10, partCoef_11, partCoef_12]

end QED.TotalProof.Lbl

end
