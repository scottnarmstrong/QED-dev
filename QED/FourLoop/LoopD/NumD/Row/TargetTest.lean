/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Row.Names
public import QED.FourLoop.LoopD.NumD.Target.Functions
public import QED.FourLoop.LoopB.TargetSum

/-!
# The target and its certificate

The certificate of the target uses the functions of the row that are single labels, and the further
functions. The labels of the function `lim`, a sum, are among the further functions.

* `tgt_test`: **its coefficients have the stored numbers as limits at `d = 4`**, and the function
  `lim` does not occur;
* `further_test`: at `d = 4` the coefficient of a further function is its coefficient in the sum
  `lim` times the stored number of `lim`. It vanishes if the label does not occur in the sum.
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Row

open QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.NumberB
open QED.FourLoop.Passage.Packed (scaleL)

noncomputable section

/-- **The stored row of the target** is the limit of its certificate at `d = 4`, except at the
function `lim`, which the certificate does not use. -/
theorem tgt_test : ∀ i : Fin NumD.N, Cert.entTest (Target.pieces.cert Target.S)
    (i.castAdd further.length) 0 0 0 (tgtDen i) [if i = lim then [] else tgtNum i] = true := by
  decide +kernel

/-- **The coefficients of the further functions** at `d = 4` are those of the sum `lim`, times the
stored number of `lim`. -/
theorem further_test : ∀ j : Fin further.length, Cert.entTest (Target.pieces.cert Target.S)
    (j.natAdd NumD.N) 0 0 0 (tgtDen lim) [scaleL (listCoef sumList j) (tgtNum lim)] = true := by
  decide +kernel

end

end QED.FourLoop.LoopD.NumD.Row

end
