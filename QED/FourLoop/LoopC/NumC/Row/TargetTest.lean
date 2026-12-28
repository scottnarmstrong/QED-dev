/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Row.Names
public import QED.FourLoop.LoopC.NumC.Target.Functions

/-!
# The target and its certificate

The certificate of the target uses the functions of the row and the further functions.

* `tgt_test`: **its coefficients have the stored numbers as limits at `d = 4`**;
* `further_test`: the coefficients of the further functions vanish at `d = 4`.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Row

open QED.FourLoop.LoopB.Passage

noncomputable section

/-- **The stored row of the target** is the limit of its certificate at `d = 4`. -/
theorem tgt_test : ∀ i : Fin NumC.N,
    Cert.entTest (NumC.Target.pieces.cert NumC.Target.S) (i.castAdd NumC.further.length) 0 0 0
      (tgtDen i) [tgtNum i] = true := by
  decide +kernel

/-- **The coefficients of the further functions** vanish at `d = 4`. -/
theorem further_test : ∀ j : Fin NumC.further.length,
    Cert.entTest (NumC.Target.pieces.cert NumC.Target.S) (j.natAdd NumC.N) 0 0 0 [1] [[]] =
      true := by
  decide +kernel

end

end QED.FourLoop.LoopC.NumC.Row

end
