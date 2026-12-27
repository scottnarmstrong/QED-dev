/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData001221
public import QED.FourLoop.SetOneD.Num.WordFast

/-!
# The word 001221: the checks of its data

The identities between polynomials that connect the data `W001221.wordData` with term 0 of the
table `W001221.data`, computed in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W001221

open Electron

theorem shapeOK : wordData.shapeOK = true := by decide +kernel

theorem expOK : wordData.expOK W001221.data = true := by decide +kernel

theorem atomsOK : wordData.atomsOK W001221.data = true := by decide +kernel

theorem restOK : wordData.restOK = true := by decide +kernel

theorem zeroOK : wordData.zeroOK = true := WordData.zeroOK_of_fast (by decide +kernel)

theorem numOK : wordData.numOK W001221.data = true :=
  WordData.numOK_of_fast atomsOK (by decide +kernel)

theorem slopeOK : wordData.slopeOK = true := WordData.slopeOK_of_fast (by decide +kernel)

end QED.FourLoop.QuenchedLoop.Num.W001221
end
