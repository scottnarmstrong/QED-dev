/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordNum001212
public import QED.FourLoop.SetOneD.Num.WordSlope001212

/-!
# The word 001212: the checks of its data

The identities between polynomials that connect the data `W001212.wordData` with term 0 of the
table `W001212.data`, computed in the kernel. The two long ones are put together from their parts.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W001212

open Electron

theorem shapeOK : wordData.shapeOK = true := by decide +kernel

theorem expOK : wordData.expOK W001212.data = true := by decide +kernel

theorem atomsOK : wordData.atomsOK W001212.data = true := by decide +kernel

theorem restOK : wordData.restOK = true := by decide +kernel

theorem zeroOK : wordData.zeroOK = true := WordData.zeroOK_of_fast (by decide +kernel)

theorem numOK : wordData.numOK W001212.data = true :=
  WordData.numOK_of_parts atomsOK <| WordData.numFrom_part num0 <| WordData.numFrom_part num1 <|
  WordData.numFrom_part num2 <| WordData.numFrom_part num3 <| WordData.numFrom_last num4

theorem slopeOK : wordData.slopeOK = true :=
  WordData.slopeOK_of_parts <| WordData.slopeFrom_part slope0 <| WordData.slopeFrom_part slope1 <|
  WordData.slopeFrom_last slope2

end QED.FourLoop.QuenchedLoop.Num.W001212
end
