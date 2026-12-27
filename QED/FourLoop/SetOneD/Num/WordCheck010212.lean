/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData010212
public import QED.FourLoop.SetOneD.Num.WordPackSound
public import QED.FourLoop.SetOneD.Num.WordRestFast

/-!
# The word 010212: checks

The identities between polynomials that connect the data `W010212.wordData` with term 0 of the
table `W010212.data` and with the values at rest, proved in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W010212

open Electron

theorem shapeOK : wordData.shapeOK = true := by decide +kernel

theorem expOK : wordData.expOK W010212.data = true := by decide +kernel

theorem atomsOK : wordData.AtomsOK W010212.data := ⟨by decide +kernel, by decide +kernel⟩

theorem restOK : wordData.restOK = true :=
  WordData.restOK_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem sizeOK : wordData.sizeOK W010212.data = true := by decide +kernel

theorem numEq : wordData.NumEq W010212.data := WordData.numEq shapeOK sizeOK (by decide +kernel)

theorem zeroEq : wordData.ZeroEq :=
  WordData.zeroEq (G := rows₀) shapeOK restOK sizeOK rfl (by decide +kernel) (by decide +kernel)

theorem slopeEq : wordData.SlopeEq :=
  WordData.slopeEq (G := rows₁) shapeOK restOK sizeOK rfl (by decide +kernel) (by decide +kernel)

end QED.FourLoop.QuenchedLoop.Num.W010212
end
