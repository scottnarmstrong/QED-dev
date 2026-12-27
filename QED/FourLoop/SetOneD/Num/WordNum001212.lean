/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordData001212
public import QED.FourLoop.SetOneD.Num.WordTree001212A
public import QED.FourLoop.SetOneD.Num.WordTree001212B

/-!
# The word `001212`: the numerator

The parts of the check `numOK` of the data `W001212.wordData`, computed in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W001212

open Electron

theorem num0 : wordData.numPart W001212.data 0 [21, 14, 23, 12, 10, 4, 7, 14, 21, 11, 15, 5, 6,
    3] .leaf numTree1 = true := by decide +kernel

theorem num1 : wordData.numPart W001212.data 166 [12, 8, 6, 13, 5, 10, 9, 5, 14, 11, 7, 9, 5]
    numTree1 numTree2 = true := by decide +kernel

theorem num2 : wordData.numPart W001212.data 280 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] numTree2
    numTree3 = true := by decide +kernel

theorem num3 : wordData.numPart W001212.data 291 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] numTree3
    numTree4 = true := by decide +kernel

theorem num4 : wordData.numLast W001212.data 303 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
    numTree4 = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.W001212
end
