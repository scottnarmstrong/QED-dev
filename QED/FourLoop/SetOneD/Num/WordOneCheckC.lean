/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordOneDataC
public import QED.FourLoop.SetOneD.Num.WordOneExist
public import QED.FourLoop.SetOneD.Num.WordFast
public import QED.FourLoop.SetOneD.Num.Table01103
public import QED.FourLoop.SetOneD.Num.Table01130
public import QED.FourLoop.SetOneD.Num.Table01310
public import QED.FourLoop.SetOneD.Num.Table03110

/-!
# Words with one photon: the checks of the data

The identities between polynomials that connect the data of the words 01103, 01130, 01310 and 03110
with term 0 of their tables, computed in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.OneWord

open Electron.InD

/-- The data of the word `01103` pass the checks against its table. -/
theorem fits01103 : Fits D01103.data data01103 := by
  have h : data01103.atomsOK D01103.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 3, by decide +kernel⟩

/-- The data of the word `01130` pass the checks against its table. -/
theorem fits01130 : Fits D01130.data data01130 := by
  have h : data01130.atomsOK D01130.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 3, by decide +kernel⟩

/-- The data of the word `01310` pass the checks against its table. -/
theorem fits01310 : Fits D01310.data data01310 := by
  have h : data01310.atomsOK D01310.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 3, by decide +kernel⟩

/-- The data of the word `03110` pass the checks against its table. -/
theorem fits03110 : Fits D03110.data data03110 := by
  have h : data03110.atomsOK D03110.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 3, by decide +kernel⟩

end QED.FourLoop.QuenchedLoop.Num.OneWord
end
