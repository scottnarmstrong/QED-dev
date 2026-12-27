/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordOneDataB
public import QED.FourLoop.SetOneD.Num.WordOneExist
public import QED.FourLoop.SetOneD.Num.WordFast
public import QED.FourLoop.SetOneD.Num.Table01013
public import QED.FourLoop.SetOneD.Num.Table01031
public import QED.FourLoop.SetOneD.Num.Table01301
public import QED.FourLoop.SetOneD.Num.Table03101

/-!
# Words with one photon: the checks of the data

The identities between polynomials that connect the data of the words 01013, 01031, 01301 and 03101
with term 0 of their tables, computed in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.OneWord

open Electron.InD

/-- The data of the word `01013` pass the checks against its table. -/
theorem fits01013 : Fits D01013.data data01013 := by
  have h : data01013.atomsOK D01013.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 2, by decide +kernel⟩

/-- The data of the word `01031` pass the checks against its table. -/
theorem fits01031 : Fits D01031.data data01031 := by
  have h : data01031.atomsOK D01031.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 2, by decide +kernel⟩

/-- The data of the word `01301` pass the checks against its table. -/
theorem fits01301 : Fits D01301.data data01301 := by
  have h : data01301.atomsOK D01301.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 2, by decide +kernel⟩

/-- The data of the word `03101` pass the checks against its table. -/
theorem fits03101 : Fits D03101.data data03101 := by
  have h : data03101.atomsOK D03101.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 2, by decide +kernel⟩

end QED.FourLoop.QuenchedLoop.Num.OneWord
end
