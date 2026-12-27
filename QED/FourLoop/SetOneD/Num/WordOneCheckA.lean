/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordOneDataA
public import QED.FourLoop.SetOneD.Num.WordOneExist
public import QED.FourLoop.SetOneD.Num.WordFast
public import QED.FourLoop.SetOneD.Num.Table00113
public import QED.FourLoop.SetOneD.Num.Table00131
public import QED.FourLoop.SetOneD.Num.Table00311
public import QED.FourLoop.SetOneD.Num.Table03011

/-!
# Words with one photon: the checks of the data

The identities between polynomials that connect the data of the words 00113, 00131, 00311 and 03011
with term 0 of their tables, computed in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.OneWord

open Electron.InD

/-- The data of the word `00113` pass the checks against its table. -/
theorem fits00113 : Fits D00113.data data00113 := by
  have h : data00113.atomsOK D00113.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 1, by decide +kernel⟩

/-- The data of the word `00131` pass the checks against its table. -/
theorem fits00131 : Fits D00131.data data00131 := by
  have h : data00131.atomsOK D00131.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 1, by decide +kernel⟩

/-- The data of the word `00311` pass the checks against its table. -/
theorem fits00311 : Fits D00311.data data00311 := by
  have h : data00311.atomsOK D00311.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 1, by decide +kernel⟩

/-- The data of the word `03011` pass the checks against its table. -/
theorem fits03011 : Fits D03011.data data03011 := by
  have h : data03011.atomsOK D03011.data = true := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    WordData.numOK_of_fast h (by decide +kernel), by decide +kernel,
    WordData.zeroOK_of_fast (by decide +kernel),
    WordData.slopeOK_of_fast (by decide +kernel), 1, by decide +kernel⟩

end QED.FourLoop.QuenchedLoop.Num.OneWord
end
