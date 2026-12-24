/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3iT4
public import QED.ChainProof.SetELetF3iT5
public import QED.ChainProof.SetELetF3iT10
public import QED.ChainProof.SetELetF3iT11

/-!
# The letters `PA`, `PB`, `PAC`, `PBC` of `f3i`

All blocks of these letters are one-loop blocks. `PA` and `PB` have the same value `valPA`; `PAC` and
`PBC` have the value `0`.
-/

@[expose] public section

open QED.ThreeLoopE OneBlock

namespace QED.ChainProof.SetECrossMaj.F3i

/-- The value of `PA` and of `PB`. -/
noncomputable def valPA : List LVal :=
  [.three (fun d => -64 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh),
    .three (fun d => 1024 * (d - 3) * (d - 2) * (d - 1) ^ 2 / d ^ 2) (cx fmFix) (cx expSh)
      (cx expSh)]

/-- **The letters of f3i with one-loop blocks**: the terms `4`, `5`, `10`, `11` of the data. -/
theorem f3i_oneLetters :
    LetterEq (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data 4) valPA ∧
      LetterEq (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data 5) valPA ∧
      LetterEq (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data 10) [] ∧
      LetterEq (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data 11) [] :=
  ⟨letter_PA, letter_PB, letter_PAC, letter_PBC⟩

end QED.ChainProof.SetECrossMaj.F3i
