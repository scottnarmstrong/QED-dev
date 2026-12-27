/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.OneTermWords
public import QED.FourLoop.SetOneD.Num.WordCheck012021
public import QED.FourLoop.SetOneD.Num.WordExist

/-!
# The word 012021 as a combination of values of labels

`W012021.wordTwo`: `s` times the integral of term 0 of the table of the word 012021, divided by the
factors `loopGamma`, is the explicit combination `W012021.wordData.comb`: the labels of the
function `H` of the word at the momentum `s`, and those of `H 0` and `H' 0` at rest.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W012021

/-- The labels of the word have values. The lines are those of the sector 41, and at rest those of
the sector 11 in another basis of the loop momenta. -/
theorem valued {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : wordData.Valued d s :=
  WordData.valued (j := 41) (k := 11) shapeOK restOK (by decide +kernel) (by decide +kernel)
    Rel.fams41 Rel.fams11 (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs

/-- **Term 0 of the word 012021 as a combination of values.** -/
theorem wordTwo : WordTwo 7 wordData.comb :=
  WordData.expands_of_eq shapeOK expOK atomsOK numEq restOK zeroEq slopeEq
    (fun d hd s hs => (termsIntegrable d hd s hs).1 7 0) fun _ hd _ hs => valued hd hs

end QED.FourLoop.QuenchedLoop.Num.W012021
end
