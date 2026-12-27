/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.OneTermWords
public import QED.FourLoop.SetOneD.Num.WordCheck010212
public import QED.FourLoop.SetOneD.Num.WordExist

/-!
# The word 010212 as a combination of values of labels

`W010212.wordTwo`: `s` times the integral of term 0 of the table of the word 010212, divided by the
factors `loopGamma`, is the explicit combination `W010212.wordData.comb`: the labels of the
function `H` of the word at the momentum `s`, and those of `H 0` and `H' 0` at rest.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.W010212

/-- The labels of the word have values. The lines are those of the sector 42, and at rest those of
the sector 27 in another basis of the loop momenta. -/
theorem valued {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : wordData.Valued d s :=
  WordData.valued (j := 42) (k := 27) shapeOK restOK (by decide +kernel) (by decide +kernel)
    Rel.fams42 Rel.fams27 (by decide +kernel) (by decide +kernel) (by decide +kernel) hd hs

/-- **Term 0 of the word 010212 as a combination of values.** -/
theorem wordTwo : WordTwo 4 wordData.comb :=
  WordData.expands_of_eq shapeOK expOK atomsOK numEq restOK zeroEq slopeEq
    (fun d hd s hs => (termsIntegrable d hd s hs).1 4 0) fun _ hd _ hs => valued hd hs

end QED.FourLoop.QuenchedLoop.Num.W010212
end
