/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyMass
public import QED.FourLoop.SetOneD.CopyOne
public import QED.FourLoop.SetOneD.CopyTwo
public import QED.FourLoop.SetOneD.ElectronMassTables
import QED.FourLoop.SetOneD.CopyTwoBound

/-!
# The bounds at electron mass one

`remainders_of`: `Remainders` holds with the function `massRatio` of the ratio of the two photon
parameters, under statements on the tables. For the tables `oneTable` of the twelve words with one
photon and one mass insertion they are, in `remainders_ratio`:

* the finite conditions `Fan.SetsOK` for the tables `oneTable`, proved as `Electron.oneTable_sets`
  (ElectronMassSets.lean);
* `SubtractOne oneTable`: the subtraction terms of these tables are the singular part, proved as
  `Electron.subtractOne` (InnerOneSum.lean);
* `TableBound K`: the tables of the words with two photons have a majorant with the constant `K`;
* `InnerLink massRatio`: the subtraction terms of these tables are the singular parts.

`Electron.tableBound` (ElectronTableBound.lean) gives a constant `K` with `TableBound K`, and
`innerLink` (GroupTheoremFinal.lean) is `InnerLink massRatio`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Copies

/-- **The bounds at electron mass one**, with explicit integrable functions of the photon
parameters. -/
theorem remainders_of {T : List (Letter 1) → Data} {K : ℝ} (hT : OneTables T)
    (hK : TableBound K) (hi : InnerLink massRatio) :
    ∃ C : ℝ, 0 ≤ C ∧ Remainders massRatio (twoMajor K) fun a => C * logMajor (1 / 34) a := by
  obtain ⟨C, h0, h⟩ := restOne_rooted hT
  exact ⟨C, h0, two_bound hK hi, h, restShift_integrable,
    restShiftTwo_integrable, ratio_edge⟩

/-- **The bounds at electron mass one** with the tables `oneTable`. -/
theorem remainders_ratio {K : ℝ}
    (hs : ∀ l ∈ loopWords 1 1, ∃ R, Fan.SetsOK 6 1 6 1 34 (oneTable l) R)
    (hT : SubtractOne oneTable) (hK : TableBound K) (hi : InnerLink massRatio) :
    ∃ C : ℝ, 0 ≤ C ∧ Remainders massRatio (twoMajor K) fun a => C * logMajor (1 / 34) a :=
  remainders_of ⟨oneTable_two, hs, oneTable_link, hT⟩ hK hi

end QED.FourLoop.QuenchedLoop.Copies

end
