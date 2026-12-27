/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.AssemblyCounter
public import QED.FourLoop.SetThree.AssemblyGroup
public import QED.FourLoop.SetThree.LongRows
public import QED.FourLoop.SetThree.MetricShare
public import QED.FourLoop.SetThree.WardGamma

/-!
# The coefficient of group III from the statement `LongHalf`

`isGroupIIICoefficient_of_longHalf` derives the coefficient of group III from the statement
`LongHalf X D`, for all physical regulators `X` and all counterterms `D` renormalized on shell: the
readings of the longitudinal part of the level-`2` share. This statement is proved as `longHalf` in
LevelLongRest.lean, and `isOrderNinePartsLimit_III` in GroupTheorem.lean is the theorem without
hypotheses.

The other parts are theorems: the metric half of the level-`2` share (`metricHalf`), the identity
for one longitudinal photon in the 121 graphs of order `e⁷` (`longRows_two`), and with it the
statement about the longitudinal rows (`longGamma`).

`isGroupIIICoefficient_of_longGamma` is an intermediate step with `LongGamma` as a second
hypothesis.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.SetThree

/-- **The longitudinal rows contribute near rest to the form factor `F₁` only.** -/
theorem longGamma {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) : LongGamma X D :=
  Ward.longGamma_of_rows h hd Ward.longRows_two

/-- The coefficient of group III from `LongHalf` and `LongGamma`. Both are proved: `longHalf` in
LevelLongRest.lean and `longGamma` above. -/
theorem isGroupIIICoefficient_of_longGamma
    (hH : ∀ X D, Physical X → lower X D → LongHalf X D)
    (hL : ∀ X D, Physical X → lower X D → LongGamma X D) :
    IsGroupIIICoefficient coefficientIII :=
  isGroupIIICoefficient_of_rows (fun X D h hd =>
    counterFormula_of_levelTwo h hd (levelTwo_of_long h hd (hH X D h hd))) hL

/-- **The coefficient of group III from `LongHalf`** alone. `LongHalf` is proved as `longHalf` in
LevelLongRest.lean. -/
theorem isGroupIIICoefficient_of_longHalf
    (hH : ∀ X D, Physical X → lower X D → LongHalf X D) :
    IsGroupIIICoefficient coefficientIII :=
  isGroupIIICoefficient_of_longGamma hH fun _ _ h hd => longGamma h hd

end QED.FourLoop.SetThree

end
