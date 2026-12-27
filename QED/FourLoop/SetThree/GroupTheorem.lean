/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.GroupOpen
public import QED.FourLoop.SetThree.LevelLongRest

/-!
# Group III: the group theorem

Group III consists of the open-line vertex graphs with a second-order vacuum polarization on a
photon, and of the open-line graphs with a counterterm that subtracts a subgraph with such a photon.
`isOrderNinePartsLimit_III` puts the parts together: the vacuum polarization with its counterterms
is the renormalized photon (`Rows.markedVertex_eq_varied`); its metric part gives the graphs without
counterterm (`hasRestValue_bare`) and with counterterms (`counterFormula_of_levelTwo`); its
longitudinal part does not contribute to the form factor `F₂` (`longGamma`). The readings of the
longitudinal part of the level-`2` share are `longHalf`.

The coefficient `coefficientIII` is given as an explicit integral, which converges absolutely
(`integrableOn_coefficientIII`). No numerical value of it is proved here.
-/

@[expose] public section

namespace QED.FourLoop.SetThree

open QED.WickModel (Params)
open QED.OrderNine
open QED.ChainPilot.KS (Physical)

/-- **Group III.** The open-line vertex graphs with a second-order
vacuum polarization on a photon, with the counterterm graphs of the group at the shares of the
counterterms that belong to it, have the coefficient `coefficientIII` of `(α/π)⁴`. -/
theorem isOrderNinePartsLimit_III :
    IsOrderNinePartsLimit (fun a : GroupIIIPart => a.graphs) IsGroupIIIData coefficientIII :=
  isGroupIIICoefficient_of_longHalf fun _ _ h hd => longHalf h hd

/-- Group III has no other coefficient. -/
theorem coefficient_III_iff {A : ℝ} :
    IsOrderNinePartsLimit (fun a : GroupIIIPart => a.graphs) IsGroupIIIData A ↔
      A = coefficientIII :=
  have key := isGroupIIICoefficient_of_longHalf fun _ _ h hd => longHalf h hd
  ⟨fun h => h.unique key, fun h => h ▸ key⟩

end QED.FourLoop.SetThree

end
