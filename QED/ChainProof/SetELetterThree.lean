/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetRelHard
public import QED.ChainProof.SetELetRowShOk
public import QED.ChainProof.SetELetterSoftA

/-!
# The algebraic statement from three relations

`letterAlg_of_three`: `LetterAlg` for the proved values of all letters. Six of the nine hypotheses
of `letterAlg_closed` are proved: `RelSharpB`, `RelSharpG`, `RelSoftA`, `RelHardB`, `RelHardIA`,
`RelHardIB`. The hypotheses `RelMassA`, `RelMassB`, `RelSoftB` are not proved here.
-/

public section

open QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- **The algebraic statement**, conditional on three relations of the rows. -/
theorem letterAlg_of_three (mA : RelMassA) (mB : RelMassB) (sB : RelSoftB) :
    LetterAlg ctDens closedVals.W :=
  letterAlg_closed relSharpB relSharpG mA mB relSoftA sB relHardB relHardIA relHardIB

end QED.ChainProof.SetECrossMaj
