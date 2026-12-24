/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetRelHard
public import QED.ChainProof.SetELetRowShOk
public import QED.ChainProof.SetELetterMassA
public import QED.ChainProof.SetELetterMassB
public import QED.ChainProof.SetELetterSoftA
public import QED.ChainProof.SetELetterSoftB

/-!
# The algebraic statement

`letterAlg`: `LetterAlg` for the proved values of all letters, without hypotheses. All nine
relations of `letterAlg_closed` are filled in. `letterAlg_of_three`, `letterAlg_of_mass` and
`letterAlg_of_massA` are the versions with three, two and one of them as hypotheses.
-/

public section

open QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

/-- **The algebraic statement**, conditional on three relations of the rows. -/
theorem letterAlg_of_three (mA : RelMassA) (mB : RelMassB) (sB : RelSoftB) :
    LetterAlg ctDens closedVals.W :=
  letterAlg_closed relSharpB relSharpG mA mB relSoftA sB relHardB relHardIA relHardIB

/-- **The algebraic statement**, conditional on the two mass relations. -/
theorem letterAlg_of_mass (mA : RelMassA) (mB : RelMassB) : LetterAlg ctDens closedVals.W :=
  letterAlg_of_three mA mB relSoftB

/-- **The algebraic statement**, conditional on the mass relation of the family `f2a`. -/
theorem letterAlg_of_massA (mA : RelMassA) : LetterAlg ctDens closedVals.W :=
  letterAlg_of_mass mA relMassB

/-- **The algebraic statement** for the proved values of all letters. -/
theorem letterAlg : LetterAlg ctDens closedVals.W := letterAlg_of_massA relMassA

end QED.ChainProof.SetECrossMaj
