/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMassA
public import QED.ChainProof.SetELetterMassB
public import QED.ChainProof.SetELetterSoftA
public import QED.ChainProof.SetELetterSoftB

/-!
# The rows of the self-energy block

`relRows_closed`: the relations between the rows of `A` and `D` of f3b, f3g, f3h and f3j, from their
four parts.
-/

@[expose] public section

namespace QED.ChainProof.SetECrossMaj

/-- **The relations of the rows** hold for the values of the letters. -/
theorem relRows_closed : RelRows closedRows := closedRows_rel relMassA relMassB relSoftA relSoftB

end QED.ChainProof.SetECrossMaj
