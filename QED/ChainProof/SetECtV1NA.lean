/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtMass
public import QED.ChainProof.SetECtV1NumA

/-!
# The numerator of the f2a part of `V₁` on the massive block

`v1aN` is the numerator `v1aT` with the electron powers `(2, 2, 2)`, in the atoms of the table of
the lines `(1, 0)`, `(1, 1)`, `(0, 1)`. It belongs to `4 V₁` (`ctTwoA_V1` in `SetECtV1A`).
-/

@[expose] public section

open QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-- The numerator of `4 V₁`, f2a, with the electron powers. -/
def v1aN : CPoly := gPoly [2, 2, 2] v1aT

end QED.ChainProof.SetECrossMaj
