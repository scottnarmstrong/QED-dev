/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSym
public import Mathlib.Analysis.Complex.Basic

/-!
# The dotted `I7` relation in the `f3c` family

The reduction is written with polynomial coefficients in the Laurent variable
`ε`, with dimension `4 - 2 * ε`.
-/

@[expose] public section

namespace QED.ThreeLoopE

open QED.Algebra.IBPCert SetECert

/-- The dotted label of the `I7` relation in `f3c` (`D` squared as in `setEI7F`). -/
def f3cDotI7 : List ℤ := [1, 1, 1, 0, 2, 0, 1, 1, 0]

/-- **The `I7` relation in Kira's normalization**. -/
def F3cRelI7At (I : (Fin f3c.nProp → ℤ) → ℂ → ℂ) (ε : ℂ) : Prop :=
  ((3 * ε - 1) * (4 * ε - 1)^2 * (1536 * ε - 768)) * I (toVec f3c.nProp f3cDotI7) (4 - 2 * ε) =
      -(768 * (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1)) * I (toVec f3c.nProp f3cLRI7) (4 - 2 * ε)
      + (-256 * (2 * ε - 1)^4 * (4 * ε - 1)) * I (toVec f3c.nProp f3cLRI10) (4 - 2 * ε)
      - ((2 * ε - 1)^2 * (3 * ε - 2) * (4 * ε - 1) * (128 * ε - 128)) *
        I (toVec f3c.nProp f3cLRI16) (4 - 2 * ε)
      - ((32 - 32 * ε) * (2 * ε - 1) * (3 * ε - 2) * (56 * ε^2 - 39 * ε + 7)) *
        I (toVec f3c.nProp f3cLRI14) (4 - 2 * ε)
      - ((3 * ε - 2) * (3 * ε - 1) * (4 * ε - 3) * (4 * ε - 1) * (48 * ε - 24)) *
        I (toVec f3c.nProp f3cLRI12) (4 - 2 * ε)
      + (336 * (ε - 1)^3 * (3 * ε - 1) * (4 * ε - 1)) * I (toVec f3c.nProp f3cLRI18) (4 - 2 * ε)

end QED.ThreeLoopE
