/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSym
public import Mathlib.Analysis.Complex.Basic

/-!
# The dotted `I6` relation in the `f3c` family

The reduction is written with polynomial coefficients in the Laurent variable
`ε`, with dimension `4 - 2 * ε`.
-/

@[expose] public section

namespace QED.ThreeLoopE

open QED.Algebra.IBPCert SetECert

/-- The dotted label of the `I6` relation in `f3c` (`D` squared as in `setEI6F`). -/
def f3cDotI6 : List ℤ := [1, 1, 1, 1, 0, 2, 0, 1, 0]

/-- **The `I6` relation in Kira's normalization**. -/
def F3cRelI6At (I : (Fin f3c.nProp → ℤ) → ℂ → ℂ) (ε : ℂ) : Prop :=
  ((384 - 768 * ε) * (4 * ε - 1)^2) * I (toVec f3c.nProp f3cDotI6) (4 - 2 * ε) =
      -(-384 * (2 * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1)) * I (toVec f3c.nProp f3cLRI6) (4 - 2 * ε)
      - ((64 - 128 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) *
        I (toVec f3c.nProp f3cLRI17) (4 - 2 * ε)
      - ((2 * ε - 1) * (3 * ε - 2) * (8 * ε - 1) * (48 * ε - 48)) *
        I (toVec f3c.nProp f3cLRI14) (4 - 2 * ε)
      - ((12 - 24 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) *
        I (toVec f3c.nProp f3cLRI12) (4 - 2 * ε)
      + (-168 * (ε - 1)^3 * (4 * ε - 1)) * I (toVec f3c.nProp f3cLRI18) (4 - 2 * ε)

end QED.ThreeLoopE
