-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.VPChain.A1SixSetB
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Provider.ThreeLoop.A1SixSetSumEqA1SixLR

@[expose] public section

namespace QED.ThreeLoop

/-- (CST) **The five set constants add up to the Laporta–Remiddi value** (decisions D-49.3,
D-54.2): `A₁⁽⁶⁾(a) + A₁⁽⁶⁾(b) + A₁⁽⁶⁾(c) + A₁⁽⁶⁾(d) + A₁⁽⁶⁾(e) = A₁⁽⁶⁾`, with the constants (A₂),
(C₅), (Sc₄), (Sd₂), (Se₃) and (R₁) (Laporta–Remiddi 1996, eq. (5), source `laporta-remiddi-1996`).
An identity of closed forms, coefficient by coefficient in `1, π², π⁴, π² ln 2, π² ln² 2, ln⁴ 2,
a₄, ζ(3), π² ζ(3), ζ(5)`; expected by unfolding and `ring`. No pinned source prints (Se₃): this
identity is what ties it to the pinned closed forms, as `(R₁) - (A₂) - (C₅) - (Sc₄) - (Sd₂)`. -/
theorem a1SixSet_sum_eq_a1SixLR :
    a1SixSetA + VPChain.a1SixSetB + a1SixSetC + a1SixSetD + a1SixSetE = a1SixLR :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.a1SixSet_sum_eq_a1SixLR
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
