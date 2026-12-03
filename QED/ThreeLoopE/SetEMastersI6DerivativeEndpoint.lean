/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
public import QED.Polylog.Basic
public import QED.Polylog.Zeta5
import QED.Polylog.HPLAlt4Rel
import QED.Polylog.HPLAlt5Rel
import QED.Polylog.HPLValues
import QED.Polylog.HPLValues3
import QED.Polylog.HPLValues4
import QED.Polylog.HPLValues5
import QED.Polylog.HPLValuesAlt4
import QED.Polylog.HPLValuesAlt5A
import QED.Polylog.HPLValuesAlt5B
import QED.Polylog.HPLValuesAlt5C
import QED.Polylog.LiHalf

/-!
# Endpoint periods for the dotted set (e) master

The affine chart reduces the derivative to endpoint harmonic polylogarithms
of weights four and five. The established endpoint identities evaluate the
resulting rational linear combination.
-/

public section

open Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open HPL.Letter

/-- The harmonic polylogarithm combination for the first derivative. -/
@[expose] noncomputable def i6DerivativeEndpoint : ℝ :=
  32 * hpl [negOne] 1 * hpl [negOne] 1 * hpl [negOne] 1 * hpl [zero, negOne] 1
    - 32 * hpl [negOne] 1 * hpl [negOne] 1 * hpl [negOne, zero, negOne] 1
    - 64 * hpl [negOne] 1 * hpl [negOne] 1 * hpl [zero, negOne, negOne] 1
    - 80 * hpl [negOne] 1 * hpl [negOne, negOne] 1 * hpl [zero, negOne] 1
    + 8 * hpl [negOne] 1 * hpl [negOne, negOne] 1 * hpl [zero, one] 1
    + 32 * hpl [negOne] 1 * hpl [negOne, negOne, zero, negOne] 1
    + 64 * hpl [negOne] 1 * hpl [negOne, zero, negOne, negOne] 1
    - 32 * hpl [negOne] 1 * hpl [negOne, one] 1 * hpl [zero, negOne] 1
    + 8 * hpl [negOne] 1 * hpl [negOne, one] 1 * hpl [zero, one] 1
    + 40 * hpl [negOne] 1 * hpl [zero, negOne] 1 * hpl [zero, negOne] 1
    + 36 * hpl [negOne] 1 * hpl [zero, negOne] 1 * hpl [zero, one] 1
    + 96 * hpl [negOne] 1 * hpl [zero, negOne, negOne, negOne] 1
    + 60 * hpl [negOne] 1 * hpl [zero, zero, zero, negOne] 1
    - 48 * hpl [negOne] 1 * hpl [zero, zero, zero, one] 1
    - 4 * hpl [negOne] 1 * hpl [zero, one] 1 * hpl [zero, one] 1
    + 48 * hpl [negOne, negOne] 1 * hpl [negOne, zero, negOne] 1
    - 16 * hpl [negOne, negOne] 1 * hpl [negOne, zero, one] 1
    + 16 * hpl [negOne, negOne] 1 * hpl [zero, negOne] 1
    + 16 * hpl [negOne, negOne] 1 * hpl [zero, negOne, negOne] 1
    - 48 * hpl [negOne, negOne] 1 * hpl [zero, zero, negOne] 1
    + 8 * hpl [negOne, negOne] 1 * hpl [zero, zero, one] 1
    + 32 * hpl [negOne, negOne, negOne] 1 * hpl [zero, negOne] 1
    + 16 * hpl [negOne, negOne, one] 1 * hpl [zero, negOne] 1
    + 32 * hpl [negOne, zero, negOne] 1 * hpl [negOne, one] 1
    - 8 * hpl [negOne, zero, negOne] 1 * hpl [zero, negOne] 1
    - 16 * hpl [negOne, zero, negOne] 1 * hpl [zero, one] 1
    - 60 * hpl [negOne, zero, zero, zero, negOne] 1
    + 48 * hpl [negOne, zero, zero, zero, one] 1
    - 16 * hpl [negOne, zero, one] 1 * hpl [negOne, one] 1
    + 16 * hpl [negOne, zero, one] 1 * hpl [zero, negOne] 1
    + 8 * hpl [negOne, zero, one] 1 * hpl [zero, one] 1
    + 16 * hpl [negOne, one] 1 * hpl [zero, negOne] 1
    - 16 * hpl [negOne, one] 1 * hpl [zero, negOne, negOne] 1
    - 48 * hpl [negOne, one] 1 * hpl [zero, zero, negOne] 1
    + 8 * hpl [negOne, one] 1 * hpl [zero, zero, one] 1
    + 32 * hpl [negOne, one, negOne] 1 * hpl [zero, negOne] 1
    + 16 * hpl [negOne, one, one] 1 * hpl [zero, negOne] 1
    - 8 * hpl [zero, negOne] 1 * hpl [zero, negOne] 1
    - 24 * hpl [zero, negOne] 1 * hpl [zero, negOne, negOne] 1
    - 56 * hpl [zero, negOne] 1 * hpl [zero, zero, negOne] 1
    + 44 * hpl [zero, negOne] 1 * hpl [zero, zero, one] 1
    - 8 * hpl [zero, negOne] 1 * hpl [zero, one] 1
    - 40 * hpl [zero, negOne] 1 * hpl [zero, one, negOne] 1
    - 8 * hpl [zero, negOne] 1 * hpl [zero, one, one] 1
    + 4 * hpl [zero, negOne, negOne] 1 * hpl [zero, one] 1
    - 24 * hpl [zero, negOne, zero, zero, negOne] 1
    - 8 * hpl [zero, negOne, zero, zero, one] 1
    + 8 * hpl [zero, zero, negOne] 1 * hpl [zero, one] 1
    + 36 * hpl [zero, zero, negOne, zero, negOne] 1
    - 56 * hpl [zero, zero, negOne, zero, one] 1
    + 24 * hpl [zero, zero, zero, negOne] 1
    + 112 * hpl [zero, zero, zero, negOne, negOne] 1
    - 72 * hpl [zero, zero, zero, negOne, one] 1
    + 34 * hpl [zero, zero, zero, zero, negOne] 1
    - 28 * hpl [zero, zero, zero, zero, one] 1
    - 72 * hpl [zero, zero, zero, one, negOne] 1
    - 4 * hpl [zero, zero, one] 1 * hpl [zero, one] 1
    - 24 * hpl [zero, zero, one, zero, negOne] 1

/-- The endpoint sum contains only the ordinary zeta constants. -/
theorem i6_derivative_endpoint_value :
    i6DerivativeEndpoint = 8 / 45 * π ^ 4 - 2 / 3 * π ^ 2 * zeta3 + 2 * zeta5 := by
  unfold i6DerivativeEndpoint
  rw [hpl_negOne_at_one,
    hpl_negOne_negOne_at_one,
    hpl_negOne_negOne_negOne_at_one,
    hpl_negOne_negOne_one_at_one,
    hpl_negOne_negOne_zero_negOne_at_one,
    hpl_negOne_one_at_one,
    hpl_negOne_one_negOne_at_one,
    hpl_negOne_one_one_at_one,
    hpl_negOne_zero_negOne_at_one,
    hpl_negOne_zero_negOne_negOne_at_one,
    hpl_negOne_zero_one_at_one,
    hpl_negOne_zero_zero_zero_negOne_at_one,
    hpl_negOne_zero_zero_zero_one_at_one,
    hpl_zero_negOne_at_one,
    hpl_zero_negOne_negOne_at_one,
    hpl_zero_negOne_negOne_negOne_at_one,
    hpl_zero_negOne_zero_zero_negOne_at_one,
    hpl_zero_negOne_zero_zero_one_at_one,
    hpl_zero_one_at_one,
    hpl_zero_one_negOne_at_one,
    hpl_zero_one_one_at_one,
    hpl_zero_zero_negOne_at_one,
    hpl_zero_zero_negOne_zero_negOne_at_one,
    hpl_zero_zero_negOne_zero_one_at_one,
    hpl_zero_zero_one_at_one,
    hpl_zero_zero_one_zero_negOne_at_one,
    hpl_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_negOne_negOne_at_one,
    hpl_zero_zero_zero_negOne_one_at_one,
    hpl_zero_zero_zero_one_at_one,
    hpl_zero_zero_zero_one_negOne_at_one,
    hpl_zero_zero_zero_zero_negOne_at_one,
    hpl_zero_zero_zero_zero_one_at_one, Li_three_one_half]
  ring

end QED.ThreeLoopE
