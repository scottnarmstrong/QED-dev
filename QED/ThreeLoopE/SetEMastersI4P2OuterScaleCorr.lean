/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleValues

/-!
# Set (e), master I₄: quadratic correction moments in the scale kernel

The affine logarithms in the photon complement occur as a fixed
three-term linear combination. The definite correction moments
expand into sums with these three slopes.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

theorem i4_p2_outer_scale_corr_explicit (z p a : ℝ) :
    let w := i4ScaleWidth z p
    let C := 2 * log (z * (1 - z) / p) + 4
    let Y := i4ScaleLSlope z p
    i4P2ScaleCorrValue z p a =
      (Y.map fun q => q.1 * ((w * C - i4ScaleJ z p) * i4ScaleMixedValue a q.2 +
        2 * w * i4ScaleSqMixedValue a q.2 + w * i4ScaleSqAffineValue a p q.2 -
        2 * w * (Y.map fun r => r.1 * i4ScaleSqAffineValue a r.2 q.2).sum)).sum -
      w * i4ScaleAffineDilogValue z p a := by
  simp only [i4P2ScaleCorrValue, i4ScaleCorrForm, i4ScaleLForm, i4ScaleLSlope,
    i4ScaleLinProdValue, i4ScaleLogPairValue, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

theorem i4_p2_outer_scale_corr_zero_explicit (z p : ℝ) :
    let w := i4ScaleWidth z p
    let C := 2 * log (z * (1 - z) / p) + 4
    let Y := i4ScaleLSlope z p
    i4P2ScaleCorrZeroValue z p =
      (Y.map fun q => q.1 * ((w * C - i4ScaleJ z p) * i4ScaleLogPairZero .one q.2 +
        2 * w * i4ScaleLogPairZero .scale q.2 + w * i4ScaleLogPairZero (.affine p) q.2 -
        2 * w * (Y.map fun r => r.1 * i4ScaleLogPairZero (.affine r.2) q.2).sum)).sum -
      w * i4ScaleDilogPoleValue z p 0 := by
  simp only [i4P2ScaleCorrZeroValue, i4ScaleCorrForm, i4ScaleLSlope, i4ScaleLinProdZeroValue,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

end QED.ThreeLoopE

end
