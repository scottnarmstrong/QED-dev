/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityDataA
public import QED.ThreeLoopE.SetEMastersI4P2RayDensityDataB
public import QED.ThreeLoopE.SetEMastersI4P2RayDensityDataC
public import QED.ThreeLoopE.SetEMastersI4P2RayDensityDataD

/-!
# Set (e), master I₄: the closed scale integral as literal word data

On each of the four outer sectors the closed scale integral of the
quadratic coefficient is a finite sum of rational prefactors, ray words
at `x = z / (1 - z)` and reciprocal words of the sector.
-/

@[expose] public section

open Set

namespace QED.ThreeLoopE

/-- The literal word density of an outer sector. -/
def i4P2DensityWords : I4ReciprocalSector → I4P2Density
  | .zeroProd => i4P2DensityZeroProd
  | .prodLeft => i4P2DensityProdLeft
  | .leftRight => i4P2DensityLeftRight
  | .rightOne => i4P2DensityRightOne

theorem i4_p2_density_words_eq (j : I4ReciprocalSector) :
    I4P2Density.compute j = i4P2DensityWords j := by
  cases j
  · exact i4_p2_density_zero_prod
  · exact i4_p2_density_prod_left
  · exact i4_p2_density_left_right
  · exact i4_p2_density_right_one

/-- The closed scale integral equals the literal word density on every outer sector. -/
theorem i4_p2_scale_closed_eq_words (j : I4ReciprocalSector) {z p : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (hp : p ∈ Ioo (j.start.value z) (j.finish.value z)) :
    i4P2ScaleClosed z p = I4P2Density.value j z p (i4P2DensityWords j) := by
  rw [← i4_p2_density_words_eq, I4P2Density.value_compute hz hp]

end QED.ThreeLoopE

end
