/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayPrimitiveSector
public import QED.ThreeLoopE.SetEMastersI4P2RayPrimitiveTarget

/-!
# Set (e), master I₄: the sum of the sector integrals, by computation

The word densities of the four sectors have integral coefficients. Their
sector integrals, collected by weight and power of `z`, add up to the
harmonic density of the final coordinate.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Sixteen times the integral of the density over a sector, times the common denominator. -/
def i4P2SectorTotal (j : I4ReciprocalSector) : I4P2RayGraded :=
  I4P2RayGroup.total j (i4P2DensityWords j).groups

theorem i4_p2_density_integral (j : I4ReciprocalSector) :
    (i4P2DensityWords j).integral = true := by
  cases j <;> decide +kernel

theorem i4_p2_density_valid (j : I4ReciprocalSector) :
    (i4P2DensityWords j).groups.all I4P2RayGroup.valid = true := by
  cases j <;> decide +kernel

/-- The four sector integrals add up to the harmonic density. -/
theorem i4_p2_sector_sum :
    (((i4P2SectorTotal .zeroProd).add ((i4P2SectorTotal .prodLeft).add
      ((i4P2SectorTotal .leftRight).add (i4P2SectorTotal .rightOne)))).add
        ((i4P2RayTarget i4P2RayTargetTerms).imul [-16])).isZero = true := by
  decide +kernel

end QED.ThreeLoopE

end
