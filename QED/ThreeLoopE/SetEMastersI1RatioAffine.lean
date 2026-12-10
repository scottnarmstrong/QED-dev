/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourScaleResidues
public import QED.ThreeLoopE.SetEMastersI1ScaleCore

/-!
# Affine scale factors for the four-term photon decomposition

The intercepts, slopes and cross products used by the four moment
groups factor into this small table of affine polynomials. Intercept
six is a quadratic times a scale monomial and is handled separately.
-/

public section

namespace QED.ThreeLoopE

/-- Affine scale factors specified by their intercept and slope. -/
@[expose] def i1RatioScaleFactor (a b c d : ℝ) : Fin 19 → ℝ × ℝ :=
  ![
    (0, 1),
    (1, b),
    (1, c),
    (1, a + b),
    (1, b + c),
    (1, c + d),
    (a, c*(a + b)),
    (d, b*(c + d)),
    (a + c, c*(a + b)),
    (a - d, a*c - b*d),
    (b + d, b*(c + d)),
    (a + c, a*b + a*c + b*c),
    (b + d, b*c + b*d + c*d),
    (a + c, c*(a + b + c + d)),
    (b + d, b*(a + b + c + d)),
    (a + b + c + d, (a + b)*(c + d)),
    (a*(b + d), a*b*c + a*b*d + a*c*d + b*c*d),
    (d*(a + c), a*b*c + a*b*d + a*c*d + b*c*d),
    ((a + c)*(b + d), a*b*c + a*b*d + a*c*d + b*c*d)]

/-- Evaluate one factored polynomial in the remaining scale. -/
@[expose] def i1RatioScaleRowValue (s a b c d : ℝ) (row : ℝ × List (Fin 19)) : ℝ :=
  i1ScaleAffineProduct (row.1, row.2.map (i1RatioScaleFactor a b c d)) s

/-- The factor list for each intercept in the ratio period. -/
@[expose] def i1RatioScaleInterceptRow (a b c d : ℝ) : Fin 14 → ℝ × List (Fin 19) :=
  ![
    (1, [0, 15]),
    (1, [5]),
    (1, [18, 0, 0]),
    (1, [0, 12]),
    (a + b + c + d, [0, 5, 3]),
    (1, [5, 5]),
    (0, []),
    (b + d, [0, 5, 4]),
    (-a*d + b*c, [0, 0]),
    (b, [0, 5]),
    (1, [0, 10]),
    (a + b, [0, 5]),
    (1, [16, 0, 0]),
    (1, [0, 5, 14])]

/-- All intercepts other than six are products of affine scale factors. -/
theorem i1RatioScaleIntercept_eq (s a b c d : ℝ) {i : Fin 14} (hi : i ≠ 6) :
    (i1LastAffine (i1ScaleAmplitudePoint s a b c d) i).1 =
      i1RatioScaleRowValue s a b c d (i1RatioScaleInterceptRow a b c d i) := by
  fin_cases i
  all_goals first
    | exact (hi rfl).elim
    | norm_num [i1LastAffine, i1ScaleAmplitudePoint, i1RatioScaleRowValue,
        i1ScaleAffineProduct, i1RatioScaleInterceptRow, i1RatioScaleFactor]
      ring

/-- The factor list for each slope in the ratio period. -/
@[expose] def i1RatioScaleSlopeRow (a _b c _d : ℝ) : Fin 14 → ℝ × List (Fin 19) :=
  ![
    (1, [3]),
    (1, []),
    (1, [0, 11]),
    (1, [4]),
    (1, [3, 3]),
    (0, []),
    (a + c, [0, 4, 3]),
    (1, [4, 4]),
    (c, [0, 3]),
    (1, [4]),
    (1, [1]),
    (1, [3]),
    (a, [0, 4]),
    (1, [4, 3])]

/-- All slopes are products of affine scale factors, including the zero slope. -/
theorem i1RatioScaleSlope_eq (s a b c d : ℝ) (i : Fin 14) :
    (i1LastAffine (i1ScaleAmplitudePoint s a b c d) i).2 =
      i1RatioScaleRowValue s a b c d (i1RatioScaleSlopeRow a b c d i) := by
  fin_cases i <;>
    norm_num [i1LastAffine, i1ScaleAmplitudePoint, i1RatioScaleRowValue,
      i1ScaleAffineProduct, i1RatioScaleSlopeRow, i1RatioScaleFactor] <;> ring

/-- Ordered pairs needed for the logarithmic derivatives and double-pole weights. -/
@[expose] def i1RatioScaleCrossIndex : Fin 32 → Fin 14 × Fin 14 :=
  ![(8,0), (8,2), (8,4), (8,6), (8,10), (8,11), (9,1), (9,3), (9,5),
    (9,7), (9,10), (9,11), (10,0), (10,1), (10,2), (10,3), (11,0), (11,1),
    (11,4), (11,5), (12,2), (12,3), (12,6), (12,7), (12,10), (12,11), (13,4),
    (13,5), (13,6), (13,7), (13,10), (13,11)]

/-- The factor list for each cross in the ratio period. -/
@[expose] def i1RatioScaleCrossRow (a b c d : ℝ) : Fin 32 → ℝ × List (Fin 19) :=
  ![
    (c + d, [3, 8, 0, 0]),
    (1, [8, 17, 0, 0, 0]),
    (c + d, [13, 0, 0, 3, 3]),
    (1, [3, 13, 17, 0, 0, 0]),
    (1, [7, 8, 0, 0]),
    (c + d, [3, 6, 0, 0]),
    (1, [2, 5]),
    (d, [0, 2, 4]),
    (1, [4, 5, 5]),
    (d, [0, 5, 4, 4]),
    (1, [0, 2, 7]),
    (1, [0, 5, 6]),
    (1, [0, 8]),
    (1, [2]),
    (-b*c, [8, 0, 0, 0]),
    (-b*c, [2, 0, 0]),
    (c + d, [0, 3]),
    (1, [5]),
    (c + d, [0, 5, 3, 3]),
    (1, [3, 5, 5]),
    (-b*c, [17, 0, 0, 0, 0]),
    (-b*c*d, [4, 0, 0, 0]),
    (a*d - b*c, [4, 17, 0, 0, 0, 0]),
    (d*(a*d - b*c), [4, 4, 0, 0, 0]),
    (b*c, [9, 0, 0, 0]),
    (1, [9, 6, 0, 0]),
    (1, [0, 5, 13, 3, 3]),
    (1, [4, 3, 5, 5]),
    (a*d - b*c, [4, 3, 13, 0, 0, 0]),
    (a*d - b*c, [5, 0, 0, 4, 4]),
    (1, [7, 9, 0, 0]),
    (1, [0, 5, 3, 9])]

/-- Each cross product used by the four moment groups has its stated factorization. -/
theorem i1RatioScaleCross_eq (s a b c d : ℝ) (i : Fin 32) :
    let ij := i1RatioScaleCrossIndex i
    i1FourPhotonCross (i1ScaleAmplitudePoint s a b c d) ij.1 ij.2 =
      i1RatioScaleRowValue s a b c d (i1RatioScaleCrossRow a b c d i) := by
  fin_cases i <;>
    norm_num [i1FourPhotonCross, i1LastAffine, i1ScaleAmplitudePoint, i1RatioScaleCrossIndex,
      i1RatioScaleRowValue, i1ScaleAffineProduct, i1RatioScaleCrossRow, i1RatioScaleFactor] <;>
    ring

end QED.ThreeLoopE
