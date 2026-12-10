/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorPolyPrimitive
public import QED.ThreeLoopE.SetEMastersI4P1OuterDilog
public import QED.ThreeLoopE.SetEMastersI4P2ScaleLogSq

/-!
# Set (e), master I₄: quadratic reciprocal primitive, sector 4

Polynomial coefficients of the normalized reciprocal words are
given in the physical integration coordinate.
-/

@[expose] public section

open Real Polynomial
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

noncomputable def i4P2OuterPrimitiveData300Word00 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word01 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word02 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word03 (z : ℝ) : Polynomial ℝ :=
  C ((2) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word04 (z : ℝ) : Polynomial ℝ :=
  C ((6) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word05 (z : ℝ) : Polynomial ℝ :=
  C ((-6) / (z * (2 * z - 1)))
  + C (((4) / (z * (2 * z - 1))) * (log (1 - z)))
  + C (((-4) / (z * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word06 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word07 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word08 (z : ℝ) : Polynomial ℝ :=
  C ((6) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word09 (z : ℝ) : Polynomial ℝ :=
  C ((2) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word10 (z : ℝ) : Polynomial ℝ :=
  C ((2) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word11 (z : ℝ) : Polynomial ℝ :=
  C ((3) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((6 - 12 * z) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 1
  + C ((9 * z - 6) / (z * (z - 1) ^ 2 * (2 * z - 1)))
  + C (((-2) / (z * (2 * z - 1))) * (log (1 - z)))
  + C (((2) / (z * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word12 (z : ℝ) : Polynomial ℝ :=
  C (((3) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 2
  + C (((6 - 12 * z) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 1
  + C (((3) / ((z - 1) ^ 2)) * (log (1 - z)))
  + C (((-3) / (z ^ 2 * (z - 1) ^ 2)) * (log (z))) * X ^ 2
  + C (((12 * z - 6) / (z ^ 2 * (z - 1) ^ 2)) * (log (z))) * X ^ 1
  + C (((-3) / ((z - 1) ^ 2)) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word13 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word14 (z : ℝ) : Polynomial ℝ :=
  C ((2) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word15 (z : ℝ) : Polynomial ℝ :=
  C ((12) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word16 (z : ℝ) : Polynomial ℝ :=
  C ((-6) / (z * (2 * z - 1)))
  + C (((10) / (z * (2 * z - 1))) * (log (1 - z)))
  + C (((-4) / (z * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word17 (z : ℝ) : Polynomial ℝ :=
  C ((2) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word18 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word19 (z : ℝ) : Polynomial ℝ :=
  C ((-6) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word20 (z : ℝ) : Polynomial ℝ :=
  C ((6) / (z * (z - 1)))
  + C (((-4) / (z * (z - 1))) * (log (1 - z)))
  + C (((4) / (z * (z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word21 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word22 (z : ℝ) : Polynomial ℝ :=
  C ((6) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word23 (z : ℝ) : Polynomial ℝ :=
  C ((6 - 14 * z) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word24 (z : ℝ) : Polynomial ℝ :=
  C ((-24) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word25 (z : ℝ) : Polynomial ℝ :=
  C ((-6) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((6 * z + 6) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 1
  + C ((6 * z ^ 2 - 30 * z + 18) / (z * (z - 1) ^ 2 * (2 * z - 1)))
  + C (((-2) / ((z - 1) * (2 * z - 1))) * (log (1 - 2 * z)))
  + C (((18 - 16 * z) / (z * (z - 1) * (2 * z - 1))) * (log (1 - z)))
  + C (((12) / (z * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word26 (z : ℝ) : Polynomial ℝ :=
  C ((3) / (z ^ 2 * (z - 1))) * X ^ 1
  + C ((11 - 14 * z) / (z * (z - 1) * (2 * z - 1)))
  + C (((-12) / (z * (2 * z - 1))) * (log (z)))
  + C (((6 * z - 8) / (z * (z - 1) * (2 * z - 1))) * (log (z) * log (1 - z)))
  + C (((3 - 2 * z) / (z * (z - 1) * (2 * z - 1))) * (log (z) ^ 2))
  + C (((-2) / (z * (z - 1))) * ((log (z) ^ 2) / (2)))
  + C (((2) / ((z - 1) * (2 * z - 1))) * (i4RealDilog (2 * z/(z - 1) - 1/(z - 1))))
  + C (((-6) / (z * (2 * z - 1))) * (i4RealDilog (z)))
  + C (((-2) / ((z - 1) * (2 * z - 1))) * (log (1 - 2 * z) * log (1 - z)))
  + C (((-6) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 2
  + C (((6 * z + 6) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 1
  + C (((12 - 18 * z) / (z * (z - 1) ^ 2 * (2 * z - 1))) * (log (1 - z)))
  + C (((7 - 5 * z) / (z * (z - 1) * (2 * z - 1))) * (log (1 - z) ^ 2))
  + C (((2) / ((z - 1) * (2 * z - 1))) * (log (z) * log (1 - 2 * z)))
  + C (((-1) / (3 * (z - 1) * (2 * z - 1))) * (π ^ 2))

noncomputable def i4P2OuterPrimitiveData300Word27 (z : ℝ) : Polynomial ℝ :=
  C (((6) / (z * (2 * z - 1))) * (i4RealDilog (-2 * z/(z ^ 2 - 2 * z + 1) + 1/(z ^ 2 - 2 * z +
    1))))
  + C (((-6) / (z * (2 * z - 1))) * (i4RealDilog (-z/(z - 1))))
  + C (((-6) / (z * (2 * z - 1))) * (i4RealDilog (2 * z/(z - 1) - 1/(z - 1))))
  + C (((6) / (z * (2 * z - 1))) * (i4RealDilog (z ^ 2/(z ^ 2 - 2 * z + 1))))
  + C (((-6) / (z * (2 * z - 1))) * (log (1 - 2 * z) * log (1 - z)))
  + C (((18) / (z * (2 * z - 1))) * (log (1 - z) ^ 2))
  + C (((6) / (z * (2 * z - 1))) * (log (z) * log (1 - 2 * z)))
  + C (((-18) / (z * (2 * z - 1))) * (log (z) * log (1 - z)))

noncomputable def i4P2OuterPrimitiveData300Word28 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word29 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word30 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word31 (z : ℝ) : Polynomial ℝ :=
  C ((-6) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word32 (z : ℝ) : Polynomial ℝ :=
  C ((-3) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((6) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 1
  + C ((-3) / ((z - 1) ^ 2 * (2 * z - 1)))
  + C (((-4) / ((z - 1) * (2 * z - 1))) * (log (1 - z)))
  + C (((4) / ((z - 1) * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word33 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word34 (z : ℝ) : Polynomial ℝ :=
  C ((2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word35 (z : ℝ) : Polynomial ℝ :=
  C ((-6) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word36 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word37 (z : ℝ) : Polynomial ℝ :=
  C ((15) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((-24) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 1
  + C ((36 * z - 21) / ((z - 1) ^ 2 * (2 * z - 1)))
  + C (((2) / ((z - 1) * (2 * z - 1))) * (log (1 - z)))
  + C (((-2) / ((z - 1) * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word38 (z : ℝ) : Polynomial ℝ :=
  C (((3) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 2
  + C (((6) / (z ^ 2 * (z - 1))) * (log (1 - z))) * X ^ 1
  + C (((3) / ((z - 1) ^ 2)) * (log (1 - z)))
  + C (((-3) / (z ^ 2 * (z - 1) ^ 2)) * (log (z))) * X ^ 2
  + C (((-6) / (z ^ 2 * (z - 1))) * (log (z))) * X ^ 1
  + C (((-3) / ((z - 1) ^ 2)) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word39 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word40 (z : ℝ) : Polynomial ℝ :=
  C ((18 * z - 20) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word41 (z : ℝ) : Polynomial ℝ :=
  C (((18) / (z * (2 * z - 1))) * (log (1 - z)))
  + C (((-18) / (z * (2 * z - 1))) * (log (z)))
  + C ((3) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((-6) / (z * (z - 1) ^ 2)) * X ^ 1
  + C ((3) / ((z - 1) ^ 2))

noncomputable def i4P2OuterPrimitiveData300Word42 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word43 (z : ℝ) : Polynomial ℝ :=
  C ((6) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word44 (z : ℝ) : Polynomial ℝ :=
  C ((6 - 14 * z) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word45 (z : ℝ) : Polynomial ℝ :=
  C ((-24) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word46 (z : ℝ) : Polynomial ℝ :=
  C ((18) / (z * (2 * z - 1)))
  + C (((-2) / ((z - 1) * (2 * z - 1))) * (log (1 - 2 * z)))
  + C (((18 - 16 * z) / (z * (z - 1) * (2 * z - 1))) * (log (1 - z)))
  + C (((12) / (z * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word47 (z : ℝ) : Polynomial ℝ :=
  C ((4 - 12 * z) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word48 (z : ℝ) : Polynomial ℝ :=
  C ((-2) / (z * (z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word49 (z : ℝ) : Polynomial ℝ :=
  C ((14 * z - 18) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word50 (z : ℝ) : Polynomial ℝ :=
  C ((3) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((6) / (z ^ 2 * (z - 1))) * X ^ 1
  + C ((9 * z - 6) / (z * (z - 1) ^ 2))
  + C (((2) / (z * (z - 1))) * (log (1 - z)))
  + C (((-2) / (z * (z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word51 (z : ℝ) : Polynomial ℝ :=
  C ((-4) / ((z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word52 (z : ℝ) : Polynomial ℝ :=
  C ((-18) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word53 (z : ℝ) : Polynomial ℝ :=
  C ((2 - 8 * z) / (z * (z - 1) * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word54 (z : ℝ) : Polynomial ℝ :=
  C ((-20) / (z * (2 * z - 1)))

noncomputable def i4P2OuterPrimitiveData300Word55 (z : ℝ) : Polynomial ℝ :=
  C ((6) / (z ^ 2 * (z - 1))) * X ^ 1
  + C ((6) / (z * (2 * z - 1)))
  + C (((-4) / ((z - 1) * (2 * z - 1))) * (log (1 - 2 * z)))
  + C (((6 * z - 2) / (z * (z - 1) * (2 * z - 1))) * (log (1 - z)))
  + C (((4) / (z * (2 * z - 1))) * (log (z)))

noncomputable def i4P2OuterPrimitiveData300Word56 (z : ℝ) : Polynomial ℝ :=
  C (((-3) / (z ^ 2 * (z - 1) ^ 2)) * (log (z))) * X ^ 2
  + C (((12 - 6 * z) / (z ^ 2 * (z - 1) ^ 2)) * (log (z))) * X ^ 1
  + C (((6 - 9 * z) / (z * (z - 1) ^ 2 * (2 * z - 1))) * (log (z)))
  + C (((12 * z - 14) / (z * (z - 1) * (2 * z - 1))) * (log (z) * log (1 - z)))
  + C (((-2) / (z * (z - 1))) * ((log (z) ^ 2) / (2)))
  + C ((-18) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 2
  + C ((54 - 12 * z) / (z ^ 2 * (z - 1) ^ 2)) * X ^ 1
  + C ((-44 * z ^ 2 + 22 * z - 2) / (z * (z - 1) ^ 2 * (2 * z - 1)))
  + C (((-6) / (z * (2 * z - 1))) * (i4RealDilog (-2 * z/(z ^ 2 - 2 * z + 1) + 1/(z ^ 2 - 2 * z +
    1))))
  + C (((12) / (z * (2 * z - 1))) * (i4RealDilog (-z/(z - 1))))
  + C (((20 * z - 18) / (z * (z - 1) * (2 * z - 1))) * (i4RealDilog (2 * z/(z - 1) - 1/(z - 1))))
  + C (((-6) / (z * (2 * z - 1))) * (i4RealDilog (z)))
  + C (((-12) / (z * (2 * z - 1))) * (i4RealDilog (z ^ 2/(z ^ 2 - 2 * z + 1))))
  + C (((10 * z - 12) / (z * (z - 1) * (2 * z - 1))) * (log (1 - 2 * z) * log (1 - z)))
  + C (((6) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 2
  + C (((6 * z - 18) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - z))) * X ^ 1
  + C (((6 * z ^ 2 + 6 * z - 6) / (z * (z - 1) ^ 2 * (2 * z - 1))) * (log (1 - z)))
  + C (((22 - 20 * z) / (z * (z - 1) * (2 * z - 1))) * (log (1 - z) ^ 2))
  + C (((7 * z - 6) / (z * (z - 1) * (2 * z - 1))) * (log (z) ^ 2))
  + C (((12 - 10 * z) / (z * (z - 1) * (2 * z - 1))) * (log (z) * log (1 - 2 * z)))
  + C (((-1) / (3 * (z - 1) * (2 * z - 1))) * (π ^ 2))
  + C (((3) / (z ^ 2 * (z - 1) ^ 2)) * (log (1 - 2 * z))) * X ^ 2
  + C (((-6) / (z * (z - 1) ^ 2)) * (log (1 - 2 * z))) * X ^ 1
  + C (((3) / ((z - 1) ^ 2)) * (log (1 - 2 * z)))

/-- Part of the polynomial-coefficient primitive on sector 4. -/
noncomputable def i4P2OuterPrimitiveData300 (z : ℝ) :
    List (Polynomial ℝ × List I4OuterRoot) := [
  (i4P2OuterPrimitiveData300Word00 z, [.left, .left, .left, .one]),
  (i4P2OuterPrimitiveData300Word01 z, [.left, .left, .left, .zero]),
  (i4P2OuterPrimitiveData300Word02 z, [.left, .left, .one, .one]),
  (i4P2OuterPrimitiveData300Word03 z, [.left, .left, .one, .right]),
  (i4P2OuterPrimitiveData300Word04 z, [.left, .left, .one, .zero]),
  (i4P2OuterPrimitiveData300Word05 z, [.left, .left, .one]),
  (i4P2OuterPrimitiveData300Word06 z, [.left, .left, .right, .one]),
  (i4P2OuterPrimitiveData300Word07 z, [.left, .left, .right, .zero]),
  (i4P2OuterPrimitiveData300Word08 z, [.left, .left, .zero, .one]),
  (i4P2OuterPrimitiveData300Word09 z, [.left, .left, .zero, .right]),
  (i4P2OuterPrimitiveData300Word10 z, [.left, .left, .zero, .zero]),
  (i4P2OuterPrimitiveData300Word11 z, [.left, .left, .zero]),
  (i4P2OuterPrimitiveData300Word12 z, [.left, .left]),
  (i4P2OuterPrimitiveData300Word13 z, [.left, .one, .one, .one]),
  (i4P2OuterPrimitiveData300Word14 z, [.left, .one, .one, .right]),
  (i4P2OuterPrimitiveData300Word15 z, [.left, .one, .one, .zero]),
  (i4P2OuterPrimitiveData300Word16 z, [.left, .one, .one]),
  (i4P2OuterPrimitiveData300Word17 z, [.left, .one, .right, .one]),
  (i4P2OuterPrimitiveData300Word18 z, [.left, .one, .right, .right]),
  (i4P2OuterPrimitiveData300Word19 z, [.left, .one, .right, .zero]),
  (i4P2OuterPrimitiveData300Word20 z, [.left, .one, .right]),
  (i4P2OuterPrimitiveData300Word21 z, [.left, .one, .zero, .left]),
  (i4P2OuterPrimitiveData300Word22 z, [.left, .one, .zero, .one]),
  (i4P2OuterPrimitiveData300Word23 z, [.left, .one, .zero, .right]),
  (i4P2OuterPrimitiveData300Word24 z, [.left, .one, .zero, .zero]),
  (i4P2OuterPrimitiveData300Word25 z, [.left, .one, .zero]),
  (i4P2OuterPrimitiveData300Word26 z, [.left, .one]),
  (i4P2OuterPrimitiveData300Word27 z, [.left, .prod]),
  (i4P2OuterPrimitiveData300Word28 z, [.left, .right, .left, .one]),
  (i4P2OuterPrimitiveData300Word29 z, [.left, .right, .left, .zero]),
  (i4P2OuterPrimitiveData300Word30 z, [.left, .right, .one, .one]),
  (i4P2OuterPrimitiveData300Word31 z, [.left, .right, .one, .zero]),
  (i4P2OuterPrimitiveData300Word32 z, [.left, .right, .one]),
  (i4P2OuterPrimitiveData300Word33 z, [.left, .right, .right, .one]),
  (i4P2OuterPrimitiveData300Word34 z, [.left, .right, .right, .zero]),
  (i4P2OuterPrimitiveData300Word35 z, [.left, .right, .zero, .one]),
  (i4P2OuterPrimitiveData300Word36 z, [.left, .right, .zero, .zero]),
  (i4P2OuterPrimitiveData300Word37 z, [.left, .right, .zero]),
  (i4P2OuterPrimitiveData300Word38 z, [.left, .right]),
  (i4P2OuterPrimitiveData300Word39 z, [.left, .zero, .left, .one]),
  (i4P2OuterPrimitiveData300Word40 z, [.left, .zero, .left, .zero]),
  (i4P2OuterPrimitiveData300Word41 z, [.left, .zero, .left]),
  (i4P2OuterPrimitiveData300Word42 z, [.left, .zero, .one, .left]),
  (i4P2OuterPrimitiveData300Word43 z, [.left, .zero, .one, .one]),
  (i4P2OuterPrimitiveData300Word44 z, [.left, .zero, .one, .right]),
  (i4P2OuterPrimitiveData300Word45 z, [.left, .zero, .one, .zero]),
  (i4P2OuterPrimitiveData300Word46 z, [.left, .zero, .one]),
  (i4P2OuterPrimitiveData300Word47 z, [.left, .zero, .right, .one]),
  (i4P2OuterPrimitiveData300Word48 z, [.left, .zero, .right, .right]),
  (i4P2OuterPrimitiveData300Word49 z, [.left, .zero, .right, .zero]),
  (i4P2OuterPrimitiveData300Word50 z, [.left, .zero, .right]),
  (i4P2OuterPrimitiveData300Word51 z, [.left, .zero, .zero, .left]),
  (i4P2OuterPrimitiveData300Word52 z, [.left, .zero, .zero, .one]),
  (i4P2OuterPrimitiveData300Word53 z, [.left, .zero, .zero, .right]),
  (i4P2OuterPrimitiveData300Word54 z, [.left, .zero, .zero, .zero]),
  (i4P2OuterPrimitiveData300Word55 z, [.left, .zero, .zero]),
  (i4P2OuterPrimitiveData300Word56 z, [.left, .zero]),
]

end QED.ThreeLoopE

end
