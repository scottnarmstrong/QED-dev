/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEMastersI1ScaleCore
public import QED.ThreeLoopE.SetEMastersI1SquareRadial

/-!
# Affine scale factors on the electron chart

Factor each homogeneous polynomial appearing in the grouped photon
endpoint directly in the radial scale.
-/

public section

namespace QED.ThreeLoopE

/-- Electron parameters in the rationalized coordinates of the radial integration. -/
@[expose] noncomputable def i1ScaleUnitPoint (s w u v : ℝ) : Fin 8 → ℝ :=
  i1UnitElectronSection (i1PairRadialMap (i1SquareFractionMap ![s,w,u,v]))

private theorem i1ScaleRepresentative_eq (s w u v : ℝ) (hd : u^2-v^2 ≠ 0) :
    i1ScaleRepresentative s w u v = (u^2-v^2) • i1ScaleUnitPoint s w u v := by
  funext i
  fin_cases i <;>
    simp [i1ScaleRepresentative, i1ScaleUnitPoint, i1UnitElectronSection, i1PairRadialMap,
      i1SquareFractionMap, i1SquareFraction] <;> field_simp [hd] <;> ring

/-- The affine scale factors of a homogeneous endpoint polynomial. -/
@[expose] noncomputable def i1ScaleAtomFactors (w u v : ℝ) (i : Fin 30) :
    ℝ × List (ℝ × ℝ) :=
  ![
    (-1 / 2 * (v - w) * (v + w) * (u + 1), [(0, 1)]),
    (1 / 2 * (u - v) * (u * v + u + v + w^2), [(0, 1)]),
    (1 / 2 * (u - v), [(2 * u + 2 * v, u * v + u + v + w^2)]),
    (1 * (u - v) * (u + v), [(0, 1)]),
    (-1 * (v - w) * (v + w), [(0, 1)]),
    (1 / 2 * (v + 1) * (u - w) * (u + w), [(0, 1)]),
    (1 / 2, [(2 * u^2 - 2 * v^2, u^2 * v + u^2 - v * w^2 - w^2)]),
    (1 / 2 * (u + v), [(2 * u - 2 * v, u * v + u - v - w^2)]),
    (1 * (u - w) * (u + w), [(0, 1)]),
    (1 * (u - v) * (u + v), []),
    (1 / 2, [(2 * u^2 - 2 * v^2, u * v^2 - u * w^2 - v^2 + w^2)]),
    (-1 / 2 * (u - v), [(-2 * u - 2 * v, u * v - u - v + w^2)]),
    (1 / 2 * (v - w) * (v + w) * (u - 1), [(0, 1)]),
    (-1 / 2 * (u - v) * (u * v - u - v + w^2), [(0, 1)]),
    (-1 / 2 * (v - 1) * (u - w) * (u + w), [(0, 1)]),
    (-1 / 4 * (v - w) * (v + w), [(0, 1), (4 * u^2 - 4 * v^2, u^2 * v^2 + 2 * u^2 * v - u^2 * w^2
      + 2 * u^2 - v^2 - 2 * v * w^2 - w^2)]),
    (1 / 2 * (u - v) * (u - w) * (u + v) * (u + w), [(0, 1), (2, v + 1)]),
    (-1 / 4 * (u - v)^2, [(0, 1), (-4 * u^2 - 8 * u * v - 4 * v^2, u^2 * v^2 - u^2 + 2 * u * v *
      w^2 - 2 * u * v - v^2 + w^4)]),
    (1 / 4 * (u - v) * (v - w) * (v + w), [(0, 1), (-2 * u^2 - 2 * u * v - 2 * u - 2 * v, u^2 * v
      + u^2 + u * w^2 - u - v - w^2)]),
    (1 / 4 * (u - v) * (v - w) * (v + w), [(0, 1), (-4 * u - 4 * v, u^2 * v + u^2 + u * w^2 - u -
      v - w^2)]),
    (1 / 2 * (u - v) * (u + v) * (v - w) * (v + w), [(0, 1), (-2, u - 1)]),
    (1 / 4 * (u - v) * (u + v), [(0, 1), (2 * u^2 * v - 2 * u^2 - 2 * u * v^2 + 2 * u * w^2 - 2 *
      v^2 - 2 * v * w^2 + 4 * w^2, u^2 * v^2 - u^2 - v^2 - w^4 + 2 * w^2)]),
    (-1 / 2 * (v - w) * (v + w) * (u - v) * (u - w) * (u + w), [(0, 1), (0, 1)]),
    (-1 / 4 * (u - v) * (u - w) * (u + w), [(0, 1), (-4 * u - 4 * v, u * v^2 - u - v^2 + v * w^2 -
      v + w^2)]),
    (-1 / 4 * (u - w) * (u + w), [(0, 1), (-4 * u^2 + 4 * v^2, u^2 * v^2 - u^2 - 2 * u * v^2 + 2 *
      u * w^2 - v^2 * w^2 + 2 * v^2 - w^2)]),
    (-1 / 4 * (u - v) * (u - w) * (u + w), [(0, 1), (2 * u * v - 2 * u + 2 * v^2 - 2 * v, u * v^2
      - u - v^2 + v * w^2 - v + w^2)]),
    (1 / 4 * (u - v) * (u - w) * (u + v) * (u + w) * (v - w) * (v + w), [(0, 1), (0, 1), (-4, w^2
      - 1)]),
    (1 / 4 * (u - v) * (u - w) * (u + v) * (u + w) * (v - w) * (v + w), [(0, 1), (0, 1), (-2 * u -
      2, w^2 - 1)]),
    (1 / 4 * (u - v) * (u - w) * (u + v) * (u + w) * (v - w) * (v + w), [(0, 1), (0, 1), (2 * v -
      2, w^2 - 1)]),
    (1 / 4 * (u - w) * (u + w) * (v - w) * (v + w) * (u - v)^2 * (u + v)^2, [(0, 1), (0, 1), (-2,
      w - 1), (2, w + 1)])] i

private theorem i1ScaleAtom_factor_0 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 0 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 0) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_1 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 1 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 1) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_2 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 2 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 2) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_3 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 3 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 3) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_4 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 4 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 4) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_5 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 5 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 5) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_6 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 6 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 6) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_7 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 7 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 7) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_8 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 8 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 8) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_9 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 9 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 9) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_10 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 10 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 10) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_11 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 11 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 11) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_12 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 12 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 12) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_13 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 13 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 13) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_14 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 14 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 14) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_15 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 15 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 15) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_16 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 16 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 16) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_17 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 17 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 17) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_18 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 18 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 18) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_19 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 19 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 19) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_20 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 20 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 20) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_21 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 21 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 21) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_22 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 22 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 22) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_23 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 23 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 23) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_24 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 24 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 24) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_25 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 25 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 25) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_26 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 26 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 26) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_27 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 27 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 27) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_28 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 28 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 28) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

private theorem i1ScaleAtom_factor_29 (s w u v : ℝ) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) 29 =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v 29) s := by
  norm_num [i1ScaleAtom, i1ScaleRepresentative, i1ScaleAffineProduct, i1ScaleAtomFactors]
  ring

/-- Each homogeneous endpoint polynomial is a product of affine scale factors. -/
theorem i1ScaleAtom_factor (s w u v : ℝ) (i : Fin 30) :
    i1ScaleAtom (i1ScaleRepresentative s w u v) i =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v i) s := by
  fin_cases i
  · exact i1ScaleAtom_factor_0 s w u v
  · exact i1ScaleAtom_factor_1 s w u v
  · exact i1ScaleAtom_factor_2 s w u v
  · exact i1ScaleAtom_factor_3 s w u v
  · exact i1ScaleAtom_factor_4 s w u v
  · exact i1ScaleAtom_factor_5 s w u v
  · exact i1ScaleAtom_factor_6 s w u v
  · exact i1ScaleAtom_factor_7 s w u v
  · exact i1ScaleAtom_factor_8 s w u v
  · exact i1ScaleAtom_factor_9 s w u v
  · exact i1ScaleAtom_factor_10 s w u v
  · exact i1ScaleAtom_factor_11 s w u v
  · exact i1ScaleAtom_factor_12 s w u v
  · exact i1ScaleAtom_factor_13 s w u v
  · exact i1ScaleAtom_factor_14 s w u v
  · exact i1ScaleAtom_factor_15 s w u v
  · exact i1ScaleAtom_factor_16 s w u v
  · exact i1ScaleAtom_factor_17 s w u v
  · exact i1ScaleAtom_factor_18 s w u v
  · exact i1ScaleAtom_factor_19 s w u v
  · exact i1ScaleAtom_factor_20 s w u v
  · exact i1ScaleAtom_factor_21 s w u v
  · exact i1ScaleAtom_factor_22 s w u v
  · exact i1ScaleAtom_factor_23 s w u v
  · exact i1ScaleAtom_factor_24 s w u v
  · exact i1ScaleAtom_factor_25 s w u v
  · exact i1ScaleAtom_factor_26 s w u v
  · exact i1ScaleAtom_factor_27 s w u v
  · exact i1ScaleAtom_factor_28 s w u v
  · exact i1ScaleAtom_factor_29 s w u v

/-- Homogeneous degree of each endpoint polynomial. -/
@[expose] def i1ScaleAtomDegree (i : Fin 30) : ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4] i

private theorem i1ScaleAtom_smul (c : ℝ) (y : Fin 8 → ℝ) (i : Fin 30) :
    i1ScaleAtom (c • y) i = c ^ i1ScaleAtomDegree i * i1ScaleAtom y i := by
  fin_cases i <;> norm_num [i1ScaleAtom, i1ScaleAtomDegree, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Recover the factored endpoint polynomial on the unit chart. -/
theorem i1ScaleAtom_unit (s w u v : ℝ) (hd : u^2-v^2 ≠ 0) (i : Fin 30) :
    i1ScaleAtom (i1ScaleUnitPoint s w u v) i =
      i1ScaleAffineProduct (i1ScaleAtomFactors w u v i) s / (u^2-v^2)^i1ScaleAtomDegree i := by
  apply (eq_div_iff (pow_ne_zero _ hd)).2
  rw [← i1ScaleAtom_factor, i1ScaleRepresentative_eq s w u v hd, i1ScaleAtom_smul, mul_comm]

end QED.ThreeLoopE
