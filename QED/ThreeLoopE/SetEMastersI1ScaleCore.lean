/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAffine

/-!
# Affine factors in the electron scale

Evaluate the last-photon coefficient and logarithm polynomials at
homogeneous representatives of the rationalized pair chart.
-/

public section

namespace QED.ThreeLoopE

/-- Homogeneous electron coordinates with y₂ = u² - v². -/
@[expose] noncomputable def i1ScaleRepresentative (s w u v : ℝ) : Fin 8 → ℝ :=
  ![s*(w^2-v^2)*(1+u)/2, s*(u^2-w^2)*(1+v)/2, u^2-v^2,
    s*(w^2-v^2)*(1-u)/2, s*(u^2-w^2)*(1-v)/2, 0, 0, 0]

/-- Evaluate a constant times a finite product of affine factors in the scale. -/
@[expose] def i1ScaleAffineProduct (row : ℝ × List (ℝ × ℝ)) (s : ℝ) : ℝ :=
  row.1 * (row.2.map (fun p => p.1 + p.2*s)).prod

/-- The cross product of two affine coefficients in the last photon. -/
@[expose] def i1ScaleAffineCross (y : Fin 8 → ℝ) (i j : Fin 14) : ℝ :=
  (i1LastAffine y i).1 * (i1LastAffine y j).2 -
    (i1LastAffine y j).1 * (i1LastAffine y i).2

/-- Homogeneous polynomial factors of the grouped last-photon coefficients. -/
@[expose] def i1ScaleAtom (y : Fin 8 → ℝ) (i : Fin 30) : ℝ :=
  ![
    y 0,
    y 0 + y 1,
    y 0 + y 1 + y 2,
    y 0 + y 1 + y 3 + y 4,
    y 0 + y 3,
    y 1,
    y 1 + y 2,
    y 1 + y 2 + y 3,
    y 1 + y 4,
    y 2,
    y 2 + y 3,
    y 2 + y 3 + y 4,
    y 3,
    y 3 + y 4,
    y 4,
    y 0 * y 1 + y 0 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3,
    y 0 * y 1 + y 1^2 + y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 4,
    y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 3 + y 2 * y 4,
    y 0 * y 2 + y 0 * y 3 + y 1 * y 3,
    y 0 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3,
    y 0 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 3^2 + y 3 * y 4,
    y 0 * y 2 + y 0 * y 3 - y 1 * y 4 - y 2 * y 4,
    y 0 * y 4 - y 1 * y 3,
    y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 4,
    y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4,
    y 1 * y 3 + y 1 * y 4 + y 2 * y 4,
    y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1
      * y 2 * y 3 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4,
    y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1
      * y 3 * y 4,
    y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1 * y 3 * y 4 + y 2
      * y 3 * y 4,
    y 0^2 * y 1 * y 2 + y 0^2 * y 1 * y 3 + y 0^2 * y 1 * y 4 + y 0^2 * y 2 * y 4 + y 0^2 * y 3 *
      y 4 + y 0 * y 1^2 * y 2 + y 0 * y 1^2 * y 3 + y 0 * y 1^2 * y 4 + y 0 * y 1 * y 2^2 + 2 * y
      0 * y 1 * y 2 * y 3 + 2 * y 0 * y 1 * y 2 * y 4 + y 0 * y 1 * y 3^2 + 4 * y 0 * y 1 * y 3 *
      y 4 + y 0 * y 1 * y 4^2 + y 0 * y 2^2 * y 4 + 2 * y 0 * y 2 * y 3 * y 4 + y 0 * y 2 * y 4^2
      + y 0 * y 3^2 * y 4 + y 0 * y 3 * y 4^2 + y 1^2 * y 2 * y 3 + y 1^2 * y 3 * y 4 + y 1 * y
      2^2 * y 3 + y 1 * y 2 * y 3^2 + 2 * y 1 * y 2 * y 3 * y 4 + y 1 * y 3^2 * y 4 + y 1 * y 3 *
      y 4^2 + y 2^2 * y 3 * y 4 + y 2 * y 3^2 * y 4 + y 2 * y 3 * y 4^2] i

/-- Evaluate an indexed product of homogeneous factors. -/
@[expose] def i1ScaleAtomProduct (y : Fin 8 → ℝ) (p : ℝ × List (Fin 30)) : ℝ :=
  p.1 * (p.2.map (i1ScaleAtom y)).prod

/-- Homogeneous factor indices of the indicated source polynomial. -/
@[expose] def i1ScaleInterceptAtoms (i : Fin 14) : ℝ × List (Fin 30) :=
  ![(1, [17]), (1, [11]), (1, [26]), (1, [24]), (1, [11, 2, 3]), (1, [11, 11]), (1, [29]), (1, [7,
    8, 11]), (-1, [9, 22]), (1, [5, 11]), (1, [23]), (1, [11, 1]), (1, [27]), (1, [11, 16])] i

/-- Verify the homogeneous factorization of the last-photon coefficient. -/
theorem i1ScaleIntercept_atoms (y : Fin 8 → ℝ) (i : Fin 14) :
    (i1LastAffine y i).1 =
      i1ScaleAtomProduct y (i1ScaleInterceptAtoms i) := by
  fin_cases i <;>
    norm_num [i1ScaleInterceptAtoms, i1ScaleAtomProduct, i1ScaleAtom, i1LastAffine] <;> ring

/-- Homogeneous factor indices of the indicated source polynomial. -/
@[expose] def i1ScaleSlopeAtoms (i : Fin 14) : ℝ × List (Fin 30) :=
  ![(1, [2]), (1, []), (1, [15]), (1, [7]), (1, [2, 2]), (0, []), (1, [7, 2, 4]), (1, [7, 7]), (1,
    [12, 2]), (1, [7]), (1, [6]), (1, [2]), (1, [7, 0]), (1, [7, 2])] i

/-- Verify the homogeneous factorization of the last-photon coefficient. -/
theorem i1ScaleSlope_atoms (y : Fin 8 → ℝ) (i : Fin 14) :
    (i1LastAffine y i).2 =
      i1ScaleAtomProduct y (i1ScaleSlopeAtoms i) := by
  fin_cases i <;>
    norm_num [i1ScaleSlopeAtoms, i1ScaleAtomProduct, i1ScaleAtom, i1LastAffine] <;> ring

/-- The indicated pair of last-photon affine coefficients. -/
@[expose] def i1ScaleCross0Index (i : Fin 12) : Fin 14 × Fin 14 :=
  ![(8,9), (9,10), (9,11), (10,11), (9,12), (10,12), (9,13), (11,13), (12,13), (8,0), (8,2),
    (8,4)] i

/-- Homogeneous factor indices of the indicated source polynomial. -/
@[expose] def i1ScaleCross0Atoms (i : Fin 12) : ℝ × List (Fin 30) :=
  ![(-1, [25, 18]), (-1, [10, 25]), (-1, [11, 18]), (-1, [9, 21]), (-1, [7, 14, 18]), (1, [5, 12,
    21]), (-1, [7, 11, 25]), (1, [11, 2, 21]), (1, [7, 21, 22]), (-1, [13, 2, 19]), (-1, [19,
    28]), (-1, [13, 20, 2, 2])] i

/-- Verify the homogeneous factorization of the last-photon coefficient. -/
theorem i1ScaleCross0_atoms (y : Fin 8 → ℝ) (i : Fin 12) :
    i1ScaleAffineCross y (i1ScaleCross0Index i).1 (i1ScaleCross0Index i).2 =
      i1ScaleAtomProduct y (i1ScaleCross0Atoms i) := by
  fin_cases i <;>
    norm_num [i1ScaleCross0Atoms, i1ScaleAtomProduct, i1ScaleAtom, i1LastAffine,
      i1ScaleCross0Index, i1ScaleAffineCross] <;> ring

/-- The indicated pair of last-photon affine coefficients. -/
@[expose] def i1ScaleCross1Index (i : Fin 12) : Fin 14 × Fin 14 :=
  ![(8,6), (9,1), (9,3), (9,5), (9,7), (10,0), (10,9), (10,1), (11,0), (11,9), (11,1), (10,2)] i

/-- Homogeneous factor indices of the indicated source polynomial. -/
@[expose] def i1ScaleCross1Atoms (i : Fin 12) : ℝ × List (Fin 30) :=
  ![(-1, [2, 20, 28]), (-1, [10, 11]), (-1, [7, 10, 14]), (-1, [7, 11, 11]), (-1, [11, 14, 7, 7]),
    (-1, [9, 19]), (1, [10, 25]), (-1, [9, 10]), (-1, [9, 13, 2]), (1, [11, 18]), (-1, [9, 11]),
    (1, [5, 12, 19])] i

/-- Verify the homogeneous factorization of the last-photon coefficient. -/
theorem i1ScaleCross1_atoms (y : Fin 8 → ℝ) (i : Fin 12) :
    i1ScaleAffineCross y (i1ScaleCross1Index i).1 (i1ScaleCross1Index i).2 =
      i1ScaleAtomProduct y (i1ScaleCross1Atoms i) := by
  fin_cases i <;>
    norm_num [i1ScaleCross1Atoms, i1ScaleAtomProduct, i1ScaleAtom, i1LastAffine,
      i1ScaleCross1Index, i1ScaleAffineCross] <;> ring

/-- The indicated pair of last-photon affine coefficients. -/
@[expose] def i1ScaleCross2Index (i : Fin 12) : Fin 14 × Fin 14 :=
  ![(10,3), (12,2), (12,9), (12,3), (11,4), (11,5), (13,4), (13,9), (13,5), (12,6), (12,7),
    (13,6)] i

/-- Homogeneous factor indices of the indicated source polynomial. -/
@[expose] def i1ScaleCross2Atoms (i : Fin 12) : ℝ × List (Fin 30) :=
  ![(1, [5, 10, 12]), (1, [5, 12, 28]), (1, [7, 14, 18]), (1, [5, 7, 12, 14]), (-1, [11, 13, 2,
    2]), (-1, [11, 11, 2]), (-1, [11, 20, 2, 2]), (1, [7, 11, 25]), (-1, [7, 11, 11, 2]), (-1, [7,
    28, 22]), (-1, [14, 7, 7, 22]), (-1, [7, 2, 20, 22])] i

/-- Verify the homogeneous factorization of the last-photon coefficient. -/
theorem i1ScaleCross2_atoms (y : Fin 8 → ℝ) (i : Fin 12) :
    i1ScaleAffineCross y (i1ScaleCross2Index i).1 (i1ScaleCross2Index i).2 =
      i1ScaleAtomProduct y (i1ScaleCross2Atoms i) := by
  fin_cases i <;>
    norm_num [i1ScaleCross2Atoms, i1ScaleAtomProduct, i1ScaleAtom, i1LastAffine,
      i1ScaleCross2Index, i1ScaleAffineCross] <;> ring

/-- The indicated pair of last-photon affine coefficients. -/
@[expose] def i1ScaleCross3Index (i : Fin 1) : Fin 14 × Fin 14 :=
  ![(13,7)] i

/-- Homogeneous factor indices of the indicated source polynomial. -/
@[expose] def i1ScaleCross3Atoms (i : Fin 1) : ℝ × List (Fin 30) :=
  ![(-1, [11, 7, 7, 22])] i

/-- Verify the homogeneous factorization of the last-photon coefficient. -/
theorem i1ScaleCross3_atoms (y : Fin 8 → ℝ) (i : Fin 1) :
    i1ScaleAffineCross y (i1ScaleCross3Index i).1 (i1ScaleCross3Index i).2 =
      i1ScaleAtomProduct y (i1ScaleCross3Atoms i) := by
  fin_cases i
  norm_num [i1ScaleCross3Atoms, i1ScaleAtomProduct, i1ScaleAtom, i1LastAffine,
      i1ScaleCross3Index, i1ScaleAffineCross]
  ring

end QED.ThreeLoopE
