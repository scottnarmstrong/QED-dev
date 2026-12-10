/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleAlphabet
public import QED.ThreeLoopE.SetEMastersI1MomentForm

/-!
# Factored dilogarithm arguments of the electron density

An affine logarithm evaluated at the root of another affine form contributes
a dilogarithm of a quotient. Its numerator, denominator and complement are
products already certified by the photon crossing table.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- The four groups of certified crossing rows. -/
abbrev I1ScaleCrossRow := Fin 12 ⊕ Fin 12 ⊕ Fin 12 ⊕ Fin 1

/-- The photon indices associated to the crossing row. -/
@[expose] def i1ScaleCrossIndices : I1ScaleCrossRow → Fin 14 × Fin 14 :=
  Sum.elim i1ScaleCross0Index
    (Sum.elim i1ScaleCross1Index (Sum.elim i1ScaleCross2Index i1ScaleCross3Index))

/-- The selected row of the homogeneous crossing table. -/
@[expose] noncomputable def i1ScaleCrossAtoms : I1ScaleCrossRow → ℝ × List (Fin 30) :=
  Sum.elim i1ScaleCross0Atoms
    (Sum.elim i1ScaleCross1Atoms (Sum.elim i1ScaleCross2Atoms i1ScaleCross3Atoms))

private theorem i1ScaleCrossAtoms_eval (y : Fin 8 → ℝ) (row : I1ScaleCrossRow) :
    i1ScaleAtomProduct y (i1ScaleCrossAtoms row) =
      i1ScaleAffineCross y (i1ScaleCrossIndices row).1 (i1ScaleCrossIndices row).2 := by
  rcases row with r | r
  · exact (i1ScaleCross0_atoms y r).symm
  rcases r with r | r
  · exact (i1ScaleCross1_atoms y r).symm
  rcases r with r | r
  · exact (i1ScaleCross2_atoms y r).symm
  · exact (i1ScaleCross3_atoms y r).symm

/-- Multiply two homogeneous atom products by concatenating their lists. -/
@[expose] noncomputable def i1ScaleAtomMul (A B : ℝ × List (Fin 30)) : ℝ × List (Fin 30) :=
  (A.1*B.1, A.2++B.2)

private theorem i1ScaleAtomMul_eval (y : Fin 8 → ℝ) (A B : ℝ × List (Fin 30)) :
    i1ScaleAtomProduct y (i1ScaleAtomMul A B) =
      i1ScaleAtomProduct y A * i1ScaleAtomProduct y B := by
  simp only [i1ScaleAtomMul, i1ScaleAtomProduct, List.map_append, List.prod_append]
  ring

/-- The two products in a crossing's difference, together with the crossing itself. -/
@[expose] noncomputable def i1ScaleDilogAtoms (row : I1ScaleCrossRow) :
    (ℝ × List (Fin 30)) × (ℝ × List (Fin 30)) × (ℝ × List (Fin 30)) :=
  let (j,i) := i1ScaleCrossIndices row
  (i1ScaleCrossAtoms row,
    i1ScaleAtomMul (i1ScaleInterceptAtoms j) (i1ScaleSlopeAtoms i),
    i1ScaleAtomMul (i1ScaleInterceptAtoms i) (i1ScaleSlopeAtoms j))

/-- Numerator, denominator and complement on the positive radial chart. -/
@[expose] noncomputable def i1ScaleDilogProducts (w u v : ℝ) (row : I1ScaleCrossRow) :
    (ℝ × List (ℝ × ℝ)) × (ℝ × List (ℝ × ℝ)) × (ℝ × List (ℝ × ℝ)) :=
  let (A,B,C) := i1ScaleDilogAtoms row
  (i1ScaleSourceRow w u v A, i1ScaleSourceRow w u v B, i1ScaleSourceRow w u v C)

theorem i1ScaleDilogProducts_eval {u v : ℝ} (hd : u^2-v^2 ≠ 0) (s w : ℝ)
    (row : I1ScaleCrossRow) :
    let y := i1ScaleUnitPoint s w u v
    let j := (i1ScaleCrossIndices row).1
    let i := (i1ScaleCrossIndices row).2
    let A := (i1ScaleDilogProducts w u v row).1
    let B := (i1ScaleDilogProducts w u v row).2.1
    let C := (i1ScaleDilogProducts w u v row).2.2
    (i1ScaleAffineProduct A s = i1ScaleAffineCross y j i) ∧
    (i1ScaleAffineProduct B s = (i1LastAffine y j).1 * (i1LastAffine y i).2) ∧
    (i1ScaleAffineProduct C s = (i1LastAffine y i).1 * (i1LastAffine y j).2) := by
  simp only [i1ScaleDilogProducts, i1ScaleDilogAtoms, i1ScaleSourceRow_eval hd,
    i1ScaleCrossAtoms_eval, i1ScaleAtomMul_eval, ← i1ScaleIntercept_atoms, ← i1ScaleSlope_atoms,
    and_self]

/-- At the center use the same three polynomials with the first two exchanged. -/
theorem i1ScaleDilog_centerArgument {a b c d : ℝ} (hb : b ≠ 0) :
    (d / (c + d*(-a/b))) * (-a/b) = (a*d)/(a*d-c*b) := by
  by_cases h : a*d-c*b = 0
  · have H : c + d * (-a/b) = 0 := by
      field_simp [hb]
      linarith
    simp [H, h]
  · have H : c + d * (-a/b) = -(a*d-c*b)/b := by
      field_simp [hb]
      ring
    rw [H]
    field_simp [hb,h]

/-- At a negative pole this is the ratio of the crossing and the first product. -/
theorem i1ScaleDilog_outsideArgument {a b c d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    1 - c / (d*(-(-a/b))) = (a*d-c*b)/(a*d) := by
  field_simp

/-- The second product is the numerator of the complement in the outside case. -/
theorem i1ScaleDilog_outsideComplement {a b c d : ℝ} (h : a*d ≠ 0) :
    1 - (a*d-c*b)/(a*d) = (c*b)/(a*d) := by
  rw [sub_div, div_self h]
  ring

/-- The centered complement uses the negative of that second product. -/
theorem i1ScaleDilog_centerComplement {a b c d : ℝ} (h : a*d-c*b ≠ 0) :
    1 - (a*d)/(a*d-c*b) = -(c*b)/(a*d-c*b) := by
  field_simp
  ring

end QED.ThreeLoopE
