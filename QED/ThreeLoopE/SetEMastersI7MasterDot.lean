/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Master
public import QED.ThreeLoopE.SetEMastersPhysicalLine
import QED.ThreeLoopE.SetEMastersPhysicalDot

/-!
# I₇ and its dotted companion as certificate values

`setEI7F` is the member with `D₂` squared of the family of integrals that defines
`setEMasterI7` (`setEI7F_eq_master`). Hence a value continued along a line of labels, as in an
integration-by-parts certificate, is `setEMasterI7` at the label of `I₇` and `setEI7F` at the
dotted label (`setEMasterI7_eq_of_isLineValue`, `setEI7F_eq_of_isLineValue`).
-/

public section

open Complex MeasureTheory QED.DimReg QED.DimReg.Sector QED.ThreeLoopD
open QED.Integration.ChengWu (openSimplex)
open QED.Integration.Feynman (simplexPoint)

namespace QED.ThreeLoopE

private theorem i7LPPoly_evalU (x : Fin 6 → ℝ) :
    NPoly.eval (setESixPart i7LPPoly 3) x = i7U (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [show setESixPart i7LPPoly 3 =
    [([0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 1, 0], 1), ([0, 1, 0, 1, 0, 1], 1),
     ([0, 1, 0, 1, 1, 0], 1), ([0, 1, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1, 1], 1),
     ([1, 0, 0, 1, 0, 1], 1), ([1, 0, 1, 0, 1, 0], 1), ([1, 0, 1, 1, 0, 0], 1),
     ([1, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 1, 0], 1), ([1, 1, 0, 1, 0, 0], 1),
     ([1, 1, 1, 0, 0, 0], 1)] by decide +kernel]
  simp only [NPoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_six, i7U]
  simp
  ring

private theorem i7LPPoly_evalF (x : Fin 6 → ℝ) :
    NPoly.eval (setESixPart i7LPPoly 4) x = i7F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [show setESixPart i7LPPoly 4 =
    [([0, 0, 2, 1, 1, 0], 1), ([0, 1, 1, 1, 1, 0], 2), ([0, 1, 2, 1, 0, 0], 1),
     ([0, 2, 0, 1, 0, 1], 1), ([0, 2, 0, 1, 1, 0], 1), ([0, 2, 1, 1, 0, 0], 1),
     ([1, 0, 2, 0, 1, 0], 1), ([1, 0, 2, 1, 0, 0], 1), ([1, 1, 0, 1, 0, 1], 2),
     ([1, 1, 1, 0, 1, 0], 2), ([1, 1, 1, 1, 0, 0], 2), ([1, 1, 2, 0, 0, 0], 1),
     ([1, 2, 0, 0, 0, 1], 1), ([1, 2, 0, 0, 1, 0], 1), ([1, 2, 0, 1, 0, 0], 1),
     ([1, 2, 1, 0, 0, 0], 1), ([2, 0, 0, 0, 1, 1], 1), ([2, 0, 0, 1, 0, 1], 1),
     ([2, 0, 1, 0, 1, 0], 1), ([2, 0, 1, 1, 0, 0], 1), ([2, 1, 0, 0, 0, 1], 1),
     ([2, 1, 0, 0, 1, 0], 1), ([2, 1, 0, 1, 0, 0], 1), ([2, 1, 1, 0, 0, 0], 1)] by decide +kernel]
  simp only [NPoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_six, i7F]
  simp
  ring

private theorem i7DotInt_eq (ε : ℂ) :
    i7DotInt ε = ∫ x in openSimplex 5, (simplexPoint x i7SixLine.dot : ℂ) *
      (i7U (simplexPoint x 0) (simplexPoint x 1) (simplexPoint x 2) (simplexPoint x 3)
        (simplexPoint x 4) (simplexPoint x 5) : ℂ) ^ (-1 + 4 * ε) *
      (i7F (simplexPoint x 0) (simplexPoint x 1) (simplexPoint x 2) (simplexPoint x 3)
        (simplexPoint x 4) (simplexPoint x 5) : ℂ) ^ (-1 - 3 * ε) := by
  rw [i7DotInt, setIntegral_i4Dom_eq_openSimplex]
  congr 1
  funext x
  rw [simplexPoint_five]
  rfl

/-- **The dotted companion** `setEI7F` is the normalized continued integral of the line family of
I₇ with `D₂` squared. -/
theorem setEI7F_eq_master {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    setEI7F ε = i7SixLine.master true ε := by
  have h := i7SixLine.lp_true_eq_simplex (by decide +kernel) i7LPPoly_evalU i7LPPoly_evalF hε
  rw [← i7DotInt_eq] at h
  exact (i7SixLine.master_true_eq hε h).symm

/-- A certificate value at the dotted label of I₇ is `setEI7F`. -/
theorem setEI7F_eq_of_isLineValue {ε v : ℂ} (hε : |ε.re| < 1 / 40)
    (hv : i7SixLine.IsLineValue (i7SixLine.nu true) (4 - 2 * ε) v) :
    setEI7F ε =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 7) * v / Gamma (1 + ε) ^ 3 := by
  rw [setEI7F_eq_master hε, ← hv.normalized_eq_master hε (Or.inl rfl), ite_eq_left rfl]

/-- A certificate value at the label of I₇ is `setEMasterI7`. -/
theorem setEMasterI7_eq_of_isLineValue {ε v : ℂ} (hε : |ε.re| < 1 / 40) (h0 : ε ≠ 0)
    (hv : i7SixLine.IsLineValue (i7SixLine.nu false) (4 - 2 * ε) v) :
    setEMasterI7 ε =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 6) * v / Gamma (1 + ε) ^ 3 := by
  have h := hv.normalized_eq_master hε (Or.inr h0)
  rw [ite_eq_right Bool.false_ne_true] at h
  exact h.symm

end QED.ThreeLoopE
