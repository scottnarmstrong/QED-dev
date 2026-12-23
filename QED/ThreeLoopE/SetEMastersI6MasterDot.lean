/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6Master
public import QED.ThreeLoopE.SetEMastersPhysicalLine
import QED.ThreeLoopE.SetEMastersPhysicalDot

/-!
# I₆ and its dotted companion as certificate values

`setEI6F` is the member with `D₃` squared of the family of integrals that defines
`setEMasterI6` (`setEI6F_eq_master`). Hence a value continued along a line of labels, as in an
integration-by-parts certificate, is `setEMasterI6` at the label of `I₆` and `setEI6F` at the
dotted label (`setEMasterI6_eq_of_isLineValue`, `setEI6F_eq_of_isLineValue`).
-/

public section

open Complex MeasureTheory QED.DimReg QED.DimReg.Sector QED.ThreeLoopD
open QED.Integration.ChengWu (openSimplex)
open QED.Integration.Feynman (simplexPoint)

namespace QED.ThreeLoopE

private theorem i6LPPoly_evalU (x : Fin 6 → ℝ) :
    NPoly.eval (setESixPart i6LPPoly 3) x = i6U (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [show setESixPart i6LPPoly 3 =
    [([0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 1, 1, 0], 1), ([0, 1, 0, 0, 1, 1], 1),
     ([0, 1, 0, 1, 0, 1], 1), ([0, 1, 0, 1, 1, 0], 1), ([0, 1, 1, 0, 1, 0], 1),
     ([0, 1, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1, 1], 1), ([1, 0, 1, 0, 1, 0], 1),
     ([1, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 1, 0], 1), ([1, 1, 1, 0, 0, 0], 1)] by decide +kernel]
  simp only [NPoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_six, i6U]
  simp
  ring

private theorem i6LPPoly_evalF (x : Fin 6 → ℝ) :
    NPoly.eval (setESixPart i6LPPoly 4) x = i6F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [show setESixPart i6LPPoly 4 =
    [([0, 0, 2, 1, 1, 0], 1), ([0, 1, 1, 1, 1, 0], 2), ([0, 1, 2, 0, 1, 0], 1),
     ([0, 1, 2, 1, 0, 0], 1), ([0, 2, 0, 0, 1, 1], 1), ([0, 2, 0, 1, 0, 1], 1),
     ([0, 2, 0, 1, 1, 0], 1), ([0, 2, 1, 0, 1, 0], 1), ([0, 2, 1, 1, 0, 0], 1),
     ([1, 0, 2, 0, 1, 0], 1), ([1, 1, 0, 0, 1, 1], 2), ([1, 1, 1, 0, 1, 0], 2),
     ([1, 1, 2, 0, 0, 0], 1), ([1, 2, 0, 0, 0, 1], 1), ([1, 2, 0, 0, 1, 0], 1),
     ([1, 2, 1, 0, 0, 0], 1), ([2, 0, 0, 0, 1, 1], 1), ([2, 0, 1, 0, 1, 0], 1),
     ([2, 1, 0, 0, 0, 1], 1), ([2, 1, 0, 0, 1, 0], 1), ([2, 1, 1, 0, 0, 0], 1)] by decide +kernel]
  simp only [NPoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_six, i6F]
  simp
  ring

private theorem i6DotInt_eq (ε : ℂ) :
    i6DotInt ε = ∫ x in openSimplex 5, (simplexPoint x i6SixLine.dot : ℂ) *
      (i6U (simplexPoint x 0) (simplexPoint x 1) (simplexPoint x 2) (simplexPoint x 3)
        (simplexPoint x 4) (simplexPoint x 5) : ℂ) ^ (-1 + 4 * ε) *
      (i6F (simplexPoint x 0) (simplexPoint x 1) (simplexPoint x 2) (simplexPoint x 3)
        (simplexPoint x 4) (simplexPoint x 5) : ℂ) ^ (-1 - 3 * ε) := by
  rw [i6DotInt, setIntegral_i4Dom_eq_openSimplex]
  congr 1
  funext x
  rw [simplexPoint_five]
  rfl

/-- **The dotted companion** `setEI6F` is the normalized continued integral of the line family of
I₆ with `D₃` squared. -/
theorem setEI6F_eq_master {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    setEI6F ε = i6SixLine.master true ε := by
  have h := i6SixLine.lp_true_eq_simplex (by decide +kernel) i6LPPoly_evalU i6LPPoly_evalF hε
  rw [← i6DotInt_eq] at h
  exact (i6SixLine.master_true_eq hε h).symm

/-- A certificate value at the dotted label of I₆ is `setEI6F`. -/
theorem setEI6F_eq_of_isLineValue {ε v : ℂ} (hε : |ε.re| < 1 / 40)
    (hv : i6SixLine.IsLineValue (i6SixLine.nu true) (4 - 2 * ε) v) :
    setEI6F ε =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 7) * v / Gamma (1 + ε) ^ 3 := by
  rw [setEI6F_eq_master hε, ← hv.normalized_eq_master hε (Or.inl rfl), ite_eq_left rfl]

/-- A certificate value at the label of I₆ is `setEMasterI6`. -/
theorem setEMasterI6_eq_of_isLineValue {ε v : ℂ} (hε : |ε.re| < 1 / 40) (h0 : ε ≠ 0)
    (hv : i6SixLine.IsLineValue (i6SixLine.nu false) (4 - 2 * ε) v) :
    setEMasterI6 ε =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 6) * v / Gamma (1 + ε) ^ 3 := by
  have h := hv.normalized_eq_master hε (Or.inr h0)
  rw [ite_eq_right Bool.false_ne_true] at h
  exact h.symm

end QED.ThreeLoopE
