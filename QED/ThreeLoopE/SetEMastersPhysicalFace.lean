/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalCert
public import QED.ThreeLoopE.SetEMastersPhysicalValues

/-!
# The six-line certificate values from integer labels

Hypotheses `hF`, `h6` of `setEPhysicalMasters_I6Rel_of_f3c` and `hF`, `h7` of
`setEPhysicalMasters_I7Rel_of_f3c` ask that a value of the family `f3c` be a line value of the
six-line data `i6SixLine`, `i7SixLine`. This file states them in the form in which a continued value
function on a face is constructed (compare `QED.DimReg.ThreeLoop.exists_mellinActiveLine_val8`):
integer powers, the polynomial of the face, and a direction `(w, h)`.

* `SetESixLine.eventually_integrableOn_line` is the convergence of the face integrals for `re λ`
  large in the direction `(M.w, M.h)`, for arbitrary real powers and dimension.
* `SetESixLine.isLineValue_of_lp` turns an `IsLPLineValue` at the integer label
  `SetESixLine.label` into a line value of the six-line data.
* `f3cIsLineValue_I6`, `f3cIsLineValue_dotI6`, `f3cIsLineValue_I7`, `f3cIsLineValue_dotI7` are the
  four hypotheses, from the value on the face polynomial `U + F` in explicit form.

The directions are `w = (1, 2, 1, 1, 1, 1)`, `h = 2` for `I₆` on `D₁ D₃ D₅ D₆ D₇ D₈`, and
`w = (2, 1, 1, 1, 1, 1)`, `h = 2` for `I₇` on `D₂ D₄ D₅ D₆ D₇ D₈`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe)

namespace QED.ThreeLoopE

namespace SetESixLine

variable (M : SetESixLine)

/-- The integer powers of the lines: `1`, or `2` on the squared line. -/
def label (dotted : Bool) (i : Fin 6) : ℤ := if dotted && i == M.dot then 2 else 1

theorem label_cast (dotted : Bool) (i : Fin 6) : (M.label dotted i : ℂ) = M.nu dotted i := by
  unfold label nu
  split_ifs <;> norm_num

/-- **Convergence on the face.** The integrals of the six-line polynomial converge for `re λ` large
in the direction `(w, h)`, for all real powers and dimensions. -/
theorem eventually_integrableOn_line (c : Fin 6 → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (M.w i : ℝ) * l.re - 1)) *
        M.G.eval x ^ (-(s + (M.h : ℝ) * l.re))) (posOrthant 6) := by
  have hm : Measurable (fun x : Fin 6 → ℝ => M.G.eval x) := (continuous_npolyEval _).measurable
  filter_upwards [M.eventually_lpConvergent_line (fun i => (c i : ℂ)) (2 * (s : ℂ))] with l hl
  rw [lpConvergent_iff_re hm fun _ hx => M.eval_pos hx] at hl
  simp only [SetESixLine.lineNu, add_re, mul_re, natCast_re, natCast_im, ofReal_re, zero_mul,
    sub_zero, lineD, re_ofNat, im_ofNat] at hl
  convert hl using 4
  norm_num
  ring

/-- A line value at the integer label is a line value of the six-line data. -/
theorem isLineValue_of_lp {dotted : Bool} {d v : ℂ}
    (hv : IsLPLineValue (fun x => M.G.eval x) M.w M.h (M.label dotted) d v) :
    M.IsLineValue (M.nu dotted) d v := by
  obtain ⟨J, hM, hC, h0, hF⟩ := hv
  refine ⟨J, hM, hC, h0, ?_⟩
  filter_upwards [hF] with l hl
  rw [hl]
  congr 1
  funext i
  simp only [LineCont.lineNu, SetESixLine.lineNu, label_cast]

end SetESixLine

/-- The Lee–Pomeransky polynomial `U + F` of `I₆`. -/
def i6FacePoly (x : Fin 6 → ℝ) : ℝ :=
  i6U (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + i6F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

/-- The Lee–Pomeransky polynomial `U + F` of `I₇`. -/
def i7FacePoly (x : Fin 6 → ℝ) : ℝ :=
  i7U (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + i7F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem i6FacePoly_pos (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) : 0 < i6FacePoly x := by
  rw [i6FacePoly, ← i6LPPoly_eval]
  exact i6SixLine.eval_pos hx

theorem i7FacePoly_pos (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) : 0 < i7FacePoly x := by
  rw [i7FacePoly, ← i7LPPoly_eval]
  exact i7SixLine.eval_pos hx

/-- Convergence on the face of `I₆`. -/
theorem i6Face_converges (c : Fin 6 → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (i6LPWeight i : ℝ) * l.re - 1)) *
        i6FacePoly x ^ (-(s + (2 : ℕ) * l.re))) (posOrthant 6) := by
  simp only [i6FacePoly, ← i6LPPoly_eval]
  exact i6SixLine.eventually_integrableOn_line c s

/-- Convergence on the face of `I₇`. -/
theorem i7Face_converges (c : Fin 6 → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (i7LPWeight i : ℝ) * l.re - 1)) *
        i7FacePoly x ^ (-(s + (2 : ℕ) * l.re))) (posOrthant 6) := by
  simp only [i7FacePoly, ← i7LPPoly_eval]
  exact i7SixLine.eventually_integrableOn_line c s

variable {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {ε v : ℂ}

/-- Hypothesis `h6` of `setEPhysicalMasters_I6Rel_of_f3c` at `ε`. -/
theorem f3cIsLineValue_I6
    (hv : IsLPLineValue i6FacePoly i6LPWeight 2 (fun _ => 1) (4 - 2 * ε) v)
    (he : (-1) ^ f3cLRI6.sum * I (toVec f3c.nProp f3cLRI6) (4 - 2 * ε) =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 6) * v) :
    F3cIsLineValue i6SixLine false I f3cLRI6 ε := by
  have hP : i6FacePoly = fun x => i6SixLine.G.eval x := funext fun x => (i6LPPoly_eval x).symm
  have hl : i6SixLine.label false = fun _ => 1 := by decide +kernel
  refine ⟨v, i6SixLine.isLineValue_of_lp ?_, by rw [he, ite_eq_right Bool.false_ne_true]⟩
  rw [hl, ← hP]
  exact hv

/-- Hypothesis `hF` of `setEPhysicalMasters_I6Rel_of_f3c` at `ε`. -/
theorem f3cIsLineValue_dotI6
    (hv : IsLPLineValue i6FacePoly i6LPWeight 2 ![1, 2, 1, 1, 1, 1] (4 - 2 * ε) v)
    (he : (-1) ^ f3cDotI6.sum * I (toVec f3c.nProp f3cDotI6) (4 - 2 * ε) =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 7) * v) :
    F3cIsLineValue i6SixLine true I f3cDotI6 ε := by
  have hP : i6FacePoly = fun x => i6SixLine.G.eval x := funext fun x => (i6LPPoly_eval x).symm
  have hl : i6SixLine.label true = ![1, 2, 1, 1, 1, 1] := by decide +kernel
  refine ⟨v, i6SixLine.isLineValue_of_lp ?_, by rw [he, ite_eq_left rfl]⟩
  rw [hl, ← hP]
  exact hv

/-- Hypothesis `h7` of `setEPhysicalMasters_I7Rel_of_f3c` at `ε`. -/
theorem f3cIsLineValue_I7
    (hv : IsLPLineValue i7FacePoly i7LPWeight 2 (fun _ => 1) (4 - 2 * ε) v)
    (he : (-1) ^ f3cLRI7.sum * I (toVec f3c.nProp f3cLRI7) (4 - 2 * ε) =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 6) * v) :
    F3cIsLineValue i7SixLine false I f3cLRI7 ε := by
  have hP : i7FacePoly = fun x => i7SixLine.G.eval x := funext fun x => (i7LPPoly_eval x).symm
  have hl : i7SixLine.label false = fun _ => 1 := by decide +kernel
  refine ⟨v, i7SixLine.isLineValue_of_lp ?_, by rw [he, ite_eq_right Bool.false_ne_true]⟩
  rw [hl, ← hP]
  exact hv

/-- Hypothesis `hF` of `setEPhysicalMasters_I7Rel_of_f3c` at `ε`. -/
theorem f3cIsLineValue_dotI7
    (hv : IsLPLineValue i7FacePoly i7LPWeight 2 ![2, 1, 1, 1, 1, 1] (4 - 2 * ε) v)
    (he : (-1) ^ f3cDotI7.sum * I (toVec f3c.nProp f3cDotI7) (4 - 2 * ε) =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 7) * v) :
    F3cIsLineValue i7SixLine true I f3cDotI7 ε := by
  have hP : i7FacePoly = fun x => i7SixLine.G.eval x := funext fun x => (i7LPPoly_eval x).symm
  have hl : i7SixLine.label true = ![2, 1, 1, 1, 1, 1] := by decide +kernel
  refine ⟨v, i7SixLine.isLineValue_of_lp ?_, by rw [he, ite_eq_left rfl]⟩
  rw [hl, ← hP]
  exact hv

end QED.ThreeLoopE
