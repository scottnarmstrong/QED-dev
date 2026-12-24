/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hSharpDefs
public import QED.ThreeLoopE.SetEF3hRepair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First facts on the sharp density of f3h

* `fhBare_eq`: for positive parameters and every complex `d`, `fhBare` is the parametric integrand
  of the labels `fhLabels`, each lifted to the powers `fhNu` by insertions `-∂ᵢ`.
* `fhBare_shape`: its power and its exponent are those of the block variables, `fhU` and `fhE` at
  `b = α₃ + δ₁ + δ₂`.
* `fhSoft_eq`: the terms `AD` and `CAD` of the soft row cancel exactly.
* `fhTabN_four`, `fhG_four`, `fhNumD_four`: at `d = 4` the table `fhTabN` is the numerator `f3hNum`
  of `SetEF3hRepairData`, and the term `D` without its exponentials is `f3hD`.

The equality of `fhTabN` with the numerator `fhNum` of `fhBare` is not proved here.
-/

public section

namespace QED.ThreeLoopE.SetEF3h

open MvPolynomial QED.Algebra.IBPCert SetEGauss

variable {α : Fin 6 → ℝ}

/-! ### The unsubtracted term -/

theorem fhDel_nonneg (h : ∀ i, 0 < α i) (s t : Bool) : 0 ≤ fhDel s t α := by
  have := h 1; have := h 2; have := h 4; have := h 5
  unfold fhDel
  cases s <;> cases t <;> simp <;> positivity

theorem fhU_pos (h : ∀ i, 0 < α i) {b : ℝ} (hb : 0 < b) : 0 < fhU b α := by
  have := h 0; have := h 1; have := h 2; have := h 4; have := h 5
  unfold fhU; positivity

/-- The first Symanzik polynomial of f3h in block variables. -/
theorem gU_fh (h : ∀ i, 0 < α i) :
    gU fhLine (fhPad α) = fhU (α 3 + fhDel true true α) α := by
  have h1 : α 1 + α 4 ≠ 0 := (add_pos (h 1) (h 4)).ne'
  have h2 : α 2 + α 5 ≠ 0 := (add_pos (h 2) (h 5)).ne'
  simp [gU, gMat, fhLine, fhPad, fhU, fhDel, Matrix.det_fin_three, Fin.sum_univ_succ]
  field_simp
  ring

theorem gU_fh_pos (h : ∀ i, 0 < α i) : 0 < gU fhLine (fhPad α) := by
  rw [gU_fh h]
  exact fhU_pos h (add_pos_of_pos_of_nonneg (h 3) (fhDel_nonneg h _ _))

/-- The second Symanzik polynomial of f3h in block variables. -/
theorem gF_fh (h : ∀ i, 0 < α i) : gF fhLine fhExt (fhPad α) / gU fhLine (fhPad α) =
    fhE true true (α 3 + fhDel true true α) α := by
  have h1 : α 1 + α 4 ≠ 0 := (add_pos (h 1) (h 4)).ne'
  have h2 : α 2 + α 5 ≠ 0 := (add_pos (h 2) (h 5)).ne'
  have h3 : α 0 + (α 3 + (α 1 * α 4 / (α 1 + α 4) + α 2 * α 5 / (α 2 + α 5))) ≠ 0 := by
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    positivity
  rw [gU_fh h, div_eq_iff (fhU_pos h (add_pos_of_pos_of_nonneg (h 3) (fhDel_nonneg h _ _))).ne']
  simp only [fhE, fhU, fhDel, ite_true]
  have e : gF fhLine fhExt (fhPad α) = (α 1 + α 4) * (α 2 + α 5) *
      (α 3 + (α 1 * α 4 / (α 1 + α 4) + α 2 * α 5 / (α 2 + α 5))) ^ 2 +
      (α 4 ^ 2 * (α 2 + α 5) + α 5 ^ 2 * (α 1 + α 4)) *
        (α 0 + (α 3 + (α 1 * α 4 / (α 1 + α 4) + α 2 * α 5 / (α 2 + α 5)))) := by
    simp [gF, gVec, gMat, fhLine, fhExt, fhPad, Matrix.adjugate_fin_three, Fin.sum_univ_succ,
      Matrix.mulVec, dotProduct]
    field_simp
    ring
  rw [e]
  generalize α 3 + (α 1 * α 4 / (α 1 + α 4) + α 2 * α 5 / (α 2 + α 5)) = b at h3 ⊢
  field_simp
  ring

/-- **The Gaussian mean of the lifted numerator of f3h**, as a sum over the labels `t`:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of `Dᵢ` is `-∂ᵢ`. -/
@[expose] noncomputable def fhLiftNum (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  (fhLabels.map fun t => Poly.eval d t.2 * (fhLiftSign t.1 : ℂ) *
    (gInsPow (gPow fhNuL t.1) (gGauss fhLine fhExt d) (fhPad α) /
      gGauss fhLine fhExt d (fhPad α))).sum

/-- **`fhNum` is the Gaussian mean of the lifted labels, for every complex `d`.** -/
theorem fhLiftNum_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    fhLiftNum d α = aeval (gPt fhLine fhExt d (fhPad α)) fhNum :=
  gLift_eq d (gU_fh_pos h) fhLiftSign (gPow fhNuL) fhLabels

/-- **`fhBare` is the parametric integrand of the labels.** -/
theorem fhBare_eq (d : ℂ) (h : ∀ i, 0 < α i) : fhBare d α =
    (∏ i, (α i : ℂ) ^ (fhNu i - 1)) * gGauss fhLine fhExt d (fhPad α) * fhLiftNum d α := by
  rw [fhLiftNum_eq d h, fhBare, fhPre]

/-- The power and the exponent of `fhBare` in block variables. -/
theorem fhBare_shape (d : ℂ) (h : ∀ i, 0 < α i) : fhBare d α =
    fhPre α * (fhU (α 3 + fhDel true true α) α : ℂ) ^ (-d / 2) *
      ((Real.exp (-fhE true true (α 3 + fhDel true true α) α) : ℂ) *
        aeval (gPt fhLine fhExt d (fhPad α)) fhNum) := by
  rw [fhBare, gGauss, gF_fh h, gU_fh h]; ring

/-! ### The soft row -/

/-- `T_C` does not change the soft row term. -/
theorem fhTermCAD_eq (d : ℂ) (α : Fin 6 → ℝ) : fhTermCAD d α = fhTermAD d α := by
  simp [fhTermCAD, fhTermAD, fhNumAD, fhMomC]

/-- **The pair of the soft row cancels**: only `D` and `CD` remain. -/
theorem fhSoft_eq (d : ℂ) (α : Fin 6 → ℝ) : fhSoft d α = -fhTermD d α + fhTermCD d α := by
  rw [fhSoft, fhTermCAD_eq]; ring

/-! ### The numerator at `d = 4` -/

section Four

open F3hRepair

/-- The value of a table at `d = 4` as a polynomial in `D₀`, `D₃`. -/
private noncomputable def ev4 (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ) (l : LinComb) : ℝ :=
  fhEv 4 ⟨w₁, x₁, w₂, x₂⟩ (fun i j => D₀ ^ i * D₃ ^ j) l

variable (D₀ D₃ w₁ x₁ w₂ x₂ : ℝ)

private theorem ev4_01 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN01 =
    f3hC01 w₁ x₁ w₂ x₂ * (D₀ ^ 0 * D₃ ^ 1) := by
  simp [ev4, fhEv, fhTabN01, LinComb.eval, Poly.eval, fhMon, f3hC01]; ring

private theorem ev4_02 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN02 =
    f3hC02 w₁ x₁ w₂ x₂ * (D₀ ^ 0 * D₃ ^ 2) := by
  simp [ev4, fhEv, fhTabN02, LinComb.eval, Poly.eval, fhMon, f3hC02]; ring

private theorem ev4_10 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN10 =
    f3hC10 w₁ x₁ w₂ x₂ * (D₀ ^ 1 * D₃ ^ 0) := by
  simp [ev4, fhEv, fhTabN10, LinComb.eval, Poly.eval, fhMon, f3hC10]; ring

private theorem ev4_03 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN03 =
    f3hC03 w₁ x₁ w₂ x₂ * (D₀ ^ 0 * D₃ ^ 3) := by
  simp [ev4, fhEv, fhTabN03, LinComb.eval, Poly.eval, fhMon, f3hC03]; ring

private theorem ev4_11 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN11 =
    f3hC11 w₁ x₁ w₂ x₂ * (D₀ ^ 1 * D₃ ^ 1) := by
  simp [ev4, fhEv, fhTabN11, LinComb.eval, Poly.eval, fhMon, f3hC11]; ring

private theorem ev4_04 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN04 =
    f3hC04 w₁ x₁ w₂ x₂ * (D₀ ^ 0 * D₃ ^ 4) := by
  simp [ev4, fhEv, fhTabN04, LinComb.eval, Poly.eval, fhMon, f3hC04]; ring

private theorem ev4_12 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN12 =
    f3hC12 w₁ x₁ w₂ x₂ * (D₀ ^ 1 * D₃ ^ 2) := by
  simp [ev4, fhEv, fhTabN12, LinComb.eval, Poly.eval, fhMon, f3hC12]; ring

private theorem ev4_20 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN20 =
    f3hC20 w₁ x₁ w₂ x₂ * (D₀ ^ 2 * D₃ ^ 0) := by
  simp [ev4, fhEv, fhTabN20, LinComb.eval, Poly.eval, fhMon, f3hC20]; ring

private theorem ev4_05 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN05 =
    f3hC05 w₁ x₁ w₂ x₂ * (D₀ ^ 0 * D₃ ^ 5) := by
  simp [ev4, fhEv, fhTabN05, LinComb.eval, Poly.eval, fhMon, f3hC05]; ring

private theorem ev4_13 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN13 =
    f3hC13 w₁ x₁ w₂ x₂ * (D₀ ^ 1 * D₃ ^ 3) := by
  simp [ev4, fhEv, fhTabN13, LinComb.eval, Poly.eval, fhMon, f3hC13]; ring

private theorem ev4_21 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN21 =
    f3hC21 w₁ x₁ w₂ x₂ * (D₀ ^ 2 * D₃ ^ 1) := by
  simp [ev4, fhEv, fhTabN21, LinComb.eval, Poly.eval, fhMon, f3hC21]; ring

private theorem ev4_06 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN06 =
    f3hC06 w₁ x₁ w₂ x₂ * (D₀ ^ 0 * D₃ ^ 6) := by
  simp [ev4, fhEv, fhTabN06, LinComb.eval, Poly.eval, fhMon, f3hC06]; ring

private theorem ev4_14 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN14 =
    f3hC14 w₁ x₁ w₂ x₂ * (D₀ ^ 1 * D₃ ^ 4) := by
  simp [ev4, fhEv, fhTabN14, LinComb.eval, Poly.eval, fhMon, f3hC14]; ring

private theorem ev4_22 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN22 =
    f3hC22 w₁ x₁ w₂ x₂ * (D₀ ^ 2 * D₃ ^ 2) := by
  simp [ev4, fhEv, fhTabN22, LinComb.eval, Poly.eval, fhMon, f3hC22]; ring

private theorem ev4_15 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN15 =
    f3hC15 w₁ x₁ w₂ x₂ * (D₀ ^ 1 * D₃ ^ 5) := by
  simp [ev4, fhEv, fhTabN15, LinComb.eval, Poly.eval, fhMon, f3hC15]; ring

private theorem ev4_23 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN23 =
    f3hC23 w₁ x₁ w₂ x₂ * (D₀ ^ 2 * D₃ ^ 3) := by
  simp [ev4, fhEv, fhTabN23, LinComb.eval, Poly.eval, fhMon, f3hC23]; ring

private theorem ev4_24 : 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN24 =
    f3hC24 w₁ x₁ w₂ x₂ * (D₀ ^ 2 * D₃ ^ 4) := by
  simp [ev4, fhEv, fhTabN24, LinComb.eval, Poly.eval, fhMon, f3hC24]; ring

private theorem ev4_append (l l' : LinComb) : ev4 D₀ D₃ w₁ x₁ w₂ x₂ (l ++ l') =
    ev4 D₀ D₃ w₁ x₁ w₂ x₂ l + ev4 D₀ D₃ w₁ x₁ w₂ x₂ l' := by
  simp only [ev4, fhEv]
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.cons_append, LinComb.eval_cons, ih]; ring

/-- **At `d = 4` the table is the numerator of `SetEF3hRepairData`.** The factor two is `d - 2`. -/
theorem fhTabN_four : 2 * fhEv 4 ⟨w₁, x₁, w₂, x₂⟩ (fun i j => D₀ ^ i * D₃ ^ j) fhTabN =
    f3hNum D₀ D₃ w₁ x₁ w₂ x₂ := by
  change 2 * ev4 D₀ D₃ w₁ x₁ w₂ x₂ fhTabN = _
  simp only [fhTabN, ev4_append, mul_add, ev4_01, ev4_02, ev4_10, ev4_03, ev4_11, ev4_04, ev4_12,
    ev4_20, ev4_05, ev4_13, ev4_21, ev4_06, ev4_14, ev4_22, ev4_15, ev4_23, ev4_24]
  simp only [f3hNum, f3hTwo, f3hHigh, f3hHighA, f3hHighB, f3hHighC]
  ring

/-- **At `d = 4`, without the two exponentials, the hard factor of `D` is that of `f3hD`.** -/
theorem fhG_four (w x : ℝ) : 2 * (fhG true 4 w x + fhG false 4 w x) = f3hPhi x := by
  simp only [fhG, f3hPhi, ite_true, Bool.false_eq_true, ite_false]; ring

/-- At `d = 4`, without the exponentials, the term `D` is `f3hD`. -/
theorem fhNumD_four : 2 * (fhNumD true 4 ⟨w₁, x₁, w₂, x₂⟩ (fun i j => D₀ ^ i * D₃ ^ j) +
    fhNumD false 4 ⟨w₁, x₁, w₂, x₂⟩ (fun i j => D₀ ^ i * D₃ ^ j)) = f3hD D₃ w₁ x₁ x₂ := by
  simp only [fhNumD, f3hD, ← fhG_four w₂ x₂, fhOs, f3hM]; ring

end Four

end QED.ThreeLoopE.SetEF3h
