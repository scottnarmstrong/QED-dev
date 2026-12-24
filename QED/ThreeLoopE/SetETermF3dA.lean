/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETermF3dData
public import QED.ThreeLoopE.SetEF3dDefs
import QED.ThreeLoopE.SetEF3dTerm
import QED.ThreeLoopE.SetEF3dFacts
import QED.ThreeLoopE.SetETermF3dChkA
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms of f3d as terms of `ThmR.Data`

For each forest element the letter of the data `f3d` is four times the landed subtraction
term, without its sign: `f3dA_letter`.
-/

public section

namespace QED.ThreeLoopE.TermEq

open MvPolynomial SetEGauss SetEF3d ThmR

variable {α : Fin 8 → ℝ}

/-! ### The term `a` -/

private theorem mat_a (α : Fin 8 → ℝ) : gMat (dLineX .a) (dPad α) =
    !![α 0 + α 3 + α 4, α 4, 0; α 4, α 1 + α 4 + α 7, 0; 0, 0, α 2 + α 5 + α 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, dLineX, dPad, Fin.sum_univ_succ] <;> ring

private theorem vec_a (α : Fin 8 → ℝ) : gVec (dLineX .a) (dExtX .a) (dPad α) =
    ![α 3 + α 4, α 4 + α 7, 0] := by
  ext i
  fin_cases i <;> simp [gVec, dLineX, dExtX, dPad, Fin.sum_univ_succ]

private theorem den_a (h : ∀ i, 0 < α i) : ∀ k ∈ [11, 12], ev (f3d.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [11, 12], f3d.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [11, 12], ∀ m ∈ f3d.p k, 0 < m.2) k hk)

private theorem atoms_a (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3dATab,
    ev (f3d.at p.1).1 (ThmR.ext α) / ev (f3d.p (f3d.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (dLineX .a) (dExtX .a) d (dPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((dUX .a α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .a h).ne'
  simp only [f3dATab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (dLineX .a) (dPad α)).adjugate 2 2 : ℝ))
      (den_a h 11 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (dLineX .a) (dPad α)).adjugate.mulVec
        (gVec (dLineX .a) (dExtX .a) (dPad α)) 0 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gS, dUX])
    simp only [dUX, gU, mat_a, vec_a, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (dLineX .a) (dPad α)).adjugate.mulVec
        (gVec (dLineX .a) (dExtX .a) (dPad α)) 1 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gS, dUX]; rfl)
    simp only [dUX, gU, mat_a, vec_a, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .a) (dPad α)).adjugate 0 0 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .a) (dPad α)).adjugate 0 1 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .a) (dPad α)).adjugate 1 1 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_a (h : ∀ i, 0 < α i) : (f3dA.ex.map fun e =>
    ev (f3d.p e.1) (ThmR.ext α) / ev (f3d.p e.2) (ThmR.ext α)).sum = ((dEX .a α : ℝ) : ℂ) := by
  have hU : ((dUX .a α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .a h).ne'
  have e : ev (f3d.p 15) (ThmR.ext α) / ev (f3d.p 12) (ThmR.ext α) =
      (gF (dLineX .a) (dExtX .a) (dPad α) : ℝ) / (dUX .a α : ℝ) := by
    rw [div_eq_div_iff (den_a h 12 (by decide)) hU]
    simp only [dUX, gU, gF, mat_a, vec_a, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3d.p 14) (ThmR.ext α) / ev (f3d.p 4) (ThmR.ext α) = (dDamp .a α : ℝ) := by
    simp [f3d, Data.p, ev, evM, ThmR.ext, dDamp]
  simp only [f3dA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, dEX]
  push_cast; ring

/-- The leading part of the numerator along `A`. -/
private theorem top_a : dTop .a = eFor (eVal f3dATop) := by
  rw [dTop, dNum_eq_gE]
  refine tops_eq (J := 6) (G := f3dAGrp)
    (lt8 (a := 0) (b := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num))
    (fun m hm => ?_) (by decide +kernel) rfl (by decide +kernel) (by
      simp only [f3dAGrp, List.forall_mem_cons]
      exact ⟨f3d_chkA0, f3d_chkA1, f3d_chkA2, fun _ h => by cases h⟩)
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, dWtA] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `a` of f3d**: its letter is four times the landed subtraction term. -/
theorem f3dA_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3d.letter f3dA d α = 4 * dTerm .a d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3d.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (dNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3d.p f3dA.u) (ThmR.ext α) = ((dUX .a α : ℝ) : ℂ) := by
    simp only [dUX, gU, mat_a, Matrix.det_fin_three]
    simp [f3d, f3dA, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3d f3dA d α (x := gPt (dLineX .a) (dExtX .a) d (dPad α)) rfl
    f3d_numA (atoms_a h d) hU (exp_a h), dTerm, top_a]
  push_cast; ring

end QED.ThreeLoopE.TermEq
