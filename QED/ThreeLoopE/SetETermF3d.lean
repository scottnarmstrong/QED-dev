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
import QED.ThreeLoopE.SetETermF3dChkP
import QED.ThreeLoopE.SetETermF3dChkQ
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms of f3d as terms of `ThmR.Data`

For each forest element the letter of the data `f3d` is four times the landed subtraction
term, without its sign: `f3dP_letter`, `f3dPA_letter`, `f3dQ_letter`, `f3dQA_letter`.
-/

public section

namespace QED.ThreeLoopE.TermEq

open MvPolynomial SetEGauss SetEF3d ThmR

variable {α : Fin 8 → ℝ}

/-! ### The term `p` -/

private theorem mat_p (α : Fin 8 → ℝ) : gMat (dLineX .p) (dPad α) =
    !![α 0 + α 3, 0, 0; 0, α 1 + α 4 + α 5 + α 6 + α 7, α 5 + α 6;
      0, α 5 + α 6, α 2 + α 5 + α 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, dLineX, dPad, Fin.sum_univ_succ] <;> ring

private theorem vec_p (α : Fin 8 → ℝ) : gVec (dLineX .p) (dExtX .p) (dPad α) =
    ![α 3, 0, 0] := by
  ext i
  fin_cases i <;> simp [gVec, dLineX, dExtX, dPad, Fin.sum_univ_succ]

private theorem den_p (h : ∀ i, 0 < α i) : ∀ k ∈ [0, 1], ev (f3d.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [0, 1], f3d.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [0, 1], ∀ m ∈ f3d.p k, 0 < m.2) k hk)

private theorem atoms_p (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3dPTab,
    ev (f3d.at p.1).1 (ThmR.ext α) / ev (f3d.p (f3d.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (dLineX .p) (dExtX .p) d (dPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((dUX .p α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .p h).ne'
  simp only [f3dPTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (dLineX .p) (dPad α)).adjugate 1 1 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .p) (dPad α)).adjugate 1 2 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .p) (dPad α)).adjugate 2 2 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (dLineX .p) (dPad α)).adjugate.mulVec
        (gVec (dLineX .p) (dExtX .p) (dPad α)) 0 : ℝ))
      (den_p h 1 (by decide)) hU ?_).trans (by simp [gPt, gS, dUX])
    simp only [dUX, gU, mat_p, vec_p, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_p (h : ∀ i, 0 < α i) : (f3dP.ex.map fun e =>
    ev (f3d.p e.1) (ThmR.ext α) / ev (f3d.p e.2) (ThmR.ext α)).sum = ((dEX .p α : ℝ) : ℂ) := by
  have hU : ((dUX .p α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .p h).ne'
  have e : ev (f3d.p 5) (ThmR.ext α) / ev (f3d.p 1) (ThmR.ext α) =
      (gF (dLineX .p) (dExtX .p) (dPad α) : ℝ) / (dUX .p α : ℝ) := by
    rw [div_eq_div_iff (den_p h 1 (by decide)) hU]
    simp only [dUX, gU, gF, mat_p, vec_p, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3d.p 3) (ThmR.ext α) / ev (f3d.p 4) (ThmR.ext α) = (dDamp .p α : ℝ) := by
    simp [f3d, Data.p, ev, evM, ThmR.ext, dDamp]; ring
  simp only [f3dP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, dEX]
  push_cast; ring

/-- The leading part of the numerator along `P`. -/
private theorem top_p : dTop .p = eFor (eVal f3dPTop) := by
  rw [dTop, dNum_eq_gE]
  refine top_eq (lt8 (by norm_num) (by norm_num) (by norm_num)) (fun m hm => ?_)
    (by decide +kernel) f3d_chkP
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, dWtP] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `p` of f3d**: its letter is four times the landed subtraction term. -/
theorem f3dP_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3d.letter f3dP d α = 4 * dTerm .p d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3d.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (dNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3d.p f3dP.u) (ThmR.ext α) = ((dUX .p α : ℝ) : ℂ) := by
    simp only [dUX, gU, mat_p, Matrix.det_fin_three]
    simp [f3d, f3dP, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3d f3dP d α (x := gPt (dLineX .p) (dExtX .p) d (dPad α)) rfl
    f3d_numP (atoms_p h d) hU (exp_p h), dTerm, top_p]
  push_cast; ring

/-! ### The term `pa` -/

private theorem mat_pa (α : Fin 8 → ℝ) : gMat (dLineX .pa) (dPad α) =
    !![α 0 + α 3, 0, 0; 0, α 1 + α 4 + α 7, 0; 0, 0, α 2 + α 5 + α 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, dLineX, dPad, Fin.sum_univ_succ] <;> ring

private theorem vec_pa (α : Fin 8 → ℝ) : gVec (dLineX .pa) (dExtX .pa) (dPad α) =
    ![α 3, 0, 0] := by
  ext i
  fin_cases i <;> simp [gVec, dLineX, dExtX, dPad, Fin.sum_univ_succ]

private theorem den_pa (h : ∀ i, 0 < α i) : ∀ k ∈ [1, 11, 16], ev (f3d.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [1, 11, 16], f3d.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [1, 11, 16], ∀ m ∈ f3d.p k, 0 < m.2) k hk)

private theorem atoms_pa (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3dPATab,
    ev (f3d.at p.1).1 (ThmR.ext α) / ev (f3d.p (f3d.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (dLineX .pa) (dExtX .pa) d (dPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((dUX .pa α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .pa h).ne'
  simp only [f3dPATab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (dLineX .pa) (dPad α)).adjugate 2 2 : ℝ))
      (den_pa h 11 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .pa) (dPad α)).adjugate 1 1 : ℝ))
      (den_pa h 16 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (dLineX .pa) (dPad α)).adjugate.mulVec
        (gVec (dLineX .pa) (dExtX .pa) (dPad α)) 0 : ℝ))
      (den_pa h 1 (by decide)) hU ?_).trans (by simp [gPt, gS, dUX])
    simp only [dUX, gU, mat_pa, vec_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_pa (h : ∀ i, 0 < α i) : (f3dPA.ex.map fun e =>
    ev (f3d.p e.1) (ThmR.ext α) / ev (f3d.p e.2) (ThmR.ext α)).sum = ((dEX .pa α : ℝ) : ℂ) := by
  have hU : ((dUX .pa α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .pa h).ne'
  have e : ev (f3d.p 5) (ThmR.ext α) / ev (f3d.p 1) (ThmR.ext α) =
      (gF (dLineX .pa) (dExtX .pa) (dPad α) : ℝ) / (dUX .pa α : ℝ) := by
    rw [div_eq_div_iff (den_pa h 1 (by decide)) hU]
    simp only [dUX, gU, gF, mat_pa, vec_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3d.p 3) (ThmR.ext α) / ev (f3d.p 4) (ThmR.ext α) = (dDamp .pa α : ℝ) := by
    simp [f3d, Data.p, ev, evM, ThmR.ext, dDamp]; ring
  simp only [f3dPA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, dEX]
  push_cast; ring

/-- The leading part of the numerator for `pa`. -/
private theorem top_pa : dTop .pa = eFor (eVal f3dPATop) := by
  have h : wPart dWtA 3 f3dPTop = f3dPATop := by decide +kernel
  rw [show dTop .pa = weightedHomogeneousComponent dWtA 3 (dTop .p) from rfl, top_p, wPart_val,
    h]

/-- **The term `pa` of f3d**: its letter is four times the landed subtraction term. -/
theorem f3dPA_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3d.letter f3dPA d α = 4 * dTerm .pa d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3d.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (dNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3d.p f3dPA.u) (ThmR.ext α) = ((dUX .pa α : ℝ) : ℂ) := by
    simp only [dUX, gU, mat_pa, Matrix.det_fin_three]
    simp [f3d, f3dPA, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3d f3dPA d α (x := gPt (dLineX .pa) (dExtX .pa) d (dPad α)) rfl
    f3d_numPA (atoms_pa h d) hU (exp_pa h), dTerm, top_pa]
  push_cast; ring

/-! ### The term `q` -/

private theorem mat_q (α : Fin 8 → ℝ) : gMat (dLineX .q) (dPad α) =
    !![α 0 + α 3 + α 4 + α 5, 0, α 5; 0, α 1 + α 7, 0; α 5, 0, α 2 + α 5 + α 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, dLineX, dPad, Fin.sum_univ_succ] <;> ring

private theorem vec_q (α : Fin 8 → ℝ) : gVec (dLineX .q) (dExtX .q) (dPad α) =
    ![0, α 7, 0] := by
  ext i
  fin_cases i <;> simp [gVec, dLineX, dExtX, dPad, Fin.sum_univ_succ]

private theorem den_q (h : ∀ i, 0 < α i) : ∀ k ∈ [6, 7], ev (f3d.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [6, 7], f3d.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [6, 7], ∀ m ∈ f3d.p k, 0 < m.2) k hk)

private theorem atoms_q (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3dQTab,
    ev (f3d.at p.1).1 (ThmR.ext α) / ev (f3d.p (f3d.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (dLineX .q) (dExtX .q) d (dPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((dUX .q α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .q h).ne'
  simp only [f3dQTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (dLineX .q) (dPad α)).adjugate 0 0 : ℝ))
      (den_q h 6 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_q, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .q) (dPad α)).adjugate 0 2 : ℝ))
      (den_q h 6 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_q, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .q) (dPad α)).adjugate 2 2 : ℝ))
      (den_q h 6 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_q, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (dLineX .q) (dPad α)).adjugate.mulVec
        (gVec (dLineX .q) (dExtX .q) (dPad α)) 1 : ℝ))
      (den_q h 7 (by decide)) hU ?_).trans (by simp [gPt, gS, dUX]; rfl)
    simp only [dUX, gU, mat_q, vec_q, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_q (h : ∀ i, 0 < α i) : (f3dQ.ex.map fun e =>
    ev (f3d.p e.1) (ThmR.ext α) / ev (f3d.p e.2) (ThmR.ext α)).sum = ((dEX .q α : ℝ) : ℂ) := by
  have hU : ((dUX .q α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .q h).ne'
  have e : ev (f3d.p 10) (ThmR.ext α) / ev (f3d.p 7) (ThmR.ext α) =
      (gF (dLineX .q) (dExtX .q) (dPad α) : ℝ) / (dUX .q α : ℝ) := by
    rw [div_eq_div_iff (den_q h 7 (by decide)) hU]
    simp only [dUX, gU, gF, mat_q, vec_q, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3d.p 9) (ThmR.ext α) / ev (f3d.p 4) (ThmR.ext α) = (dDamp .q α : ℝ) := by
    simp [f3d, Data.p, ev, evM, ThmR.ext, dDamp]; ring
  simp only [f3dQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, dEX]
  push_cast; ring

/-- The leading part of the numerator along `Q`. -/
private theorem top_q : dTop .q = eFor (eVal f3dQTop) := by
  rw [dTop, dNum_eq_gE]
  refine top_eq (lt8 (by norm_num) (by norm_num) (by norm_num)) (fun m hm => ?_)
    (by decide +kernel) f3d_chkQ
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, dWtQ] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `q` of f3d**: its letter is four times the landed subtraction term. -/
theorem f3dQ_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3d.letter f3dQ d α = 4 * dTerm .q d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3d.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (dNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3d.p f3dQ.u) (ThmR.ext α) = ((dUX .q α : ℝ) : ℂ) := by
    simp only [dUX, gU, mat_q, Matrix.det_fin_three]
    simp [f3d, f3dQ, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3d f3dQ d α (x := gPt (dLineX .q) (dExtX .q) d (dPad α)) rfl
    f3d_numQ (atoms_q h d) hU (exp_q h), dTerm, top_q]
  push_cast; ring

/-! ### The term `qa` -/

private theorem mat_qa (α : Fin 8 → ℝ) : gMat (dLineX .qa) (dPad α) =
    !![α 0 + α 3 + α 4, 0, 0; 0, α 1 + α 7, 0; 0, 0, α 2 + α 5 + α 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, dLineX, dPad, Fin.sum_univ_succ] <;> ring

private theorem vec_qa (α : Fin 8 → ℝ) : gVec (dLineX .qa) (dExtX .qa) (dPad α) =
    ![0, α 7, 0] := by
  ext i
  fin_cases i <;> simp [gVec, dLineX, dExtX, dPad, Fin.sum_univ_succ]

private theorem den_qa (h : ∀ i, 0 < α i) : ∀ k ∈ [7, 11, 18], ev (f3d.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [7, 11, 18], f3d.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [7, 11, 18], ∀ m ∈ f3d.p k, 0 < m.2) k hk)

private theorem atoms_qa (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3dQATab,
    ev (f3d.at p.1).1 (ThmR.ext α) / ev (f3d.p (f3d.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (dLineX .qa) (dExtX .qa) d (dPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((dUX .qa α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .qa h).ne'
  simp only [f3dQATab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (dLineX .qa) (dPad α)).adjugate 2 2 : ℝ))
      (den_qa h 11 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_qa, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (dLineX .qa) (dPad α)).adjugate 0 0 : ℝ))
      (den_qa h 18 (by decide)) hU ?_).trans (by simp [gPt, gC, dUX])
    simp only [dUX, gU, mat_qa, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (dLineX .qa) (dPad α)).adjugate.mulVec
        (gVec (dLineX .qa) (dExtX .qa) (dPad α)) 1 : ℝ))
      (den_qa h 7 (by decide)) hU ?_).trans (by simp [gPt, gS, dUX]; rfl)
    simp only [dUX, gU, mat_qa, vec_qa, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_qa (h : ∀ i, 0 < α i) : (f3dQA.ex.map fun e =>
    ev (f3d.p e.1) (ThmR.ext α) / ev (f3d.p e.2) (ThmR.ext α)).sum = ((dEX .qa α : ℝ) : ℂ) := by
  have hU : ((dUX .qa α : ℝ) : ℂ) ≠ 0 := mod_cast (dUX_pos .qa h).ne'
  have e : ev (f3d.p 10) (ThmR.ext α) / ev (f3d.p 7) (ThmR.ext α) =
      (gF (dLineX .qa) (dExtX .qa) (dPad α) : ℝ) / (dUX .qa α : ℝ) := by
    rw [div_eq_div_iff (den_qa h 7 (by decide)) hU]
    simp only [dUX, gU, gF, mat_qa, vec_qa, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3d, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3d.p 9) (ThmR.ext α) / ev (f3d.p 4) (ThmR.ext α) = (dDamp .qa α : ℝ) := by
    simp [f3d, Data.p, ev, evM, ThmR.ext, dDamp]; ring
  simp only [f3dQA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, dEX]
  push_cast; ring

/-- The leading part of the numerator for `qa`. -/
private theorem top_qa : dTop .qa = eFor (eVal f3dQATop) := by
  have h : wPart dWtA 3 f3dQTop = f3dQATop := by decide +kernel
  rw [show dTop .qa = weightedHomogeneousComponent dWtA 3 (dTop .q) from rfl, top_q, wPart_val,
    h]

/-- **The term `qa` of f3d**: its letter is four times the landed subtraction term. -/
theorem f3dQA_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3d.letter f3dQA d α = 4 * dTerm .qa d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3d.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (dNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3d.p f3dQA.u) (ThmR.ext α) = ((dUX .qa α : ℝ) : ℂ) := by
    simp only [dUX, gU, mat_qa, Matrix.det_fin_three]
    simp [f3d, f3dQA, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3d f3dQA d α (x := gPt (dLineX .qa) (dExtX .qa) d (dPad α)) rfl
    f3d_numQA (atoms_qa h d) hU (exp_qa h), dTerm, top_qa]
  push_cast; ring

end QED.ThreeLoopE.TermEq
