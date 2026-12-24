/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETermF3aData
public import QED.ThreeLoopE.SetEF3aSharpDefs
import QED.ThreeLoopE.SetEF3aDom
import QED.ThreeLoopE.SetEF3aFacts
import QED.ThreeLoopE.SetETermF3aChkP
import QED.ThreeLoopE.SetETermF3aChkQ
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms of f3a as terms of `ThmR.Data`

For each forest element the letter of the data `f3a` is four times the landed subtraction
term, without its sign: `f3aP_letter`, `f3aPA_letter`, `f3aQ_letter`, `f3aQB_letter`.
-/

public section

namespace QED.ThreeLoopE.TermEq

open MvPolynomial SetEGauss SetEF3a ThmR

variable {α : Fin 8 → ℝ}

/-! ### The term `p` -/

private theorem mat_p (α : Fin 8 → ℝ) : gMat (aLineX .p) (aPad α) =
    !![α 0 + α 3, 0, 0; 0, α 1 + α 4 + α 5 + α 6, α 6; 0, α 6, α 2 + α 6 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_p (α : Fin 8 → ℝ) : gVec (aLineX .p) (aExtX .p) (aPad α) =
    ![α 3, 0, 0] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_p (h : ∀ i, 0 < α i) : ∀ k ∈ [0, 1], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [0, 1], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [0, 1], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_p (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aPTab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .p) (aExtX .p) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .p α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .p h).ne'
  simp only [f3aPTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .p) (aPad α)).adjugate 1 1 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .p) (aPad α)).adjugate 1 2 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .p) (aPad α)).adjugate 2 2 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .p) (aPad α)).adjugate.mulVec
        (gVec (aLineX .p) (aExtX .p) (aPad α)) 0 : ℝ))
      (den_p h 1 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_p, vec_p, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_p (h : ∀ i, 0 < α i) : (f3aP.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .p α : ℝ) : ℂ) := by
  have hU : ((aUX .p α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .p h).ne'
  have e : ev (f3a.p 5) (ThmR.ext α) / ev (f3a.p 1) (ThmR.ext α) =
      (gF (aLineX .p) (aExtX .p) (aPad α) : ℝ) / (aUX .p α : ℝ) := by
    rw [div_eq_div_iff (den_p h 1 (by decide)) hU]
    simp only [aUX, gU, gF, mat_p, vec_p, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 3) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .p α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]; ring
  simp only [f3aP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator along `P`. -/
private theorem top_p : aTop .p = eFor (eVal f3aPTop) := by
  rw [aTop, aNum_eq_gE]
  refine top_eq (lt8 (by norm_num) (by norm_num) (by norm_num)) (fun m hm => ?_)
    (by decide +kernel) f3a_chkP
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, aWtP] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `p` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aP_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aP d α = 4 * aTerm .p d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aP.u) (ThmR.ext α) = ((aUX .p α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_p, Matrix.det_fin_three]
    simp [f3a, f3aP, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aP d α (x := gPt (aLineX .p) (aExtX .p) d (aPad α)) rfl
    f3a_numP (atoms_p h d) hU (exp_p h), aTerm, top_p]
  push_cast; ring

/-! ### The term `pa` -/

private theorem mat_pa (α : Fin 8 → ℝ) : gMat (aLineX .pa) (aPad α) =
    !![α 0 + α 3, 0, 0; 0, α 1 + α 4 + α 5, 0; 0, 0, α 2 + α 6 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_pa (α : Fin 8 → ℝ) : gVec (aLineX .pa) (aExtX .pa) (aPad α) =
    ![α 3, 0, 0] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_pa (h : ∀ i, 0 < α i) : ∀ k ∈ [1, 11, 25], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [1, 11, 25], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [1, 11, 25], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_pa (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aPATab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .pa) (aExtX .pa) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .pa α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .pa h).ne'
  simp only [f3aPATab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .pa) (aPad α)).adjugate 2 2 : ℝ))
      (den_pa h 11 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .pa) (aPad α)).adjugate 1 1 : ℝ))
      (den_pa h 25 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .pa) (aPad α)).adjugate.mulVec
        (gVec (aLineX .pa) (aExtX .pa) (aPad α)) 0 : ℝ))
      (den_pa h 1 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_pa, vec_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_pa (h : ∀ i, 0 < α i) : (f3aPA.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .pa α : ℝ) : ℂ) := by
  have hU : ((aUX .pa α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .pa h).ne'
  have e : ev (f3a.p 5) (ThmR.ext α) / ev (f3a.p 1) (ThmR.ext α) =
      (gF (aLineX .pa) (aExtX .pa) (aPad α) : ℝ) / (aUX .pa α : ℝ) := by
    rw [div_eq_div_iff (den_pa h 1 (by decide)) hU]
    simp only [aUX, gU, gF, mat_pa, vec_pa, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 3) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .pa α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]; ring
  simp only [f3aPA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator for `pa`. -/
private theorem top_pa : aTop .pa = eFor (eVal f3aPATop) := by
  have h : wPart aWtA 3 f3aPTop = f3aPATop := by decide +kernel
  rw [show aTop .pa = weightedHomogeneousComponent aWtA 3 (aTop .p) from rfl, top_p, wPart_val,
    h]

/-- **The term `pa` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aPA_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aPA d α = 4 * aTerm .pa d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aPA.u) (ThmR.ext α) = ((aUX .pa α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_pa, Matrix.det_fin_three]
    simp [f3a, f3aPA, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aPA d α (x := gPt (aLineX .pa) (aExtX .pa) d (aPad α)) rfl
    f3a_numPA (atoms_pa h d) hU (exp_pa h), aTerm, top_pa]
  push_cast; ring

/-! ### The term `q` -/

private theorem mat_q (α : Fin 8 → ℝ) : gMat (aLineX .q) (aPad α) =
    !![α 0 + α 3 + α 4, α 4, 0; α 4, α 1 + α 4 + α 5 + α 6, 0; 0, 0, α 2 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_q (α : Fin 8 → ℝ) : gVec (aLineX .q) (aExtX .q) (aPad α) =
    ![0, 0, α 7] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_q (h : ∀ i, 0 < α i) : ∀ k ∈ [6, 7], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [6, 7], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [6, 7], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_q (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aQTab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .q) (aExtX .q) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .q α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .q h).ne'
  simp only [f3aQTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .q) (aPad α)).adjugate 0 0 : ℝ))
      (den_q h 6 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_q, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .q) (aPad α)).adjugate 0 1 : ℝ))
      (den_q h 6 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_q, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .q) (aPad α)).adjugate 1 1 : ℝ))
      (den_q h 6 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_q, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .q) (aPad α)).adjugate.mulVec
        (gVec (aLineX .q) (aExtX .q) (aPad α)) 2 : ℝ))
      (den_q h 7 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_q, vec_q, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_q (h : ∀ i, 0 < α i) : (f3aQ.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .q α : ℝ) : ℂ) := by
  have hU : ((aUX .q α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .q h).ne'
  have e : ev (f3a.p 10) (ThmR.ext α) / ev (f3a.p 7) (ThmR.ext α) =
      (gF (aLineX .q) (aExtX .q) (aPad α) : ℝ) / (aUX .q α : ℝ) := by
    rw [div_eq_div_iff (den_q h 7 (by decide)) hU]
    simp only [aUX, gU, gF, mat_q, vec_q, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 9) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .q α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]; ring
  simp only [f3aQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator along `Q`. -/
private theorem top_q : aTop .q = eFor (eVal f3aQTop) := by
  rw [aTop, aNum_eq_gE]
  refine top_eq (lt8 (by norm_num) (by norm_num) (by norm_num)) (fun m hm => ?_)
    (by decide +kernel) f3a_chkQ
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, aWtQ] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `q` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aQ_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aQ d α = 4 * aTerm .q d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aQ.u) (ThmR.ext α) = ((aUX .q α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_q, Matrix.det_fin_three]
    simp [f3a, f3aQ, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aQ d α (x := gPt (aLineX .q) (aExtX .q) d (aPad α)) rfl
    f3a_numQ (atoms_q h d) hU (exp_q h), aTerm, top_q]
  push_cast; ring

/-! ### The term `qb` -/

private theorem mat_qb (α : Fin 8 → ℝ) : gMat (aLineX .qb) (aPad α) =
    !![α 0 + α 3 + α 4, 0, 0; 0, α 1 + α 5 + α 6, 0; 0, 0, α 2 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_qb (α : Fin 8 → ℝ) : gVec (aLineX .qb) (aExtX .qb) (aPad α) =
    ![0, 0, α 7] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_qb (h : ∀ i, 0 < α i) : ∀ k ∈ [7, 16, 27], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [7, 16, 27], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [7, 16, 27], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_qb (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aQBTab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .qb) (aExtX .qb) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .qb α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .qb h).ne'
  simp only [f3aQBTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .qb) (aPad α)).adjugate 0 0 : ℝ))
      (den_qb h 16 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_qb, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .qb) (aPad α)).adjugate 1 1 : ℝ))
      (den_qb h 27 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_qb, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .qb) (aPad α)).adjugate.mulVec
        (gVec (aLineX .qb) (aExtX .qb) (aPad α)) 2 : ℝ))
      (den_qb h 7 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_qb, vec_qb, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_qb (h : ∀ i, 0 < α i) : (f3aQB.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .qb α : ℝ) : ℂ) := by
  have hU : ((aUX .qb α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .qb h).ne'
  have e : ev (f3a.p 10) (ThmR.ext α) / ev (f3a.p 7) (ThmR.ext α) =
      (gF (aLineX .qb) (aExtX .qb) (aPad α) : ℝ) / (aUX .qb α : ℝ) := by
    rw [div_eq_div_iff (den_qb h 7 (by decide)) hU]
    simp only [aUX, gU, gF, mat_qb, vec_qb, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 9) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .qb α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]; ring
  simp only [f3aQB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator for `qb`. -/
private theorem top_qb : aTop .qb = eFor (eVal f3aQBTop) := by
  have h : wPart aWtB 3 f3aQTop = f3aQBTop := by decide +kernel
  rw [show aTop .qb = weightedHomogeneousComponent aWtB 3 (aTop .q) from rfl, top_q, wPart_val,
    h]

/-- **The term `qb` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aQB_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aQB d α = 4 * aTerm .qb d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aQB.u) (ThmR.ext α) = ((aUX .qb α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_qb, Matrix.det_fin_three]
    simp [f3a, f3aQB, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aQB d α (x := gPt (aLineX .qb) (aExtX .qb) d (aPad α)) rfl
    f3a_numQB (atoms_qb h d) hU (exp_qb h), aTerm, top_qb]
  push_cast; ring

end QED.ThreeLoopE.TermEq
