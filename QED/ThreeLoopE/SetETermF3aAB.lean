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
import QED.ThreeLoopE.SetETermF3aChkA
import QED.ThreeLoopE.SetETermF3aChkB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms of f3a as terms of `ThmR.Data`

For each forest element the letter of the data `f3a` is four times the landed subtraction
term, without its sign: `f3aA_letter`, `f3aB_letter`, `f3aAB_letter`.
-/

public section

namespace QED.ThreeLoopE.TermEq

open MvPolynomial SetEGauss SetEF3a ThmR

variable {α : Fin 8 → ℝ}

/-! ### The term `a` -/

private theorem mat_a (α : Fin 8 → ℝ) : gMat (aLineX .a) (aPad α) =
    !![α 0 + α 3 + α 4, α 4, 0; α 4, α 1 + α 4 + α 5, 0; 0, 0, α 2 + α 6 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_a (α : Fin 8 → ℝ) : gVec (aLineX .a) (aExtX .a) (aPad α) =
    ![α 3 + α 4, α 4 + α 5, 0] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_a (h : ∀ i, 0 < α i) : ∀ k ∈ [11, 12], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [11, 12], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [11, 12], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_a (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aATab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .a) (aExtX .a) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .a α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .a h).ne'
  simp only [f3aATab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .a) (aPad α)).adjugate 2 2 : ℝ))
      (den_a h 11 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .a) (aPad α)).adjugate.mulVec
        (gVec (aLineX .a) (aExtX .a) (aPad α)) 0 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_a, vec_a, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .a) (aPad α)).adjugate.mulVec
        (gVec (aLineX .a) (aExtX .a) (aPad α)) 1 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX]; rfl)
    simp only [aUX, gU, mat_a, vec_a, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .a) (aPad α)).adjugate 0 0 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .a) (aPad α)).adjugate 0 1 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .a) (aPad α)).adjugate 1 1 : ℝ))
      (den_a h 12 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_a, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_a (h : ∀ i, 0 < α i) : (f3aA.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .a α : ℝ) : ℂ) := by
  have hU : ((aUX .a α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .a h).ne'
  have e : ev (f3a.p 15) (ThmR.ext α) / ev (f3a.p 12) (ThmR.ext α) =
      (gF (aLineX .a) (aExtX .a) (aPad α) : ℝ) / (aUX .a α : ℝ) := by
    rw [div_eq_div_iff (den_a h 12 (by decide)) hU]
    simp only [aUX, gU, gF, mat_a, vec_a, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 14) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .a α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]
  simp only [f3aA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator along `A`. -/
private theorem top_a : aTop .a = eFor (eVal f3aATop) := by
  rw [aTop, aNum_eq_gE]
  refine tops_eq (J := 6) (G := f3aAGrp)
    (lt8 (a := 0) (b := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num))
    (fun m hm => ?_) (by decide +kernel) rfl (by decide +kernel) (by
      simp only [f3aAGrp, List.forall_mem_cons]
      exact ⟨f3a_chkA0, f3a_chkA1, f3a_chkA2, fun _ h => by cases h⟩)
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, aWtA] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `a` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aA_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aA d α = 4 * aTerm .a d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aA.u) (ThmR.ext α) = ((aUX .a α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_a, Matrix.det_fin_three]
    simp [f3a, f3aA, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aA d α (x := gPt (aLineX .a) (aExtX .a) d (aPad α)) rfl
    f3a_numA (atoms_a h d) hU (exp_a h), aTerm, top_a]
  push_cast; ring

/-! ### The term `b` -/

private theorem mat_b (α : Fin 8 → ℝ) : gMat (aLineX .b) (aPad α) =
    !![α 0 + α 3 + α 4, 0, 0; 0, α 1 + α 5 + α 6, α 6; 0, α 6, α 2 + α 6 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_b (α : Fin 8 → ℝ) : gVec (aLineX .b) (aExtX .b) (aPad α) =
    ![0, α 5 + α 6, α 6 + α 7] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_b (h : ∀ i, 0 < α i) : ∀ k ∈ [16, 17], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [16, 17], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [16, 17], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_b (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aBTab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .b) (aExtX .b) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .b α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .b h).ne'
  simp only [f3aBTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .b) (aPad α)).adjugate 0 0 : ℝ))
      (den_b h 16 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_b, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .b) (aPad α)).adjugate.mulVec
        (gVec (aLineX .b) (aExtX .b) (aPad α)) 1 : ℝ))
      (den_b h 17 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX]; rfl)
    simp only [aUX, gU, mat_b, vec_b, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .b) (aPad α)).adjugate.mulVec
        (gVec (aLineX .b) (aExtX .b) (aPad α)) 2 : ℝ))
      (den_b h 17 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_b, vec_b, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .b) (aPad α)).adjugate 1 1 : ℝ))
      (den_b h 17 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_b, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .b) (aPad α)).adjugate 1 2 : ℝ))
      (den_b h 17 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_b, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .b) (aPad α)).adjugate 2 2 : ℝ))
      (den_b h 17 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_b, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_b (h : ∀ i, 0 < α i) : (f3aB.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .b α : ℝ) : ℂ) := by
  have hU : ((aUX .b α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .b h).ne'
  have e : ev (f3a.p 20) (ThmR.ext α) / ev (f3a.p 17) (ThmR.ext α) =
      (gF (aLineX .b) (aExtX .b) (aPad α) : ℝ) / (aUX .b α : ℝ) := by
    rw [div_eq_div_iff (den_b h 17 (by decide)) hU]
    simp only [aUX, gU, gF, mat_b, vec_b, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 19) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .b α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]
  simp only [f3aB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator along `B`. -/
private theorem top_b : aTop .b = eFor (eVal f3aBTop) := by
  rw [aTop, aNum_eq_gE]
  refine tops_eq (J := 6) (G := f3aBGrp)
    (lt8 (a := 1) (b := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num))
    (fun m hm => ?_) (by decide +kernel) rfl (by decide +kernel) (by
      simp only [f3aBGrp, List.forall_mem_cons]
      exact ⟨f3a_chkB0, f3a_chkB1, f3a_chkB2, fun _ h => by cases h⟩)
  rw [weight_sum] at hm ⊢
  simp [Fin.sum_univ_succ, aWtB] at hm
  refine ⟨by simp [Fin.sum_univ_succ, gWt, gTen]; omega, fun h0 x hx => ?_⟩
  simp [Fin.sum_univ_succ, gWt, gTen] at h0
  fin_cases x <;> simp at hx ⊢ <;> omega

/-- **The term `b` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aB_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aB d α = 4 * aTerm .b d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aB.u) (ThmR.ext α) = ((aUX .b α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_b, Matrix.det_fin_three]
    simp [f3a, f3aB, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aB d α (x := gPt (aLineX .b) (aExtX .b) d (aPad α)) rfl
    f3a_numB (atoms_b h d) hU (exp_b h), aTerm, top_b]
  push_cast; ring

/-! ### The term `ab` -/

private theorem mat_ab (α : Fin 8 → ℝ) : gMat (aLineX .ab) (aPad α) =
    !![α 0 + α 3 + α 4, 0, 0; 0, α 1 + α 5, 0; 0, 0, α 2 + α 6 + α 7] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gMat, aLineX, aPad, Fin.sum_univ_succ] <;> ring

private theorem vec_ab (α : Fin 8 → ℝ) : gVec (aLineX .ab) (aExtX .ab) (aPad α) =
    ![0, α 5, 0] := by
  ext i
  fin_cases i <;> simp [gVec, aLineX, aExtX, aPad, Fin.sum_univ_succ]

private theorem den_ab (h : ∀ i, 0 < α i) : ∀ k ∈ [11, 16, 21], ev (f3a.p k) (ThmR.ext α) ≠ 0 :=
  fun k hk => ev_ne_zero h ((by decide : ∀ k ∈ [11, 16, 21], f3a.p k ≠ []) k hk)
    ((by decide : ∀ k ∈ [11, 16, 21], ∀ m ∈ f3a.p k, 0 < m.2) k hk)

private theorem atoms_ab (h : ∀ i, 0 < α i) (d : ℂ) : ∀ p ∈ f3aABTab,
    ev (f3a.at p.1).1 (ThmR.ext α) / ev (f3a.p (f3a.at p.1).2) (ThmR.ext α) =
      p.2.2 * gPt (aLineX .ab) (aExtX .ab) d (aPad α) (Fin.ofNat 10 p.2.1) := by
  have hU : ((aUX .ab α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .ab h).ne'
  simp only [f3aABTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .ab) (aPad α)).adjugate 2 2 : ℝ))
      (den_ab h 11 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_ab, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_c (j := ((gMat (aLineX .ab) (aPad α)).adjugate 0 0 : ℝ))
      (den_ab h 16 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_ab, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring
  · refine (atom_s (j := ((gMat (aLineX .ab) (aPad α)).adjugate.mulVec
        (gVec (aLineX .ab) (aExtX .ab) (aPad α)) 1 : ℝ))
      (den_ab h 21 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX]; rfl)
    simp only [aUX, gU, mat_ab, vec_ab, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.at, Data.p, ev, evM, ThmR.ext]
    ring

private theorem exp_ab (h : ∀ i, 0 < α i) : (f3aAB.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .ab α : ℝ) : ℂ) := by
  have hU : ((aUX .ab α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .ab h).ne'
  have e : ev (f3a.p 24) (ThmR.ext α) / ev (f3a.p 21) (ThmR.ext α) =
      (gF (aLineX .ab) (aExtX .ab) (aPad α) : ℝ) / (aUX .ab α : ℝ) := by
    rw [div_eq_div_iff (den_ab h 21 (by decide)) hU]
    simp only [aUX, gU, gF, mat_ab, vec_ab, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, f3a, Data.p, ev, evM, ThmR.ext]; ring
  have e0 : ev (f3a.p 23) (ThmR.ext α) / ev (f3a.p 4) (ThmR.ext α) = (aDamp .ab α : ℝ) := by
    simp [f3a, Data.p, ev, evM, ThmR.ext, aDamp]; ring
  simp only [f3aAB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, e0, aEX]
  push_cast; ring

/-- The leading part of the numerator for `ab`. -/
private theorem top_ab : aTop .ab = eFor (eVal f3aABTop) := by
  have h : wPart aWtA 3 f3aBTop = f3aABTop := by decide +kernel
  rw [show aTop .ab = weightedHomogeneousComponent aWtA 3 (aTop .b) from rfl, top_b, wPart_val,
    h]

/-- **The term `ab` of f3a**: its letter is four times the landed subtraction term. -/
theorem f3aAB_letter (d : ℂ) (h : ∀ i, 0 < α i) : f3a.letter f3aAB d α = 4 * aTerm .ab d α := by
  have hn : (∏ i : Fin 8, (α i : ℂ) ^ (f3a.nu.getD i 0 - 1)) = ∏ i, (α i : ℂ) ^ (aNu i - 1) :=
    Finset.prod_congr rfl fun i _ => by fin_cases i <;> rfl
  have hU : ev (f3a.p f3aAB.u) (ThmR.ext α) = ((aUX .ab α : ℝ) : ℂ) := by
    simp only [aUX, gU, mat_ab, Matrix.det_fin_three]
    simp [f3a, f3aAB, Data.p, ev, evM, ThmR.ext]; ring
  rw [Data.letter, hn, tval_of_lit f3a f3aAB d α (x := gPt (aLineX .ab) (aExtX .ab) d (aPad α)) rfl
    f3a_numAB (atoms_ab h d) hU (exp_ab h), aTerm, top_ab]
  push_cast; ring

end QED.ThreeLoopE.TermEq
