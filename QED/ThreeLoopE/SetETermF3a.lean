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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms of f3a as terms of `ThmR.Data`

For each forest element the letter of the data `f3a` is four times the landed subtraction term, without
its sign: `f3aP_letter`.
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
  simp only [f3aPTab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (atom_c (j := ((gMat (aLineX .p) (aPad α)).adjugate 1 1 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [f3a, Data.at, Data.p, ev, evM, ThmR.ext]; ring
  · refine (atom_c (j := ((gMat (aLineX .p) (aPad α)).adjugate 1 2 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [f3a, Data.at, Data.p, ev, evM, ThmR.ext]; ring
  · refine (atom_c (j := ((gMat (aLineX .p) (aPad α)).adjugate 2 2 : ℝ))
      (den_p h 0 (by decide)) hU ?_).trans (by simp [gPt, gC, aUX])
    simp only [aUX, gU, mat_p, Matrix.adjugate_fin_three, Matrix.det_fin_three]
    simp [f3a, Data.at, Data.p, ev, evM, ThmR.ext]; ring
  · refine (atom_s (j := ((gMat (aLineX .p) (aPad α)).adjugate.mulVec
        (gVec (aLineX .p) (aExtX .p) (aPad α)) 0 : ℝ))
      (den_p h 1 (by decide)) hU ?_).trans (by simp [gPt, gS, aUX])
    simp only [aUX, gU, mat_p, vec_p, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [f3a, Data.at, Data.p, ev, evM, ThmR.ext]; ring

private theorem exp_p (h : ∀ i, 0 < α i) : (f3aP.ex.map fun e =>
    ev (f3a.p e.1) (ThmR.ext α) / ev (f3a.p e.2) (ThmR.ext α)).sum = ((aEX .p α : ℝ) : ℂ) := by
  have hU : ((aUX .p α : ℝ) : ℂ) ≠ 0 := mod_cast (aUX_pos .p h).ne'
  have e : ev (f3a.p 5) (ThmR.ext α) / ev (f3a.p 1) (ThmR.ext α) =
      (gF (aLineX .p) (aExtX .p) (aPad α) : ℝ) / (aUX .p α : ℝ) := by
    rw [div_eq_div_iff (den_p h 1 (by decide)) hU]
    simp only [aUX, gU, gF, mat_p, vec_p, Matrix.adjugate_fin_three, Matrix.det_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [f3a, Data.p, ev, evM, ThmR.ext]; ring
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
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  simp [Fin.sum_univ_succ, gWt, gTen]
  refine ⟨by omega, fun h0 x hx => ?_⟩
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

end QED.ThreeLoopE.TermEq
