/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3dZone
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The terms of f3d: integer data, measurability, continuity in the dimension

`dTerm_eq` writes the terms of `dSharp` with the integer data of `SetEF3dZone.lean`, and
`dVal_join` says that the numerator of `T_XY` is the leading part along `Y` of that of `T_X`.
`measurable_dSharp` and `continuous_dSharp` are the two regularity statements for the
subtracted density.
-/

public section

namespace QED.ThreeLoopE.SetEF3d

open MvPolynomial SetEGauss SetEPC

/-! ### The terms in integer data -/

section Row

variable {β : Fin 9 → ℝ} (h : β 8 = 0) (X : DForest)
include h

theorem gMat_dRow : gMat (dRow X) β = gMat (dLineX X) β := by
  ext a b
  simp only [gMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 8
  · rw [hi, h, zero_mul, zero_mul]
  · rw [dRow, ite_eq_right hi]

theorem gVec_dRow (e : Fin 9 → ℤ) : gVec (dRow X) e β = gVec (dLineX X) e β := by
  ext a
  simp only [gVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 8
  · rw [hi, h, zero_mul, zero_mul]
  · rw [dRow, ite_eq_right hi]

theorem gPt_dRow (e : Fin 9 → ℤ) (d : ℂ) : gPt (dRow X) e d β = gPt (dLineX X) e d β := by
  simp only [gPt, gS, gC, gU, gMat_dRow h, gVec_dRow h]

end Row

theorem dPad_last (α : Fin 8 → ℝ) : dPad α 8 = 0 := rfl

theorem dPad_castSucc (α : Fin 8 → ℝ) (e : Fin 8) : dPad α e.castSucc = α e := by
  fin_cases e <;> rfl

theorem dWt_eq : dWtA = pBW (dBlk .a).J ∧ dWtP = pBW (dBlk .p).J ∧ dWtQ = pBW (dBlk .q).J := by
  decide

theorem dTop_eq (X : DForest) : dTop X = pTop (dTX X) dNum := by
  obtain ⟨h1, h2, h3⟩ := dWt_eq
  cases X <;> simp only [dTop, dTX, pTop, List.foldr_cons, List.foldr_nil, h1, h2, h3] <;> rfl

/-- The term of `X` without the powers of the parameters. -/
@[expose] noncomputable def dVal (X : DForest) (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  ((dX X).term (dTX X) dNum).val d (dPad α)

/-- **The terms of `dSharp` in integer data.** -/
theorem dTerm_eq (X : DForest) (d : ℂ) (α : Fin 8 → ℝ) :
    dTerm X d α = (∏ i, (α i : ℂ) ^ (dNu i - 1)) * dVal X d α := by
  have hd : (∑ i, if dDm X i then dPad α i else 0) = dDamp X α := by
    cases X <;> simp [Fin.sum_univ_succ, dDm, dPad, dDamp]
  have hU : gU (dRow X) (dPad α) = dUX X α := by
    rw [gU, gMat_dRow (dPad_last α)]; rfl
  have hE : ((dX X).term (dTX X) dNum).ex (dPad α) = dEX X α := by
    change gF (dRow X) (dExtX X) (dPad α) / gU (dRow X) (dPad α) +
      (∑ i, if dDm X i then dPad α i else 0) = _
    rw [hU, hd, gF, gMat_dRow (dPad_last α), gVec_dRow (dPad_last α)]; rfl
  rw [dVal, PTerm.val, hE]
  change _ = _ * ((gU (dRow X) (dPad α) : ℂ) ^ (-d / 2) * _ *
    aeval (gPt (dRow X) (dExtX X) d (dPad α)) (pTop (dTX X) dNum))
  rw [hU, gPt_dRow (dPad_last α), ← dTop_eq, dTerm]
  ring

theorem component_comm (w w' : Fin 10 → ℕ) (n n' : ℕ) (P : MvPolynomial (Fin 10) ℤ) :
    weightedHomogeneousComponent w n (weightedHomogeneousComponent w' n' P) =
      weightedHomogeneousComponent w' n' (weightedHomogeneousComponent w n P) := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent]
  split_ifs <;> rfl

/-- The pairs of a term and a block that occur. -/
@[expose] def DPair (X : DForest) (Y : DBlk) : Prop :=
  X = .one ∨ X = .a ∧ Y ≠ .a ∨ (X = .p ∨ X = .q) ∧ Y = .a

/-- **The numerator of `T_XY` is the leading part along `Y` of that of `T_X`.** -/
theorem dVal_join {X : DForest} {Y : DBlk} (h : DPair X Y) (d : ℂ) (α : Fin 8 → ℝ) :
    dVal (dJoin X Y) d α =
      ((dX (dJoin X Y)).term (dBlk Y :: dTX X) dNum).val d (dPad α) := by
  have key : pTop (dTX (dJoin X Y)) dNum = pTop (dBlk Y :: dTX X) dNum := by
    unfold DPair at h
    cases X <;> cases Y <;> simp at h <;>
      simp only [dJoin, dTX, pTop, List.foldr_cons, List.foldr_nil] <;>
      exact component_comm _ _ _ _ _
  rw [dVal, PLine.term, PLine.term, key]

/-! ### Positive determinants -/

theorem dUX_pos (X : DForest) {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) : 0 < dUX X α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7
  have e : dUX X α = match X with
    | .one => (α 0 + α 3) * (α 1 + α 7) * (α 2 + α 5 + α 6) + (α 0 + α 3) *
        (α 2 * (α 4 + α 5 + α 6) + α 4 * (α 5 + α 6)) + (α 1 + α 7) * (α 2 * (α 4 + α 5) +
        (α 4 + α 5) * α 6 + α 4 * α 5) + α 4 * α 5 * α 6 + α 2 * α 6 * (α 4 + α 5)
    | .a => ((α 0 + α 3) * (α 1 + α 7) + α 4 * (α 0 + α 3 + α 1 + α 7)) * (α 2 + α 5 + α 6)
    | .p => (α 0 + α 3) * ((α 1 + α 4 + α 7) * (α 2 + α 5 + α 6) + α 2 * (α 5 + α 6))
    | .q => (α 1 + α 7) * ((α 0 + α 3 + α 4) * (α 2 + α 5 + α 6) + α 5 * (α 2 + α 6))
    | .pa => (α 0 + α 3) * (α 1 + α 4 + α 7) * (α 2 + α 5 + α 6)
    | .qa => (α 1 + α 7) * (α 0 + α 3 + α 4) * (α 2 + α 5 + α 6) := by
    cases X <;> simp [dUX, gU, gMat, dLineX, dLine, dPad, Matrix.det_fin_three,
      Fin.sum_univ_succ] <;> ring
  rw [e]; cases X <;> positivity

/-! ### Measurability -/

theorem measurable_dPad (i : Fin 9) : Measurable fun α : Fin 8 → ℝ => dPad α i := by
  refine Fin.lastCases ?_ (fun e => ?_) i
  · exact measurable_const
  · simp only [dPad_castSucc]; exact measurable_pi_apply e

section Meas

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ)

private theorem meas_gMat (a b : Fin 3) :
    Measurable fun α : Fin 8 → ℝ => gMat L (dPad α) a b := by
  simp only [gMat, Matrix.of_apply]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_dPad i).mul_const _

private theorem meas_gVec (a : Fin 3) : Measurable fun α : Fin 8 → ℝ => gVec L e (dPad α) a := by
  simp only [gVec]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_dPad i).mul_const _

private theorem meas_gU : Measurable fun α : Fin 8 → ℝ => gU L (dPad α) := by
  have := meas_gMat L
  simp only [gU, Matrix.det_fin_three]; fun_prop

private theorem meas_adj (a b : Fin 3) :
    Measurable fun α : Fin 8 → ℝ => (gMat L (dPad α)).adjugate a b := by
  have := meas_gMat L
  fin_cases a <;> fin_cases b <;> simp only [Matrix.adjugate_fin_three] <;> simp <;> fun_prop

private theorem meas_gPt (d : ℂ) (i : Fin 10) :
    Measurable fun α : Fin 8 → ℝ => gPt L e d (dPad α) i := by
  have hU := meas_gU L; have hV := meas_gVec L e; have hA := meas_adj L
  have hS : ∀ j, Measurable fun α : Fin 8 → ℝ => (gS L e (dPad α) j : ℂ) := fun j => by
    simp only [gS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
  have hC : ∀ j k, Measurable fun α : Fin 8 → ℝ => (gC L (dPad α) j k : ℂ) := fun j k => by
    simp only [gC]; fun_prop
  fin_cases i
  exacts [hS 0, hS 1, hS 2, hC 0 0, hC 0 1, hC 0 2, hC 1 1, hC 1 2, hC 2 2, measurable_const]

end Meas

theorem measurable_dTerm (X : DForest) (d : ℂ) : Measurable (dTerm X d) := by
  have hU : Measurable (dUX X) := meas_gU (dLineX X)
  have hV := meas_gVec (dLineX X) (dExtX X); have hA := meas_adj (dLineX X)
  have hD : Measurable (dDamp X) := by cases X <;> unfold dDamp <;> fun_prop
  have hE : Measurable (dEX X) := by
    unfold dEX
    simp only [gF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fun_prop
  have hP : Measurable fun α => aeval (gPt (dLineX X) (dExtX X) d (dPad α)) (dTop X) := by
    simp only [aeval_sum]
    exact Finset.measurable_fun_sum _ fun m _ => (Finset.measurable_fun_prod _ fun i _ =>
      (meas_gPt (dLineX X) (dExtX X) d i).pow_const _).const_mul _
  have hN : Measurable fun α : Fin 8 → ℝ => ∏ i, (α i : ℂ) ^ (dNu i - 1) :=
    Finset.measurable_fun_prod _ fun i _ => by fun_prop
  unfold dTerm; fun_prop

/-- **The subtracted density is measurable in the parameters.** -/
theorem measurable_dSharp (d : ℂ) : Measurable (dSharp d) := by
  have := fun X => measurable_dTerm X d
  unfold dSharp; fun_prop

/-! ### Continuity in the dimension -/

theorem continuous_dTerm (X : DForest) {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    Continuous fun d => dTerm X d α := by
  have h1 : Continuous fun d : ℂ => (dUX X α : ℂ) ^ (-d / 2) :=
    (by fun_prop : Continuous fun d : ℂ => -d / 2).const_cpow
      (Or.inl (by exact_mod_cast (dUX_pos X h).ne'))
  have h2 : ∀ i, Continuous fun d : ℂ => gPt (dLineX X) (dExtX X) d (dPad α) i := fun i => by
    fin_cases i <;> first | exact continuous_id | exact continuous_const
  have h3 : Continuous fun d => aeval (gPt (dLineX X) (dExtX X) d (dPad α)) (dTop X) := by
    simp only [aeval_sum]
    exact continuous_finsetSum _ fun m _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (h2 i).pow _)
  unfold dTerm; fun_prop

/-- **The subtracted density is continuous in the dimension at positive parameters.** -/
theorem continuous_dSharp {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) :
    Continuous fun d => dSharp d α := by
  have := fun X => continuous_dTerm X h
  unfold dSharp; fun_prop

end QED.ThreeLoopE.SetEF3d
