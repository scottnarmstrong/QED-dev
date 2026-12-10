/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedChoiceExpansion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import QED.ChainProof.SetDPhotonLimParameterBound
import QED.ChainProof.SetDWardParamEuclidean

/-!
# Measurability of the lifted word factors

The grouped time shift and the remainder can be expressed using Borel
operations on the polynomial coefficients, including at a singular matrix.
-/

public section

open Complex Matrix MeasureTheory
open QED.ChainProof.SetDWard QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetDModel

private theorem softU_measurable (o : Bool) : Measurable (symanzikU (sdSoftAlpha o)) := by
  change Measurable (fun z => symanzikU (sdSoftAlpha o) z)
  simp_rw [sd_softU_eval]
  exact (sd_softEval_continuous _).measurable

private theorem softLineShift_measurable (o : Bool) (i : Fin 8) :
    Measurable (fun z => sdSoftLineShift o z i) := by
  simp_rw [sd_softLineShift_eq]
  exact (sd_softEval_continuous _).measurable.div (softU_measurable o)

/-- The soft remainder is Borel measurable on the full real parameter space. -/
theorem sdModel_measurable_softV (o : Bool) (m M : ℝ) :
    Measurable (symanzikV (sdSoftAlpha o) (sdSoftOffset m) (sdSoftMass m M)) := by
  let B (z : Fin 8 → ℝ) := coefVec (sdSoftAlpha o) z sdSoftTime
  let A (z : Fin 8 → ℝ) := symanzikMatrix (sdSoftAlpha o) z
  let C (z : Fin 8 → ℝ) := z 5 + z 6 + z 7
  have he (z : Fin 8 → ℝ) :
      B z ⬝ᵥ (A z)⁻¹ *ᵥ B z =
        (sdSoftEval (sdSoftFTerms o) z - symanzikU (sdSoftAlpha o) z * C z) /
          symanzikU (sdSoftAlpha o) z := by
    have hh := sd_softF_eval o z
    change symanzikU (sdSoftAlpha o) z * C z + B z ⬝ᵥ (A z).adjugate *ᵥ B z =
      sdSoftEval (sdSoftFTerms o) z at hh
    rw [← hh, add_sub_cancel_left, Matrix.inv_def, Ring.inverse_eq_inv',
      smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hv (z : Fin 8 → ℝ) :
      symanzikV (sdSoftAlpha o) (sdSoftOffset m) (sdSoftMass m M) z =
        M ^ 2 * C z + m ^ 2 *
          ((sdSoftEval (sdSoftFTerms o) z - symanzikU (sdSoftAlpha o) z * C z) /
            symanzikU (sdSoftAlpha o) z) := by
    rw [sd_softV_eq]
    change _ + _ * (B z ⬝ᵥ (A z)⁻¹ *ᵥ B z) = _
    rw [he]
  change Measurable (fun z => symanzikV (sdSoftAlpha o) (sdSoftOffset m) (sdSoftMass m M) z)
  simp_rw [hv]
  have hC : Continuous C := by unfold C; fun_prop
  exact (measurable_const.mul hC.measurable).add (measurable_const.mul
    (((sd_softEval_continuous _).measurable.sub
      ((softU_measurable o).mul hC.measurable)).div (softU_measurable o)))

private theorem wickLine_continuous (a : Fin 3 → ℝ) (μ : Fin 4) :
    Continuous (fun ℓ => sdWickLine a ℓ μ) := by
  unfold sdWickLine
  by_cases h : μ = 0 <;> simp only [wickArg, h, ↓reduceIte] <;> fun_prop

private theorem wordConst_measurable (w : SdSoftWord) (i : Fin 7) :
    Measurable (fun z => sdSoftWordConst w z i) := by
  have hC (r s : Fin 4) (m : ℝ) : Continuous (fun t => sdSoftElectronConst m t r s) := by
    unfold sdSoftElectronConst
    fun_prop
  induction i using Fin.lastCases with
  | last => simp only [sdSoftWordConst, Fin.snoc_last, measurable_const]
  | cast i =>
    simp only [sdSoftWordConst, Fin.snoc_castSucc]
    refine Fin.addCases (m := 2) (n := 4) (motive := fun i =>
      Measurable (fun z : Fin 8 → ℝ => (Fin.addCases (sdSoftOpenConst w z)
        (sdSoftClosedConst w z) i : ℂ))) ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left, sdSoftOpenConst]
      exact (hC _ _ _).measurable.comp
        (measurable_const.mul (measurable_const.sub (softLineShift_measurable w.o _)))
    · intro k
      simp only [Fin.addCases_right, sdSoftClosedConst]
      split
      · exact measurable_const
      · exact (hC _ _ _).measurable.comp
          (measurable_const.mul (softLineShift_measurable w.o _))

private theorem wordLinear_continuous (w : SdSoftWord) (i : Fin 7) :
    Continuous (fun ℓ => sdSoftWordLinear w ℓ i) := by
  have hl (a : Fin 3 → ℝ) (r s : Fin 4) :
      Continuous (fun ℓ => sdSoftElectronLinear a r s ℓ) := by
    unfold sdSoftElectronLinear
    exact (continuous_finsetSum _ fun μ _ =>
      ((wickLine_continuous a μ).const_mul _).mul_const _).neg
  induction i using Fin.lastCases with
  | last =>
    simp only [sdSoftWordLinear, Fin.snoc_last]
    split
    · exact continuous_const.mul (wickLine_continuous _ _)
    · exact continuous_const
  | cast i =>
    simp only [sdSoftWordLinear, Fin.snoc_castSucc]
    refine Fin.addCases (m := 2) (n := 4) (motive := fun i =>
      Continuous (fun ℓ : Fin 3 → Fin 4 → ℝ => (Fin.addCases (sdSoftOpenLinear w ℓ)
        (sdSoftClosedLinear w ℓ) i : ℂ))) ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left, sdSoftOpenLinear]
      exact hl _ _ _
    · intro k
      simp only [Fin.addCases_right, sdSoftClosedLinear]
      split
      · exact continuous_const
      · exact hl _ _ _

/-- All four closed-line insertions are jointly Borel measurable. -/
theorem sdModel_measurable_closedLiftFactor (o : Bool) (i : Fin 8) (s : Fin 4) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelClosedLiftFactor o q.1 q.2 i s) := by
  have ht := continuous_ofReal.measurable.comp ((softLineShift_measurable o i).comp measurable_fst :
    Measurable fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) => sdSoftLineShift o q.1 i)
  have hl (μ : Fin 4) := (wickLine_continuous (sdSoftAlpha o i) μ).measurable.comp
    (measurable_snd : Measurable (Prod.snd : (Fin 8 → ℝ) × _ → (Fin 3 → Fin 4 → ℝ)))
  fin_cases s
  · exact measurable_const
  · unfold sdModelClosedLiftFactor
    change Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      dotV (sdWickLine (sdSoftAlpha o i) q.2) (sdWickLine (sdSoftAlpha o i) q.2))
    unfold dotV
    exact Finset.measurable_sum _ fun μ _ => Finset.measurable_sum _ fun ν _ =>
      (measurable_const.mul (hl μ)).mul (hl ν)
  · exact (ht.pow_const 2).neg
  · exact (measurable_const.mul ht).mul (hl 0)

/-- The unfilled word numerator is jointly measurable. -/
theorem sdModel_measurable_softRawNumerator (w : SdSoftWord) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      ∏ i, (sdSoftWordConst w q.1 i + sdSoftWordLinear w q.2 i)) :=
  Finset.measurable_prod _ fun i _ =>
    ((wordConst_measurable w i).comp measurable_fst).add
      ((wordLinear_continuous w i).measurable.comp measurable_snd)

/-- The lifted numerator is jointly measurable before reflection. -/
theorem sdModel_measurable_liftedNumerator (w : SdSoftWord) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedNumerator w q.1 q.2) := by
  have hL (l : List (Fin 8)) : Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      (l.map fun i => ∑ s, sdModelClosedLiftFactor w.o q.1 q.2 i s).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (Finset.measurable_sum _ fun s _ =>
        (sdModel_measurable_closedLiftFactor w.o i s)).mul ih
  unfold sdModelLiftedNumerator
  exact (sdModel_measurable_softRawNumerator w).mul (hL _)

/-- Each raised choice is measurable in the grouped parameters and loop variables. -/
theorem sdModel_measurable_liftedChoiceKernel (w : SdSoftWord) (T : Finset (Fin 7))
    (l : List (Fin 8 × Fin 4)) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedChoiceKernel w T l q.1 q.2) := by
  have hQ : Continuous (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix (sdSoftAlpha w.o) q.1) q.2) := by
    simp_rw [sd_euclQuad_eq_weighted_lineSquares]
    fun_prop
  have hV : Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) q.1) :=
    (sdModel_measurable_softV w.o w.m w.M).comp measurable_fst
  have hL : Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      (l.map fun j => sdModelClosedLiftFactor w.o q.1 q.2 j.1 j.2).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (sdModel_measurable_closedLiftFactor w.o j.1 j.2).mul ih
  unfold sdModelLiftedChoiceKernel sdSoftChoiceKernel
  exact (((Finset.measurable_prod _ fun i _ =>
    (wordLinear_continuous w i).measurable.comp measurable_snd).mul
      (Finset.measurable_prod _ fun i _ =>
        (wordConst_measurable w i).comp measurable_fst)).mul
      ((continuous_ofReal.measurable.comp (hQ.measurable.add hV)).pow_const _).inv).mul hL

end QED.ChainProof.SetDModel
