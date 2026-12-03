/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELinkFubini
import QED.ChainProof.SetELinkPositiveParam
import QED.ChainProof.SetELinkParamBound
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Transfer from positive majorants to energy-first integrability

Once the line numerator has an integrable product majorant in real energy and in
rotated spacetime, the uniform denominator comparisons justify the two exchanges.
-/

public section

open Complex Matrix MeasureTheory MeasureTheory.Measure MvPolynomial
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)

namespace QED.ChainProof.SetELink

variable {L m : ℕ}

private theorem setE_measurable_rotatedSlice (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ) (ε : ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    Measurable (fun q : ((Fin m → ℝ) × (Fin L → Fin 3 → ℝ)) × (Fin L → ℝ) =>
      setERotatedSlice a p M P ε q.1.1 q.1.2 q.2) := by
  have hZ : Continuous (simplexPoint : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
    continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint
  have hA : Continuous fun x => symanzikMatrix a (simplexPoint x) := by
    refine continuous_matrix fun s t => ?_
    simp only [symanzikMatrix, of_apply]
    fun_prop
  have hInv : Measurable fun x => (symanzikMatrix a (simplexPoint x))⁻¹ := by
    refine Matrix.measurable_iff.mpr fun s t => ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hA.matrix_det.measurable.inv.mul (hA.matrix_adjugate.matrix_elem s t).measurable
  have hτ : ∀ s, Measurable fun x => energyShift a p (simplexPoint x) s := by
    intro s
    simp only [energyShift, mulVec, dotProduct, coefVec]
    exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
  have hσ : ∀ s c, Measurable fun x => spatialShift a p (simplexPoint x) s c := by
    intro s c
    simp only [spatialShift, mulVec, dotProduct, coefVec]
    exact Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul (by fun_prop)
  have hV : Measurable fun x => symanzikV a p M (simplexPoint x) := by
    simp only [symanzikV, symanzikVector, QED.Integration.TwoLoop.minkowski_dot_eq]
    refine Measurable.sub (by fun_prop) (Finset.measurable_sum _ fun s _ =>
      Finset.measurable_sum _ fun t _ => hInv.eval_matrix.mul ?_)
    fun_prop
  unfold setERotatedSlice
  refine Measurable.mul ((MvPolynomial.continuous_eval P).measurable.comp ?_) ?_
  · refine measurable_pi_iff.mpr fun j => ?_
    obtain ⟨s, c⟩ := j
    refine Fin.cases ?_ (fun _ => ?_) c
    · simp only [Fin.cases_zero]
      exact (measurable_const.mul (continuous_ofReal.measurable.comp
        ((measurable_pi_apply s).comp measurable_snd))).sub
        (continuous_ofReal.measurable.comp ((hτ s).comp (measurable_fst.comp measurable_fst)))
    · simp only [Fin.cases_succ]
      fun_prop
  · let Q := ((Fin m → ℝ) × (Fin L → Fin 3 → ℝ)) × (Fin L → ℝ)
    have hX : Measurable (fun q : Q => q.1.1) := measurable_fst.comp measurable_fst
    have hM (s t : Fin L) : Measurable fun q : Q => symanzikMatrix a (simplexPoint q.1.1) s t :=
      (hA.matrix_elem s t).measurable.comp hX
    have hT (s : Fin L) : Measurable fun q : Q => q.2 s :=
      (measurable_pi_apply s).comp measurable_snd
    have hS (s : Fin L) (c : Fin 3) : Measurable fun q : Q =>
        (q.1.2 + spatialShift a p (simplexPoint q.1.1)) s c := by
      simp only [Pi.add_apply]
      have hSpace : Measurable fun q : Q => q.1.2 s c :=
        (measurable_pi_apply c).comp ((measurable_pi_apply s).comp
          (measurable_snd.comp measurable_fst))
      exact hSpace.add ((hσ s c).comp hX)
    have hE : Measurable fun q : Q => q.2 ⬝ᵥ symanzikMatrix a (simplexPoint q.1.1) *ᵥ q.2 := by
      simp only [dotProduct, mulVec]
      exact Finset.measurable_sum _ fun s _ => (hT s).mul
        (Finset.measurable_sum _ fun t _ => (hM s t).mul (hT t))
    have hSp : Measurable fun q : Q => QED.Integration.Spatial.quadForm
        (symanzikMatrix a (simplexPoint q.1.1))
        (q.1.2 + spatialShift a p (simplexPoint q.1.1)) := by
      simp only [QED.Integration.LoopWick.quadForm_eq_columns_loopWick, dotProduct, mulVec]
      exact Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun s _ =>
        (hS s c).mul (Finset.measurable_sum _ fun t _ => (hM s t).mul (hS t c))
    simp only [shiftedConstLoopParam]
    exact (((continuous_ofReal.measurable.comp hE).add
      ((continuous_ofReal.measurable.comp hSp).add
        ((continuous_ofReal.measurable.comp (hV.comp hX)).sub measurable_const))).pow_const _).inv

private noncomputable def setE_vtEquiv (L : ℕ) :
    ((Fin L → Fin 3 → ℝ) × (Fin L → ℝ)) ≃ᵐ (Fin L → Fin 4 → ℝ) :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L)).symm.trans
      (MeasurableEquiv.piCongrRight (fun _ : Fin L =>
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).symm)

private theorem setE_vtEquiv_apply (q : (Fin L → Fin 3 → ℝ) × (Fin L → ℝ)) :
    setE_vtEquiv L q = loopMomenta q.2 q.1 := by
  let e := MeasurableEquiv.piCongrRight (fun _ : Fin L =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  apply e.injective
  simp only [setE_vtEquiv, MeasurableEquiv.trans_apply]
  rw [MeasurableEquiv.apply_symm_apply]
  funext i
  apply Prod.ext
  · change q.2 i = loopMomenta q.2 q.1 i 0
    simp [loopMomenta]
  · funext j
    change q.1 i j = loopMomenta q.2 q.1 i j.succ
    simp [loopMomenta]

private theorem setE_vtEquiv_preserving (L : ℕ) :
    MeasurePreserving (setE_vtEquiv L) (volume.prod volume) volume := by
  have h₁ := volume_preserving_pi (ι := Fin L) (fun _ =>
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  have h₂ := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin 3 → ℝ) (Fin L)
  let e := MeasurableEquiv.piCongrRight (fun _ : Fin L =>
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)
  exact (MeasurePreserving.symm e h₁).comp
    ((MeasurePreserving.symm (MeasurableEquiv.arrowProdEquivProdArrow _ _ _) h₂).comp
      measurePreserving_swap)

private theorem setE_ae_x {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    (a : Fin (m + 1) → Fin L → ℝ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0) :
    ∀ᵐ q : (Fin m → ℝ) × X ∂((volume.restrict (simplexSet m)).prod ν),
      q.1 ∈ simplexSet m ∧ (symanzikMatrix a (simplexPoint q.1)).PosDef :=
  quasiMeasurePreserving_fst.ae (ae_posDef_loopParam a hspan)

/-- The positive energy and spacetime products suffice for both Fubini majorants. -/
theorem jointEnergyFirstIntegrable_of_setE_positiveProducts (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) {ε : ℝ} (hε : 0 < ε)
    (hdeg : P.totalDegree + L < 2 * (m + 1))
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (n₁ : (Fin L → Fin 3 → ℝ) → (Fin L → ℝ) → ℝ)
    (n₄ : (Fin L → Fin 4 → ℝ) → ℝ)
    (hc₁ : ∀ v, Continuous (n₁ v)) (hc₄ : Continuous n₄) (hn₄' : ∀ ℓ, 0 ≤ n₄ ℓ)
    (hn₁ : ∀ t v, ‖loopParamEval P (loopMomenta t v)‖ ≤ n₁ v t)
    (hn₄ : ∀ᵐ x ∂(volume.restrict (simplexSet m)), ∀ v t, ‖eval (fun j => Fin.cases
        (I * (t j.1 : ℂ) - (energyShift a p (simplexPoint x) j.1 : ℂ))
        (fun c => (v j.1 c : ℂ)) j.2) P‖ ≤ n₄ (loopMomenta t v))
    (hi₁ : ∀ v, Integrable (fun t => n₁ v t * ∏ i, (1 + (∑ s, a i s * t s) ^ 2)⁻¹))
    (hi₄ : Integrable (fun ℓ => n₄ ℓ * ∏ i, (1 + ∑ c, (∑ s, a i s * ℓ s c) ^ 2)⁻¹)) :
    QED.TwoLoop.jointEnergyFirstIntegrable L (fun ℓ =>
      loopParamEval P ℓ * ∏ i, (lineDenom a p M ε i ℓ)⁻¹) := by
  apply jointEnergyFirstIntegrable_of_setE_parametric_kernels a p M P hε hdeg hspan
  · intro v
    obtain ⟨B, hB, hb⟩ := exists_setE_realDenom_bound a p M hε v
    let d (i : Fin (m + 1)) (t : Fin L → ℝ) := 1 + (∑ s, a i s * t s) ^ 2
    have hg := integrable_setE_positiveParamKernel d (n₁ v) (by intro i; unfold d; fun_prop)
      (hc₁ v) (by intro i t; unfold d; positivity)
      (fun t => (norm_nonneg _).trans (hn₁ t v)) (hi₁ v)
    refine (hg.const_mul B).mono' ?_ ?_
    · have hcont := (continuous_inv_paramDenom_loopParam a p M hε.ne').comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd :
          Continuous (fun q : (Fin m → ℝ) × (Fin L → ℝ) => (v, q.2))))
      apply Continuous.aestronglyMeasurable
      refine Continuous.mul ?_ hcont
      exact (MvPolynomial.continuous_eval P).comp (by unfold loopMomenta; fun_prop)
    · filter_upwards [setE_ae_x (ν := volume) a hspan] with q hq
      simp only [energyNumeratorKernelLoopParam, norm_mul]
      rw [mul_left_comm B]
      exact mul_le_mul (hn₁ _ _) (hb _ hq.1 hq.2 _) (norm_nonneg _)
        ((norm_nonneg _).trans (hn₁ _ _))
  · obtain ⟨B, hB, hb⟩ := exists_setE_rotatedDenom_bound a p M hε
    let d (i : Fin (m + 1)) (ℓ : Fin L → Fin 4 → ℝ) := 1 + ∑ c, (∑ s, a i s * ℓ s c) ^ 2
    have hg := integrable_setE_positiveParamKernel d n₄ (by intro i; unfold d; fun_prop)
      hc₄ (by intro i q; unfold d; positivity) hn₄' hi₄
    let μ := volume.restrict (simplexSet m)
    let e : ((Fin m → ℝ) × (Fin L → Fin 3 → ℝ)) × (Fin L → ℝ) ≃ᵐ
        (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) :=
      MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr (setE_vtEquiv L))
    have he : MeasurePreserving e ((μ.prod volume).prod volume) (μ.prod volume) :=
      ((MeasurePreserving.id μ).prod (setE_vtEquiv_preserving L)).comp
        (measurePreserving_prodAssoc μ volume volume)
    have hdom := (he.integrable_comp_emb e.measurableEmbedding).mpr (hg.const_mul B)
    refine hdom.mono' (setE_measurable_rotatedSlice a p M ε P).aestronglyMeasurable ?_
    have hae := he.quasiMeasurePreserving.ae (setE_ae_x (ν := volume) a hspan)
    have hnae := he.quasiMeasurePreserving.ae
      ((quasiMeasurePreserving_fst (ν := (volume : Measure (Fin L → Fin 4 → ℝ)))).ae hn₄)
    filter_upwards [hae, hnae] with q hq hnq
    have heq : (e q).2 = loopMomenta q.2 q.1.2 := setE_vtEquiv_apply _
    change q.1.1 ∈ simplexSet m ∧ (symanzikMatrix a (simplexPoint q.1.1)).PosDef at hq
    simp only [Function.comp_apply, setERotatedSlice, norm_mul]
    rw [heq, mul_left_comm B]
    have hr (i : Fin (m + 1)) : d i (loopMomenta q.2 q.1.2) =
        1 + (∑ s, a i s * q.2 s) ^ 2 + ∑ c : Fin 3, (∑ s, a i s * q.1.2 s c) ^ 2 := by
      simp only [d, Fin.sum_univ_succ, loopMomenta, Fin.cons_zero, Fin.cons_succ, add_assoc]
    simp only [hr]
    exact mul_le_mul (hnq _ _) (hb _ hq.1 hq.2 _ _) (norm_nonneg _) (hn₄' _)

end QED.ChainProof.SetELink

end
