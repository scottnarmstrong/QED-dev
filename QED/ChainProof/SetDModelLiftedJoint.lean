/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedAngular
public import QED.ChainProof.SetDModelLiftedRadial
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDPhotonLimParameterBound

/-!
# Joint absolute convergence of the lifted radial majorants

This combines the sector certificate with radial integration of the
centered and shifted factors at common denominator power fourteen.
-/

public section

open MeasureTheory Set Matrix
open QED.ChainProof.SetDWard
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDModel
private theorem sd_softAlpha_span (o : Bool) (y : Fin 3 → ℝ)
    (h : ∀ i, ∑ k, sdSoftAlpha o i k * y k = 0) : y = 0 := by
  have h₀ : y 0 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using h 0
  have h₁ : y 1 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using h 1
  have h₂ : y 2 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using h 5
  funext k
  fin_cases k <;> assumption

private theorem sd_softEnvelope_measurable {n : ℕ} (c : Fin (n + 1) → Fin 8) (o : Bool)
    (m : ℝ) (den center shift : List (Fin 8)) :
    Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftRadialEnvelope o m den center shift (mergeWeights c (simplexPoint q.1)) q.2) := by
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  have hc : Continuous Z := by
    refine continuous_pi fun i => ?_
    unfold Z mergeWeights
    exact continuous_finsetSum _ fun k _ => QED.Integration.TwoLoop.continuous_simplexPoint k
  have hh (P : SdSoftTerms) : Measurable (fun x : Fin n → ℝ => sdSoftEval P (Z x)) :=
    ((sd_softEval_continuous P).comp hc).measurable
  have hU : Measurable (fun x : Fin n → ℝ => symanzikU (sdSoftAlpha o) (Z x)) := by
    simp_rw [sd_softU_eval]
    exact hh _
  have hcenter (l : List (Fin 8)) : Measurable (fun x : Fin n → ℝ =>
      (l.map fun i => Real.sqrt (|sdSoftEval (sdSoftHTerms o i) (Z x)| /
        symanzikU (sdSoftAlpha o) (Z x))).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih => exact
      (Real.continuous_sqrt.measurable.comp ((continuous_abs.measurable.comp (hh _)).div hU)).mul ih
  have hshift (l : List (Fin 8)) : Measurable (fun x : Fin n → ℝ =>
      (l.map fun i => |sdSoftEval (sdSoftSTerms o i) (Z x)| /
        symanzikU (sdSoftAlpha o) (Z x)).prod) := by
    induction l with
    | nil => exact measurable_const
    | cons i l ih => exact (((continuous_abs.measurable.comp (hh _)).div hU).mul ih)
  have hV : Measurable (fun x : Fin n → ℝ => sdSoftRadialV o m (Z x)) :=
    measurable_const.mul ((hh _).div hU)
  have hQ : Continuous (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix (sdSoftAlpha o) (Z q.1)) q.2) := by
    simp_rw [sd_euclQuad_eq_weighted_lineSquares]
    fun_prop
  unfold sdSoftRadialEnvelope sdSoftNumeratorBound
  exact (((hcenter center).mul (hshift shift)).comp measurable_fst).mul
    (((hQ.measurable.add (hV.comp measurable_fst)).pow_const _).inv)

private theorem lifted_den_length (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (sdMomentDenom g j bump ++ sdModelLiftExtra g j bump).length = 14 := by
  fin_cases g <;> fin_cases j <;> cases bump <;> decide +kernel

/-- The nonnegative radial majorant for an even lifted word is jointly integrable. -/
theorem sdModel_integrable_liftedRadialEnvelope {n : ℕ} (hn : 0 < n)
    (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (hword : sdModelLiftChoice g j bump state = true)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hrows : List.ofFn c = sdMomentDenom g j bump ++ sdModelLiftExtra g j bump)
    (l : List (Fin 8 × Fin 4)) (hl : l.map Prod.fst = sdModelLiftExtra g j bump)
    (he : (sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l).length % 2 = 0) :
    let den := sdMomentDenom g j bump ++ sdModelLiftExtra g j bump
    let center := sdMomentCenter g j bump state open₃ open₄ ++ sdModelLiftCenter l
    let shift := sdMomentShift g j bump state ++ sdModelLiftShift l
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftRadialEnvelope o 1 den center shift (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  intro den center shift
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  let f (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    sdSoftRadialEnvelope o 1 den center shift (Z q.1) q.2
  have hspan (y : Fin 3 → ℝ) (hy : ∀ i, ∑ k, (sdSoftAlpha o ∘ c) i k * y k = 0) : y = 0 := by
    apply sd_softAlpha_span o y
    intro i
    obtain ⟨k, rfl⟩ := hc i
    exact hy k
  have hf : AEStronglyMeasurable f ((volume.restrict (simplexSet n)).prod volume) :=
    (sd_softEnvelope_measurable c o 1 den center shift).aestronglyMeasurable
  have hk := (sdModel_lifted_even_degree_parity g j bump state open₃ open₄ l hl he).1
  let C := sdSoftRadialConstant 1 den.length center.length
  let R (x : Fin n → ℝ) := sdModelSectorRatio o center shift
    ((center.length : ℝ) + shift.length - 6) (8 - center.length / 2) (Z x)
  have hslice : ∀ᵐ x ∂(volume.restrict (simplexSet n)), Integrable (fun ℓ => f (x, ℓ)) ∧
      (∫ ℓ, ‖f (x, ℓ)‖) = C * R x := by
    filter_upwards [sd_simplexPoint_pos_ae hn, ae_posDef_loopParam (sdSoftAlpha o ∘ c) hspan]
      with x hx hA
    have hcA : (symanzikMatrix (sdSoftAlpha o) (Z x)).PosDef := by
      rw [← sd_symanzikMatrix_merge]
      exact hA.2
    have hZ (i : Fin 8) : 0 < Z x i := by
      obtain ⟨k, rfl⟩ := hc i
      unfold Z mergeWeights
      exact (hx.2 k).trans_le (Finset.single_le_sum (fun i _ => (hx.2 i).le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    obtain ⟨hi, hI⟩ := sdModel_integral_liftedRadialEnvelope o den center shift
      (lifted_den_length g j bump) he hk (Z x) hZ hcA
    refine ⟨hi, ?_⟩
    have hU : 0 < symanzikU (sdSoftAlpha o) (Z x) := hcA.det_pos
    have hnon (ℓ : Fin 3 → Fin 4 → ℝ) : 0 ≤ f (x, ℓ) := by
      unfold f sdSoftRadialEnvelope sdSoftNumeratorBound
      have hV : 0 ≤ sdSoftRadialV o 1 (Z x) :=
        mul_nonneg (sq_nonneg _) (div_nonneg (sd_softFTerms_eval_pos o _ hZ).le hU.le)
      refine mul_nonneg (mul_nonneg ?_ ?_)
        (inv_nonneg.mpr (pow_nonneg (add_nonneg (sd_euclQuad_nonneg_of_posDef hcA _) hV) _))
      · exact List.prod_nonneg fun q hq => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
          exact Real.sqrt_nonneg _
      · exact List.prod_nonneg fun q hq => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
          exact div_nonneg (abs_nonneg _) hU.le
    simpa only [Real.norm_of_nonneg (hnon _)] using hI
  refine (integrable_prod_iff (f := f) hf).mpr ⟨hslice.mono fun _ h => h.1, ?_⟩
  have hI := sdModel_integrableOn_lifted_even hn o g j bump state open₃ open₄ hword c hc hrows
    l hl he
  exact (hI.const_mul C).congr (hslice.mono fun _ h => h.2.symm)

end QED.ChainProof.SetDModel
