/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimEnvelope
public import QED.ChainProof.SetDPhotonLimParameterBound
import QED.ChainProof.SetDWardParamEuclidean

/-! # Joint integrability of the certified even radial envelopes -/

public section

open MeasureTheory Set Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDWard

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

/-- The certified parity-aware radial envelopes are jointly integrable on
the simplex and the Euclidean loop space. -/
theorem sd_integrable_softRadialEnvelope {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (o : Bool)
    {m : ℝ} (hm : 0 < m) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true)
    (hden : List.ofFn c = sdMomentDenom g j bump) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftRadialEnvelope o m (sdMomentDenom g j bump)
        (sdMomentCenter g j bump state open₃ open₄) (sdMomentShift g j bump state)
        (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let den := sdMomentDenom g j bump
  let cent := sdMomentCenter g j bump state open₃ open₄
  let sh := sdMomentShift g j bump state
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  have hspan (y : Fin 3 → ℝ) (hy : ∀ i, ∑ k, (sdSoftAlpha o ∘ c) i k * y k = 0) : y = 0 := by
    apply sd_softAlpha_span o y
    intro i
    obtain ⟨k, rfl⟩ := hc i
    exact hy k
  let f (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    sdSoftRadialEnvelope o m den cent sh (Z q.1) q.2
  have hf : AEStronglyMeasurable f ((volume.restrict (simplexSet n)).prod volume) :=
    (sd_softEnvelope_measurable c o m den cent sh).aestronglyMeasurable
  obtain ⟨hcent, hdeg, hpower⟩ := sd_admissible_softMoment_degrees g j bump state open₃ open₄ ha
  have hslice : ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      Integrable (fun ℓ => f (x, ℓ)) ∧
        (∫ ℓ, ‖f (x, ℓ)‖) = sdSoftRadialConstant m den.length cent.length *
          sdSoftMomentRatio o den cent sh (Z x) := by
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
    obtain ⟨hi, he⟩ := sd_integral_softRadialEnvelope o hm den cent sh hcent hdeg hpower
      (Z x) hZ hcA
    refine ⟨hi, ?_⟩
    have hU : 0 < symanzikU (sdSoftAlpha o) (Z x) := hcA.det_pos
    have hnon (ℓ : Fin 3 → Fin 4 → ℝ) : 0 ≤ f (x, ℓ) := by
      unfold f sdSoftRadialEnvelope sdSoftNumeratorBound
      have hV : 0 ≤ sdSoftRadialV o m (Z x) :=
        mul_nonneg (sq_nonneg _) (div_nonneg (sd_softFTerms_eval_pos o _ hZ).le hU.le)
      refine mul_nonneg (mul_nonneg ?_ ?_)
        (inv_nonneg.mpr (pow_nonneg (add_nonneg (sd_euclQuad_nonneg_of_posDef hcA _) hV) _))
      · exact List.prod_nonneg fun q hq => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
          exact Real.sqrt_nonneg _
      · exact List.prod_nonneg fun q hq => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
          exact div_nonneg (abs_nonneg _) hU.le
    simpa only [Real.norm_of_nonneg (hnon _)] using he
  refine (integrable_prod_iff (f := f) hf).mpr ⟨hslice.mono fun _ h => h.1, ?_⟩
  have hI := sd_integrableOn_softMomentRatio hn o g j bump state open₃ open₄ ha c hc hden
  exact (hI.const_mul (sdSoftRadialConstant m den.length cent.length)).congr
    (hslice.mono fun _ h => h.2.symm)

end QED.ChainProof.SetDWard

end
