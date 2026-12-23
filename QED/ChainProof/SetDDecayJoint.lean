/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDecaySectorInequality
public import QED.ChainProof.SetDPhotonLimJoint
import all QED.ChainProof.SetDPhotonLimJoint
import QED.ChainProof.SetDWardParamShiftBound
import QED.ChainProof.SetDWardParamEuclidean

/-! # Joint integrability of the envelopes with inverse closed weights

The certified sector bound is integrated over the original simplex coordinates and combined
with the exact radial integral, which gives a mass-independent joint majorant.
-/

public section

open MeasureTheory Set Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDDecay

open QED.ChainProof.SetDWard

/-- The projective power bound with the closed weights included. -/
theorem decayRatio_le_simplex (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) (hs : ∑ i, z i = 1)
    (pivot : Fin 8) (hp : ∀ i, z i ≤ z pivot) :
    let den := sdMomentDenom g j bump
    let center := sdMomentCenter g j bump state open₃ open₄
    let shift := sdMomentShift g j bump state
    let κ := momentMass j bump state / 2
    (closedWeight z ^ κ)⁻¹ * sdSoftMomentRatio o (den.drop κ) center shift z ≤
      decayConstant o (den.drop κ) center shift κ *
        Real.exp ((16 / 17 : ℝ) * sdSoftRealOrder den (fun i => Real.log (z pivot / z i))) := by
  intro den center shift κ
  let w (i : Fin 8) := Real.log (z pivot / z i)
  have hw (i : Fin 8) : 0 ≤ w i := Real.log_nonneg ((one_le_div (hz i)).mpr (hp i))
  have hzero : w pivot = 0 := by simp [w]
  have h₈ : (8 : ℝ)⁻¹ ≤ z pivot := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
    rw [hs] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    change 1 ≤ (8 : ℝ) * z pivot at hh
    linarith
  have h₁ : z pivot ≤ 1 := by
    have hh := Finset.single_le_sum (f := z) (fun i _ => (hz i).le) (Finset.mem_univ pivot)
    rwa [hs] at hh
  obtain ⟨tr, ht⟩ := decaySector_choose o pivot
  obtain ⟨A, y, d, hcheck, hy, hsum⟩ :=
    sd_photonSector_cover _ tr (sdSoftInitialRays pivot) w hw ht
  rw [sd_softInitialRays_weight hzero] at hsum
  have hx (i : Fin 8) : z i = z pivot * Real.exp (-sdSectorWeight A y i) := by
    rw [hsum]
    dsimp only [w]
    rw [Real.exp_neg, Real.exp_log (div_pos (hz pivot) (hz i)), inv_div,
      mul_div_cancel₀ _ (hz pivot).ne']
  have hh := decayRatio_le_sector o den (den.drop κ) center shift κ List.length_drop A y hy d
    hcheck (fun k => (decayRayCheck_sound _ (certifiedRay_decay o _)
      g j bump state open₃ open₄ ha).2) z h₈ h₁ hx
  rwa [hsum] at hh

/-- The degree conditions after absorption of the mass insertions. -/
theorem decay_degrees (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true) :
    let den := (sdMomentDenom g j bump).drop (momentMass j bump state / 2)
    let center := sdMomentCenter g j bump state open₃ open₄
    let shift := sdMomentShift g j bump state
    center.length % 2 = 0 ∧ den.length ≤ 8 + center.length + shift.length ∧
      0 < den.length - 6 - center.length / 2 := by
  intro den center shift
  have hc := (decayRayCheck_sound _ (certifiedRay_decay false 0) g j bump state open₃ open₄ ha).2
  simp only [decayRayGood, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [den, List.length_drop]
  exact ⟨(sd_admissible_softMoment_degrees g j bump state open₃ open₄ ha).1, hc.1.1, hc.1.2⟩

private theorem measurable_softMomentRatio (o : Bool) (den center shift : List (Fin 8)) :
    Measurable (sdSoftMomentRatio o den center shift) := by
  have hP (P : SdSoftTerms) : Measurable (sdSoftEval P) := (sd_softEval_continuous P).measurable
  have hcent (L : List (Fin 8)) : Measurable (fun z : Fin 8 → ℝ =>
      (L.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod) := by
    induction L with
    | nil => exact measurable_const
    | cons i L ih => exact
      (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp (hP _))).mul ih
  have hsh (L : List (Fin 8)) : Measurable (fun z : Fin 8 → ℝ =>
      (L.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod) := by
    induction L with
    | nil => exact measurable_const
    | cons i L ih => exact (continuous_abs.measurable.comp (hP _)).mul ih
  exact ((hcent center).mul (hsh shift)).div (((hP _).pow_const _).mul ((hP _).pow_const _))

theorem continuous_closedWeight : Continuous closedWeight := by
  unfold closedWeight
  fun_prop

theorem continuous_mergeWeights_simplexPoint {n : ℕ} (c : Fin (n + 1) → Fin 8) :
    Continuous (fun x : Fin n → ℝ => mergeWeights c (simplexPoint x)) := by
  refine continuous_pi fun i => ?_
  unfold mergeWeights
  exact continuous_finsetSum _ fun k _ => QED.Integration.TwoLoop.continuous_simplexPoint k

/-- The parameter factor of the mass-independent majorant is integrable on the simplex. -/
theorem integrableOn_decayRatio {n : ℕ} (hn : 0 < n)
    (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hden : List.ofFn c = sdMomentDenom g j bump) :
    IntegrableOn (fun x =>
      (closedWeight (mergeWeights c (simplexPoint x)) ^ (momentMass j bump state / 2))⁻¹ *
        sdSoftMomentRatio o ((sdMomentDenom g j bump).drop (momentMass j bump state / 2))
          (sdMomentCenter g j bump state open₃ open₄) (sdMomentShift g j bump state)
          (mergeWeights c (simplexPoint x))) (simplexSet n) := by
  let κ := momentMass j bump state / 2
  let den := sdMomentDenom g j bump
  let cent := sdMomentCenter g j bump state open₃ open₄
  let sh := sdMomentShift g j bump state
  let C := decayConstant o (den.drop κ) cent sh κ
  have hC : 0 ≤ C := decayConstant_nonneg o _ cent sh κ
  let H (z : Fin 8 → ℝ) := (closedWeight z ^ κ)⁻¹ * sdSoftMomentRatio o (den.drop κ) cent sh z
  have hme : Measurable (fun x : Fin n → ℝ => H (mergeWeights c (simplexPoint x))) :=
    (((continuous_closedWeight.measurable.pow_const κ).inv).mul
      (measurable_softMomentRatio o _ cent sh)).comp
        (continuous_mergeWeights_simplexPoint c).measurable
  have hi := (QED.Integration.TwoLoop.integrableOn_prod_simplexPoint_rpow
    (Finset.univ : Finset (Fin (n + 1))) (s := 16 / 17) (by norm_num) (by norm_num)).const_mul C
  refine hi.mono' hme.aestronglyMeasurable ?_
  filter_upwards [sd_simplexPoint_pos_ae hn] with x hx
  let z := simplexPoint x
  let Z := mergeWeights c z
  have hZz (i : Fin (n + 1)) : z i ≤ Z (c i) := by
    apply Finset.single_le_sum (fun k _ => (hx.2 k).le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hZ (i : Fin 8) : 0 < Z i := by
    obtain ⟨k, rfl⟩ := hc i
    exact (hx.2 k).trans_le (hZz k)
  have hs : ∑ i, Z i = 1 :=
    (QED.Integration.TwoLoop.sum_mergeWeights c z).trans (simplexPoint_mem_stdSimplex hx.1).2
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8)) Z Finset.univ_nonempty
  have hp₁ : Z p ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => (hZ i).le) (Finset.mem_univ p)
  have hpow : 0 ≤ H Z := by
    refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (closedWeight_pos hZ).le _)) ?_
    unfold sdSoftMomentRatio
    apply div_nonneg
    · exact mul_nonneg (List.prod_nonneg fun u hu => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        exact Real.sqrt_nonneg _) (List.prod_nonneg fun u hu => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          exact abs_nonneg _)
    · apply mul_nonneg <;> apply pow_nonneg
      · rw [← sd_softU_eval]
        exact sd_symanzikU_nonneg _ _ fun i => (hZ i).le
      · exact (sd_softFTerms_eval_pos o Z hZ).le
  change ‖H Z‖ ≤ _
  rw [Real.norm_of_nonneg hpow]
  refine (decayRatio_le_simplex o g j bump state open₃ open₄ ha Z hZ hs p
    (fun i => hp i (Finset.mem_univ i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  have hsum : sdSoftRealOrder den (fun i => Real.log (Z p / Z i)) =
      ∑ i, Real.log (Z p / Z (c i)) := by
    change sdSoftRealOrder (sdMomentDenom g j bump) _ = _
    rw [sdSoftRealOrder, ← hden, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
  intro i _
  rw [Real.rpow_def_of_pos (hx.2 i), Real.exp_le_exp,
    Real.log_div (hZ p).ne' (hZ (c i)).ne']
  have hlog := Real.log_le_log (hx.2 i) (hZz i)
  have htop := Real.log_nonpos (hZ p).le hp₁
  linarith only [hlog, htop]

/-- The radial envelope after absorption, with the inverse closed weight. -/
@[expose] noncomputable def decayEnvelope (o : Bool) (m : ℝ) (den center shift : List (Fin 8))
    (κ : ℕ) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℝ :=
  (closedWeight z ^ κ)⁻¹ * sdSoftRadialEnvelope o m (den.drop κ) center shift z ℓ

/-- The mass-independent envelope is jointly integrable for every admissible moment. -/
theorem integrable_decayEnvelope {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (o : Bool)
    {m : ℝ} (hm : 0 < m) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true)
    (hden : List.ofFn c = sdMomentDenom g j bump) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      decayEnvelope o m (sdMomentDenom g j bump)
        (sdMomentCenter g j bump state open₃ open₄) (sdMomentShift g j bump state)
        (momentMass j bump state / 2) (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let κ := momentMass j bump state / 2
  let den := (sdMomentDenom g j bump).drop κ
  let cent := sdMomentCenter g j bump state open₃ open₄
  let sh := sdMomentShift g j bump state
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  have hspan (y : Fin 3 → ℝ) (hy : ∀ i, ∑ k, (sdSoftAlpha o ∘ c) i k * y k = 0) : y = 0 := by
    apply sd_softAlpha_span o y
    intro i
    obtain ⟨k, rfl⟩ := hc i
    exact hy k
  let f (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) :=
    (closedWeight (Z q.1) ^ κ)⁻¹ * sdSoftRadialEnvelope o m den cent sh (Z q.1) q.2
  have hcw : Measurable (fun x : Fin n → ℝ => (closedWeight (Z x) ^ κ)⁻¹) :=
    ((continuous_closedWeight.comp
      (continuous_mergeWeights_simplexPoint c)).measurable.pow_const κ).inv
  have hf : AEStronglyMeasurable f ((volume.restrict (simplexSet n)).prod volume) :=
    ((hcw.comp measurable_fst).mul
      (sd_softEnvelope_measurable c o m den cent sh)).aestronglyMeasurable
  obtain ⟨hcent, hdeg, hpower⟩ := decay_degrees g j bump state open₃ open₄ ha
  have hslice : ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      Integrable (fun ℓ => f (x, ℓ)) ∧
        (∫ ℓ, ‖f (x, ℓ)‖) = sdSoftRadialConstant m den.length cent.length *
          ((closedWeight (Z x) ^ κ)⁻¹ * sdSoftMomentRatio o den cent sh (Z x)) := by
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
    refine ⟨hi.const_mul ((closedWeight (Z x) ^ κ)⁻¹), ?_⟩
    have hU : 0 < symanzikU (sdSoftAlpha o) (Z x) := hcA.det_pos
    have hw : 0 ≤ (closedWeight (Z x) ^ κ)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (closedWeight_pos hZ).le _)
    have hnon (ℓ : Fin 3 → Fin 4 → ℝ) : 0 ≤ f (x, ℓ) := by
      refine mul_nonneg hw ?_
      unfold sdSoftRadialEnvelope sdSoftNumeratorBound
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
    simp_rw [Real.norm_of_nonneg (hnon _)]
    change (∫ ℓ, (closedWeight (Z x) ^ κ)⁻¹ * sdSoftRadialEnvelope o m den cent sh (Z x) ℓ) = _
    rw [integral_const_mul, he]
    ring
  refine (integrable_prod_iff (f := f) hf).mpr ⟨hslice.mono fun _ h => h.1, ?_⟩
  have hI := integrableOn_decayRatio hn o g j bump state open₃ open₄ ha c hc hden
  exact (hI.const_mul (sdSoftRadialConstant m den.length cent.length)).congr
    (hslice.mono fun _ h => h.2.symm)

end QED.ChainProof.SetDDecay

end
