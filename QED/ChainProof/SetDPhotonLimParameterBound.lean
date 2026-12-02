/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimEnvelope
import QED.ChainProof.SetDWardParamShiftBound
public import QED.ChainProof.SetDPhotonLimRayMargin
public import QED.ChainProof.SetDPhotonLimSimplex
import QED.ChainProof.SetDPhotonLimTree0
import QED.ChainProof.SetDPhotonLimTree1
import QED.ChainProof.SetDPhotonLimTree2
import QED.ChainProof.SetDPhotonLimTree3
import QED.ChainProof.SetDPhotonLimTree4
import QED.ChainProof.SetDPhotonLimTree5
import QED.ChainProof.SetDPhotonLimTree6
import QED.ChainProof.SetDPhotonLimTree7

/-! # Integrability of the certified parameter bounds for even soft moments -/

public section

open MeasureTheory Set
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDWard

private theorem sd_soft_sector_choose (o : Bool) (j : Fin 8) :
    ∃ tr : SdPhotonSector 8 SdSoftLeafData,
      tr.check (sdSoftLeafCheck o (sdCertifiedSoftRay o)) (sdSoftInitialRays j) = true := by
  fin_cases j
  · exact sd_softTreeCheck0 o
  · exact sd_softTreeCheck1 o
  · exact sd_softTreeCheck2 o
  · exact sd_softTreeCheck3 o
  · exact sd_softTreeCheck4 o
  · exact sd_softTreeCheck5 o
  · exact sd_softTreeCheck6 o
  · exact sd_softTreeCheck7 o

/-- The projective logarithmic power bound for every admissible soft moment. -/
theorem sd_softMomentRatio_le_simplex (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i) (hs : ∑ i, z i = 1)
    (pivot : Fin 8) (hp : ∀ i, z i ≤ z pivot) :
    let den := sdMomentDenom g j bump
    let center := sdMomentCenter g j bump state open₃ open₄
    let shift := sdMomentShift g j bump state
    sdSoftMomentRatio o den center shift z ≤ sdSoftMomentConstant o den center shift *
      Real.exp ((16 / 17 : ℝ) * sdSoftRealOrder den (fun i => Real.log (z pivot / z i))) := by
  intro den center shift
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
  obtain ⟨tr, ht⟩ := sd_soft_sector_choose o pivot
  obtain ⟨A, y, d, hcheck, hy, hsum⟩ :=
    sd_photonSector_cover _ tr (sdSoftInitialRays pivot) w hw ht
  rw [sd_softInitialRays_weight hzero] at hsum
  have hx (i : Fin 8) : z i = z pivot * Real.exp (-sdSectorWeight A y i) := by
    rw [hsum]
    dsimp only [w]
    rw [Real.exp_neg, Real.exp_log (div_pos (hz pivot) (hz i)), inv_div,
      mul_div_cancel₀ _ (hz pivot).ne']
  have hgood (k : Fin 8) : sdMomentRayGood
      (sdCertifiedSoftRay o (d.2.2.getD k.val 0)) den center shift = true :=
    sd_softRayMarginCheck_sound _ (sd_certifiedSoftRay_margin o _) g j bump state open₃ open₄ ha
  have hh := sd_softMomentRatio_le_sector o den center shift A y hy d hcheck hgood z h₈ h₁ hx
  rwa [hsum] at hh

/-- The number of factors in the radial term is in the convergent degree range. -/
theorem sd_admissible_softMoment_degrees (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true) :
    let den := sdMomentDenom g j bump
    let center := sdMomentCenter g j bump state open₃ open₄
    let shift := sdMomentShift g j bump state
    center.length % 2 = 0 ∧ den.length ≤ 8 + center.length + shift.length ∧
      0 < den.length - 6 - center.length / 2 := by
  intro den center shift
  have hc := sd_softRayMarginCheck_sound _ (sd_certifiedSoftRay_margin false 0)
    g j bump state open₃ open₄ ha
  change sdMomentRayGood _ den center shift = true at hc
  simp only [sdMomentRayGood, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [sdMomentAdmissible, Bool.and_eq_true, beq_iff_eq] at ha
  exact ⟨ha.2, hc.1.1, hc.1.2⟩

/-- Sparse parameter polynomials are continuous. -/
theorem sd_softEval_continuous (P : SdSoftTerms) : Continuous (sdSoftEval P) := by
  induction P with
  | nil => exact continuous_const
  | cons t ts ih =>
    change Continuous (fun z : Fin 8 → ℝ => (t.1 : ℝ) * (t.2.map z).prod + sdSoftEval ts z)
    refine (continuous_const.mul ?_).add ih
    induction t.2 with
    | nil => exact continuous_const
    | cons i l hl => exact (continuous_apply i).mul hl

/-- Applying the grouped estimate to the original coordinates uses the
multiplicity of every row in the denominator. -/
theorem sd_integrableOn_softMomentRatio {n : ℕ} (hn : 0 < n)
    (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (state : Fin 4 → Fin 3) (open₃ open₄ : Bool)
    (ha : sdMomentAdmissible g j bump state open₃ open₄ = true)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c)
    (hden : List.ofFn c = sdMomentDenom g j bump) :
    IntegrableOn (fun x =>
      sdSoftMomentRatio o (sdMomentDenom g j bump)
        (sdMomentCenter g j bump state open₃ open₄) (sdMomentShift g j bump state)
        (mergeWeights c (simplexPoint x))) (simplexSet n) := by
  let den := sdMomentDenom g j bump
  let cent := sdMomentCenter g j bump state open₃ open₄
  let sh := sdMomentShift g j bump state
  let C := sdSoftMomentConstant o den cent sh
  have hC : 0 ≤ C := sd_softMomentConstant_nonneg o den cent sh
  let F (x : Fin n → ℝ) := sdSoftMomentRatio o den cent sh (mergeWeights c (simplexPoint x))
  have hme : Measurable F := by
    have hZ : Continuous (fun x : Fin n → ℝ => mergeWeights c (simplexPoint x)) := by
      refine continuous_pi fun i => ?_
      unfold mergeWeights
      exact continuous_finsetSum _ fun k _ => QED.Integration.TwoLoop.continuous_simplexPoint k
    unfold F sdSoftMomentRatio
    have hP (P : SdSoftTerms) : Measurable (fun x : Fin n → ℝ =>
        sdSoftEval P (mergeWeights c (simplexPoint x))) :=
      ((sd_softEval_continuous P).comp hZ).measurable
    have hcent (L : List (Fin 8)) : Measurable (fun x : Fin n → ℝ =>
        (L.map fun i => Real.sqrt
          |sdSoftEval (sdSoftHTerms o i) (mergeWeights c (simplexPoint x))|).prod) := by
      induction L with
      | nil => exact measurable_const
      | cons i L ih => exact
        (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp (hP _))).mul ih
    have hsh (L : List (Fin 8)) : Measurable (fun x : Fin n → ℝ =>
        (L.map fun i =>
          |sdSoftEval (sdSoftSTerms o i) (mergeWeights c (simplexPoint x))|).prod) := by
      induction L with
      | nil => exact measurable_const
      | cons i L ih => exact (continuous_abs.measurable.comp (hP _)).mul ih
    exact ((hcent cent).mul (hsh sh)).div (((hP _).pow_const _).mul ((hP _).pow_const _))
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
  have hpow : 0 ≤ F x := by
    unfold F sdSoftMomentRatio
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
  rw [Real.norm_of_nonneg hpow]
  refine (sd_softMomentRatio_le_simplex o g j bump state open₃ open₄ ha Z hZ hs p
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

end QED.ChainProof.SetDWard

end
