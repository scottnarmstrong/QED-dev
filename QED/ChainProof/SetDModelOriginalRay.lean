/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelOriginalParent
public import QED.ChainProof.SetDModelPhysicalWord
public import QED.ChainProof.SetDModelLiftedOrthant
import QED.ChainProof.SetDModelLiftedChoiceMeasurable
import QED.ChainProof.SetDWardParamEuclidean

/-!
# Grouping the physical word's Schwinger ray

The original word is first grouped on the simplex. Each repeated
Schwinger coordinate supplies its factorial-normalized weight.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Set Filter
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdRaisedDirection)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

/-- The soft affine numerator before centered reflection. -/
@[expose] noncomputable def sdModelSoftRawNumerator (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∏ i, (sdSoftWordConst w z i + sdSoftWordLinear w ℓ i)

/-- The normalized ray moment of the original word on grouped parameters. -/
@[expose] noncomputable def sdModelOriginalSoftRay (w : SdSoftWord) (K : ℂ) (t : ℝ)
    (z : Fin 8 → ℝ) : ℂ :=
  ((Real.pi : ℂ) ^ 6)⁻¹ *
    ∫ ℓ, K * ((sdModelSoftRawNumerator w z ℓ + sdModelSoftRawNumerator w z (-ℓ)) / 2) *
      exp (-(sdModelSoftCenteredDen w z ℓ * t : ℝ))

private theorem originalSoftRay_measurable (w : SdSoftWord) (K : ℂ) (t : ℝ) :
    Measurable (sdModelOriginalSoftRay w K t) := by
  let N (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := sdModelSoftRawNumerator w q.1 q.2
  let R (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := (q.1, -q.2)
  have hN : Measurable N := sdModel_measurable_softRawNumerator w
  have hR : Measurable R := measurable_fst.prodMk measurable_snd.neg
  have hQ : Continuous (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix (sdSoftAlpha w.o) q.1) q.2) := by
    simp_rw [sd_euclQuad_eq_weighted_lineSquares]
    fun_prop
  have hV : Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) q.1) :=
    (sdModel_measurable_softV w.o w.m w.M).comp measurable_fst
  have hD : Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelSoftCenteredDen w q.1 q.2) := hQ.measurable.add hV
  let F (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := K * ((N q + N (R q)) / 2) *
    exp (-(sdModelSoftCenteredDen w q.1 q.2 * t : ℝ))
  have hF : Measurable F := (measurable_const.mul
    ((hN.add (hN.comp hR)).div_const _)).mul
      (continuous_exp.measurable.comp
        ((continuous_ofReal.measurable.comp (hD.mul_const t)).neg))
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

private theorem normalizedRay_eq_soft {n : ℕ} (w : SdSoftWord) (K : ℂ)
    (c : Fin (n + 1) → Fin 8) (P : MvPolynomial (Fin 3 × Fin 4) ℂ)
    (x : Fin n → ℝ) (t : ℝ)
    (hEval : ∀ ℓ, eval (fun j => wickArg ℓ j -
      (loopParamShift (sdSoftAlpha w.o ∘ c) (sdSoftOffset w.m ∘ c) x j.1 j.2 : ℂ)) P =
        K * sdModelSoftRawNumerator w (mergeWeights c (simplexPoint x)) ℓ) :
    sdModelNormalizedRayMoment 3 volume
      (sdModelParamDenominator (sdSoftAlpha w.o ∘ c) (sdSoftOffset w.m ∘ c)
        (sdSoftMass w.m w.M ∘ c))
      (sdEvenWickNumerator (sdSoftAlpha w.o ∘ c) (sdSoftOffset w.m ∘ c) P) x t =
      sdModelOriginalSoftRay w K t (mergeWeights c (simplexPoint x)) := by
  simp only [sdModelNormalizedRayMoment, sdModelOriginalSoftRay, sdModelParamDenominator,
    sdEvenWickNumerator, hEval, sd_symanzikMatrix_merge, sd_symanzikV_merge,
    sdModelSoftCenteredDen, ← mul_add, mul_div_assoc]

private theorem nine_eval (w : SdSoftWord) (hb : w.bump = false) (hρ : w.ρ ≠ 0)
    (K : ℂ) (x : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    let c := sdSoftClass w.g
    let a := sdSoftAlpha w.o ∘ c
    let p := sdSoftOffset w.m ∘ c
    let R := sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some false) w.j w.rs
    eval (fun j => wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ)) (sdProductPoly a p R K) =
      K * sdModelSoftRawNumerator w (mergeWeights c (simplexPoint x)) ℓ := by
  intro c a p R
  rw [sd_productPoly_eval, sdModelSoftRawNumerator, ← sd_softWordLine_prod w hρ]
  simp only [hb]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  refine congrArg (fun q => eval q _) ?_
  funext μ
  exact sd_softComplexLine_eq c w.o w.m x ℓ i μ

private theorem ten_eval (w : SdSoftWord) (hb : w.bump = true) (hρ : w.ρ ≠ 0)
    (K : ℂ) (x : Fin 9 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    let c := sdSoftRepeatClass w.g w.j
    let a := sdSoftAlpha w.o ∘ c
    let p := sdSoftOffset w.m ∘ c
    let R := sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some true) w.j w.rs
    eval (fun j => wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ))
        (sdProductPoly a p (Fin.snoc R 1) K) =
      K * sdModelSoftRawNumerator w (mergeWeights c (simplexPoint x)) ℓ := by
  intro c a p R
  rw [sd_productPoly_eval, sdModelSoftRawNumerator, ← sd_softWordLine_prod w hρ,
    Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, map_one, mul_one, hb]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  refine congrArg (fun q => eval q _) ?_
  funext μ
  have hh := sd_softComplexLine_eq c w.o w.m x ℓ i.castSucc μ
  change sdComplexLine a p (fun j => wickArg ℓ j - (loopParamShift a p x j.1 j.2 : ℂ))
    i.castSucc μ = _ at hh
  simpa only [c, sdSoftRepeatClass, sdParamRepeat, Fin.snoc_castSucc, sdSoftWordLine] using hh

/-- The repeated-angle physical ray equals its collapsed factorial-weighted ray. -/
theorem sdModel_physicalWordRay_eq_grouped (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hρ : w.ρ ≠ 0) (K : ℂ) :
    sdModelPhysicalWordRay w K =
      (I ^ 3 * (Real.pi : ℂ) ^ 6) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (7 + (sdModelOriginalCopies w.g w.j w.bump).length) *
          ∫ x in simplexSet 7,
            sdModelWeight (fun i => (sdModelOriginalCopies w.g w.j w.bump).count i + 1)
              (simplexPoint x) * sdModelOriginalSoftRay w K t (simplexPoint x) := by
  have ha := sd_softAlpha_class w.o w.g
  have hp : sdParamOffsets w.g (restMomentum 1) 0 = sdSoftOffset w.m ∘ sdSoftClass w.g := by
    rw [hm, sd_softOffset_class]
  have hmass : sdParamMasses 0 1 1 = sdSoftMass w.m w.M ∘ sdSoftClass w.g := by
    rw [hm, hM, sd_softMass_class]
  have hR (b : Bool) :
      sdParamWordPoly 1 1 (sdRaisedDirection w.ρ) false w.g (some b) w.j w.rs =
        sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some b) w.j w.rs := by
    rw [hm, hM]
  cases hb : w.bump
  · have h (x : Fin 8 → ℝ) (t : ℝ) :=
      normalizedRay_eq_soft w K (sdSoftClass w.g) _ x t (nine_eval w hb hρ K x)
    simp only [sdModelPhysicalWordRay, hb, Bool.false_eq_true, ite_false, ha, hp, hmass, hR]
    simp_rw [h]
    have hmerge (t : ℝ) := sdModel_integral_simplex_collapsePerm (m := 7)
      (sdModelOriginalCopies w.g w.j false) (sdSoftClass w.g)
      (sdModel_originalClass_perm_nine w.g w.j) (sdModelOriginalSoftRay w K t)
      (originalSoftRay_measurable w K t)
    congr 1
    exact integral_congr_ae (.of_forall fun t =>
      congrArg (fun z : ℂ => (t : ℂ) ^ 8 * z) (hmerge t))
  · have h (x : Fin 9 → ℝ) (t : ℝ) :=
      normalizedRay_eq_soft w K (sdSoftRepeatClass w.g w.j) _ x t (ten_eval w hb hρ K x)
    simp only [sdModelPhysicalWordRay, hb, ite_true, ha, hp, hmass, hR,
      sd_softRepeatClass_map]
    simp_rw [h]
    have hmerge (t : ℝ) := sdModel_integral_simplex_collapsePerm (m := 7)
      (sdModelOriginalCopies w.g w.j true) (sdSoftRepeatClass w.g w.j)
      (sdModel_originalClass_perm_ten w.g w.j) (sdModelOriginalSoftRay w K t)
      (originalSoftRay_measurable w K t)
    congr 1
    exact integral_congr_ae (.of_forall fun t =>
      congrArg (fun z : ℂ => (t : ℂ) ^ 9 * z) (hmerge t))

end QED.ChainProof.SetDModel
