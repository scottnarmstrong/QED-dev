/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedWeighted
public import QED.ChainProof.SetDModelOrthantExchange
import QED.ChainProof.SetDModelLiftedChoiceMeasurable
import QED.ChainProof.SetDModelSchwingerScale
import QED.ChainProof.SetDWardParamEuclidean
import QED.ChainProof.SetDPhotonLimSimplex
import QED.DimReg.TwoLoopBridgeLP

/-!
# Absolute integrability of the lifted Schwinger moment

The factorial-weighted rational kernel on seven barycentric coordinates
is exchanged with the positive Laplace parameter. Ray homogeneity
produces the eight-coordinate Schwinger moment.
-/

public section

open Complex Matrix MeasureTheory Set Filter
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.ChengWu (openSimplex)
open QED.DimReg.LPChange (simplexPoint_pos)
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.DimReg (posOrthant)

namespace QED.ChainProof.SetDModel

/-- The regulator-free soft denominator after completion of the square. -/
@[expose] noncomputable def sdModelSoftCenteredDen (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℝ :=
  euclQuad (symanzikMatrix (sdSoftAlpha w.o) z) ℓ +
    symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z

/-- The filled numerator after centered reflection. -/
@[expose] noncomputable def sdModelLiftedEvenNumerator (w : SdSoftWord) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  (sdModelLiftedNumerator w z ℓ + sdModelLiftedNumerator w z (-ℓ)) / 2

/-- The unnormalized Gaussian weighted at the common model parent. -/
@[expose] noncomputable def sdModelLiftedMoment (w : SdSoftWord) (z : Fin 8 → ℝ) : ℂ :=
  sdModelWeight sdModelSoftParent z *
    ∫ ℓ, sdModelLiftedEvenNumerator w z ℓ * exp (-(sdModelSoftCenteredDen w z ℓ : ℂ))

private theorem softAlpha_span (o : Bool) (y : Fin 3 → ℝ)
    (hy : ∀ i, ∑ k, sdSoftAlpha o i k * y k = 0) : y = 0 := by
  have h₀ : y 0 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hy 0
  have h₁ : y 1 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hy 1
  have h₂ : y 2 = 0 := by
    simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hy 5
  funext k
  fin_cases k <;> assumption

private theorem softLineShift_ray (o : Bool) (z : Fin 8 → ℝ) {t : ℝ}
    (ht : t ≠ 0) (hA : symanzikU (sdSoftAlpha o) z ≠ 0) (i : Fin 8) :
    sdSoftLineShift o (t • z) i = sdSoftLineShift o z i := by
  have he := (sdModel_shift_ray_smul (sdSoftAlpha o) (sdSoftOffset 1) z ht hA).1
  have hp : (fun k => sdSoftOffset 1 k 0) = sdSoftTime := by
    funext k
    simp [sdSoftOffset]
  unfold energyShift at he
  rw [hp] at he
  simp only [sdSoftLineShift, he]

private theorem wordConst_ray (w : SdSoftWord) (z : Fin 8 → ℝ) {t : ℝ}
    (ht : t ≠ 0) (hA : symanzikU (sdSoftAlpha w.o) z ≠ 0) :
    sdSoftWordConst w (t • z) = sdSoftWordConst w z := by
  have hopen : sdSoftOpenConst w (t • z) = sdSoftOpenConst w z := by
    funext i
    rw [sdSoftOpenConst, sdSoftOpenConst, softLineShift_ray w.o z ht hA]
  have hclosed : sdSoftClosedConst w (t • z) = sdSoftClosedConst w z := by
    funext i
    simp only [sdSoftClosedConst, softLineShift_ray w.o z ht hA]
  simp only [sdSoftWordConst, hopen, hclosed]

private theorem evenNumerator_ray (w : SdSoftWord) (z : Fin 8 → ℝ) {t : ℝ}
    (ht : t ≠ 0) (hA : symanzikU (sdSoftAlpha w.o) z ≠ 0)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelLiftedEvenNumerator w (t • z) ℓ = sdModelLiftedEvenNumerator w z ℓ := by
  simp only [sdModelLiftedEvenNumerator, sdModelLiftedNumerator, wordConst_ray w z ht hA,
    sdModelClosedLiftFactor, softLineShift_ray w.o z ht hA]

private theorem parent_sum : (∑ i : Fin 8, (sdModelSoftParent i - 1)) = 6 := by
  decide +kernel

private theorem weight_ray (t : ℝ) (z : Fin 8 → ℝ) :
    sdModelWeight sdModelSoftParent (t • z) =
      (t : ℂ) ^ 6 * sdModelWeight sdModelSoftParent z := by
  simp only [sdModelWeight, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_pow]
  rw [← parent_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

private theorem simplexPoint_continuous : Continuous (simplexPoint : (Fin 7 → ℝ) → Fin 8 → ℝ) :=
  continuous_pi QED.Integration.TwoLoop.continuous_simplexPoint

private theorem softCenteredDen_measurable (w : SdSoftWord) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelSoftCenteredDen w q.1 q.2) := by
  have hQ : Continuous (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix (sdSoftAlpha w.o) q.1) q.2) := by
    simp_rw [sd_euclQuad_eq_weighted_lineSquares]
    fun_prop
  have hV : Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) q.1) :=
    (sdModel_measurable_softV w.o w.m w.M).comp measurable_fst
  exact hQ.measurable.add hV

private theorem liftedEvenNumerator_measurable (w : SdSoftWord) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdModelLiftedEvenNumerator w q.1 q.2) := by
  let F (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := sdModelLiftedNumerator w q.1 q.2
  let G (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := (q.1, -q.2)
  have hF : Measurable F := sdModel_measurable_liftedNumerator w
  have hG : Measurable G := measurable_fst.prodMk measurable_snd.neg
  exact (hF.add (hF.comp hG)).div_const _

private theorem softCenteredDen_pos_ae (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1) :
    ∀ᵐ q : (Fin 7 → ℝ) × (Fin 3 → Fin 4 → ℝ)
      ∂(volume.restrict (simplexSet 7)).prod volume,
      0 < sdModelSoftCenteredDen w (simplexPoint q.1) q.2 := by
  have hx : ∀ᵐ x ∂volume.restrict (simplexSet 7), ∀ i, 0 < simplexPoint x i :=
    (sd_simplexPoint_pos_ae (by decide : 0 < 7)).mono fun _ h => h.2
  have hD₀ : ∀ᵐ q : (Fin 7 → ℝ) × (Fin 3 → Fin 4 → ℝ)
      ∂(volume.restrict (simplexSet 7)).prod volume, ∀ i, 0 < simplexPoint q.1 i :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hx
  filter_upwards [hD₀] with q hz
  have hA := posDef_symanzikMatrix (sdSoftAlpha w.o) hz (softAlpha_span w.o)
  have hmass : 0 < w.m := by rw [hm]; norm_num
  have hmass' : w.m ≤ w.M := by rw [hm, hM]
  have hV := sd_softF_div_le_remainder w.o hmass hmass'
    _ (fun i => (hz i).le) hA.det_pos
  exact add_pos_of_nonneg_of_pos (sd_euclQuad_nonneg_of_posDef hA _)
    ((mul_pos (pow_pos hmass _) (div_pos
      (sd_softFTerms_eval_pos w.o _ hz) hA.det_pos)).trans_le hV)

/-- Joint lifted power counting implies absolute integrability of the
eight-coordinate common-parent Schwinger moment. -/
theorem sdModel_integrableOn_liftedMoment (w : SdSoftWord)
    (hm : w.m = 1) (hM : w.M = 1) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) :
    IntegrableOn (sdModelLiftedMoment w) (posOrthant 8) := by
  let D (x : Fin 7 → ℝ) := sdModelSoftCenteredDen w (simplexPoint x)
  let P (x : Fin 7 → ℝ) := sdModelLiftedEvenNumerator w (simplexPoint x)
  let W (x : Fin 7 → ℝ) := sdModelWeight sdModelSoftParent (simplexPoint x)
  let f (z : Fin 8 → ℝ) := ((Real.pi : ℂ) ^ 6)⁻¹ * sdModelLiftedMoment w z
  let Z (q : (Fin 7 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := (simplexPoint q.1, q.2)
  have hZ : Measurable Z :=
    (simplexPoint_continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hmD : Measurable (fun q : (Fin 7 → ℝ) × (Fin 3 → Fin 4 → ℝ) => D q.1 q.2) := by
    let F (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := sdModelSoftCenteredDen w q.1 q.2
    change Measurable (F ∘ Z)
    have hF : Measurable F := softCenteredDen_measurable w
    exact hF.comp hZ
  have hmP : Measurable (fun q : (Fin 7 → ℝ) × (Fin 3 → Fin 4 → ℝ) => P q.1 q.2) := by
    let F (q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ)) := sdModelLiftedEvenNumerator w q.1 q.2
    change Measurable (F ∘ Z)
    have hF : Measurable F := liftedEvenNumerator_measurable w
    exact hF.comp hZ
  have hmW : Measurable W :=
    Finset.measurable_prod _ fun i _ =>
      ((continuous_ofReal.measurable.comp ((continuous_apply i).measurable.comp
        simplexPoint_continuous.measurable)).pow_const _).div_const _
  have hD := softCenteredDen_pos_ae w hm hM
  have hi := sdModel_integrable_weightedLiftedEvenKernel w hm hM hslot hFlip
  have h := (sdModel_integral_orthantMoment_of_pos (m := 7) (n := 13) (by decide) (by decide)
    3 D P W f hD hmD hmP hmW hi ?_).1
  · have hπ : ((Real.pi : ℂ) ^ 6) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
    refine (h.const_mul ((Real.pi : ℂ) ^ 6)).congr (Eventually.of_forall fun x => ?_)
    change ((Real.pi : ℂ) ^ 6) * (((Real.pi : ℂ) ^ 6)⁻¹ * sdModelLiftedMoment w x) = _
    rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  · intro t ht x hx'
    have hA := (posDef_symanzikMatrix (sdSoftAlpha w.o) (simplexPoint_pos hx')
      (softAlpha_span w.o)).det_pos.ne'
    have ht' := (mem_Ioi.mp ht).ne'
    have hQ := sdModel_euclDenominator_ray_smul (sdSoftAlpha w.o) (sdSoftOffset w.m)
      (simplexPoint x) (sdSoftMass w.m w.M) ht' hA
    simp only [f, sdModelLiftedMoment, sdModelNormalizedRayMoment, W, P, D,
      evenNumerator_ray w _ ht' hA, sdModelSoftCenteredDen, hQ, ofReal_mul]
    rw [weight_ray]
    norm_num
    simp_rw [mul_comm (t : ℂ)]
    ring

end QED.ChainProof.SetDModel
