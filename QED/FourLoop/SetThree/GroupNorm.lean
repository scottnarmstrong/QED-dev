/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.GroupValue
public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.ChainProof.SetECrossDom
import QED.ChainProof.SetECrossAsm
import QED.ChainProof.SetEFinal
import QED.ChainProof.SetEOpen
import QED.ChainProof.SetERegIntBare
import QED.ThreeLoopE.SetECtDensCont
import QED.ThreeLoopE.SetEI1Open
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The normalization of the density: three loops

`constantIII_mul_integral`: with the weight `1` in place of the weight of the dressed photon, the
integral in `coefficientIII` is the coefficient `a1SixSetE` of the three-loop vertex without
electron loops. So the density and its constant are normalized as in the three-loop theorem. This
says nothing about the photon with the vacuum polarization.
-/

public section

open MeasureTheory Filter Topology
open QED.WickModel (Params)
open QED.ThreeLoopE QED.DimReg QED.DimReg.DilVal
open QED.ThreeLoopE.SetECert
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj
open QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom

namespace QED.FourLoop.SetThree

/-- **Three loops at fixed regulators.** The sum of the ten families and of the counterterms is the
integral of the density with the regulated propagators in the three photons. -/
theorem threeLoop_regulated (P : Params) (hP : IsCtDensity P ctDens) {mγ Λ : ℝ} (h0 : 0 < mγ)
    (h1 : mγ < Λ) (h2 : mγ < 2 * P.m) :
    ∑ f, (aSetE P f mγ Λ : ℂ) + ctCoeff P mγ Λ = constantIII * ∫ a in orth (Fin 3),
      (QED.ThreeLoopE.SetEShp.setERegulator Finset.univ P.m (mγ, Λ) a : ℂ) *
        crossB ctDens 4 a := by
  have hi : IntegrableOn (fun a => (QED.ThreeLoopE.SetEShp.setERegulator Finset.univ P.m
      (mγ, Λ) a : ℂ) * crossB ctDens 4 a) (orth (Fin 3)) := by
    refine Integrable.mono' crossB_four_photonLog_integrable
      ((Complex.measurable_ofReal.comp (QED.ThreeLoopE.SetEShp.measurable_setERegulator _ _ _)
        ).aestronglyMeasurable.mul measurable_crossB_four.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      ((QED.ThreeLoopE.SetEShp.norm_setERegulator_le _ _ _ fun i _ => mem_orth.1 ha i).trans
        (one_le_photonLog a)) (norm_nonneg _)
  have h3 := hasVal_crossB (fun s a => by rw [reg_perm]) (hasVal_model (bareRegInt P) h0 h1 h2)
    (.of_integrableOn (hP.integrable _ _ h0 h1 h2))
  rw [(HasVal.of_integrableOn hi).unique h3, mul_add, constantIII_eq, ← hP.model _ _ h0 h1 h2,
    ← Finset.mul_sum, QED.ThreeLoopE.SetEShp.setEConst_four, ← mul_assoc]
  norm_num

/-- The density has one integrable majorant near `d = 4` and converges to its value there. -/
theorem crossDominated_ctDens : CrossDominated ctDens := by
  obtain ⟨r, hr, Q, hQ, h⟩ := crossB_photonLog_dominated
  refine ⟨⟨r, hr, Q, hQ, h.mono fun a h d hd h4 h5 => ?_⟩,
    ae_restrict_of_forall_mem measurableSet_orth (tendsto_crossB tendsto_ctDens_irrNearNeg)⟩
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_photonLog a)).trans (h d hd h4 h5)

/-- The three-loop value at fixed regulators tends to `a1SixSetE`. -/
theorem tendsto_threeLoop (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    Tendsto (fun r : ℝ × ℝ => ∑ f, (aSetE P f r.1 r.2 : ℂ) + ctCoeff P r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (QED.ThreeLoop.a1SixSetE : ℂ)) := by
  have h := (QED.ChainProof.SetECross.tendsto_remainders_of_cross (fin := fun _ : Fin 10 => 0)
    (rm := fun f x y => (aSetE P f x y : ℂ)) (ct := fun x y => (ctCoeff P x y : ℂ))
    (rd := crossDr (setETargetValue f3c f3cTarget f3cJ))
    (dr := crossDr (setETargetValue f3c f3cTarget f3cJ)) (N := setENorm) irrNearNeg_le
    (tendsto_cross hm crossDominated_ctDens (bareRegInt P) (isCtDensity_ctDens P he) hasValC_f3cJ)
    (fun f => by simp) crossDr_assembly i1PInt_zero continuousAt_setENorm setENorm_zero).1
  simpa only [Complex.ofReal_zero, Finset.sum_const_zero, sub_zero] using h

/-- The integral with the regulated propagators tends to the integral of the density. -/
theorem tendsto_regulated_integral {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r : ℝ × ℝ => ∫ a in orth (Fin 3),
      (QED.ThreeLoopE.SetEShp.setERegulator Finset.univ m r a : ℂ) * crossB ctDens 4 a)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 ((∫ a in orth (Fin 3), densityIII a : ℝ) : ℂ)) := by
  have h := tendsto_integral_mul_crossB (l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) (C := 1)
    (w := QED.ThreeLoopE.SetEShp.setERegulator Finset.univ m) (W := fun _ => 1)
    (.of_forall fun x => (QED.ThreeLoopE.SetEShp.measurable_setERegulator Finset.univ m
      x).aestronglyMeasurable)
    (.of_forall fun x => (ae_restrict_mem measurableSet_orth).mono fun a ha => by
      rw [one_mul]
      exact (QED.ThreeLoopE.SetEShp.norm_setERegulator_le _ _ _ fun i _ => mem_orth.1 ha i).trans
        (one_le_photonLog a))
    ((ae_restrict_mem measurableSet_orth).mono fun a ha =>
      QED.ThreeLoopE.SetEShp.tendsto_setERegulator Finset.univ hm fun i _ => mem_orth.1 ha i)
  have e : ∫ a in orth (Fin 3), ((1 : ℝ) : ℂ) * crossB ctDens 4 a =
      ((∫ a in orth (Fin 3), densityIII a : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_orth fun a ha => ?_
    simp only [Complex.ofReal_one, one_mul]
    exact (ofReal_densityIII ha).symm
  rwa [e] at h

/-- **Three loops.** The integral of the density with the weight `1` is the coefficient of the
three-loop vertex without electron loops. -/
theorem constantIII_mul_integral :
    constantIII * ∫ a in orth (Fin 3), densityIII a = QED.ThreeLoop.a1SixSetE := by
  obtain ⟨P, he, hm⟩ : ∃ P : Params, P.e ≠ 0 ∧ 0 < P.m :=
    ⟨⟨1, 0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 0, 0⟩, one_ne_zero, one_pos⟩
  have h1 := tendsto_threeLoop P he hm
  have h2 := (tendsto_regulated_integral hm).const_mul (constantIII : ℂ)
  have h3 := tendsto_nhds_unique (h1.congr' ((eventually_reg hm).mono fun x hx =>
    threeLoop_regulated P (isCtDensity_ctDens P he) hx.1 hx.2.1 hx.2.2)) h2
  rw [← Complex.ofReal_mul] at h3
  exact (Complex.ofReal_injective h3).symm

end QED.FourLoop.SetThree

end
