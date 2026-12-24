/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDIdentIntegrand
public import QED.ThreeLoopD.SetDMastersLaurent
import QED.DimReg.LPLiftAnalytic
import QED.DimReg.ThreeLoopVal8Rel
import QED.ThreeLoopD.SetDLiftLimit

/-!
# The value of the merged set (d) integral

Assume the domination `SdMergedDominated`. For nonreal coefficient dimension near four, the
merged integral is analytic in the regulator on a half-plane containing zero and agrees with the
certified combination of regulated face integrals at large real part, so its value at zero is the
combination of continued values. The nonreal limit at dimension four is `-3072` times the
Jegerlehner–Nyffeler constant.
-/

public section

open Complex Filter MeasureTheory Set Topology
open QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.LPLift
open QED.DimReg.TwoLoopSESector (Irr atRe halfPlane meromorphicOn_list_sum)
open QED.ThreeLoopD.SetDCert (lbl)
open QED.ThreeLoopD.SetDCertFull (sdTarget)
open QED.ThreeLoopD.SetDLift
open QED.ChainProof.SetDIdent

namespace QED.ChainProof.SetDModel

/-- At nonreal dimension near four the merged integral at zero regulator is the certified
combination of continued values. -/
private theorem integral_merged_nonreal {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ L : ℝ, ∃ g : (Fin 8 → ℝ) → ℝ, IntegrableOn g (posOrthant 8) ∧
      ∀ d₀ lam : ℂ, ‖d₀ - 4‖ < δ → -δ < lam.re → ‖lam‖ ≤ L → ∀ x ∈ posOrthant 8,
        ‖sdMergedIntegrand d₀ lam x‖ ≤ g x)
    {d : ℂ} (hd : d.im ≠ 0) (hd4 : ‖d - 4‖ < δ) :
    ∫ x in posOrthant 8, sdMergedIntegrand d 0 x =
      (sdTarget.map fun t => Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum := by
  have hirr : Irr d := fun q hq => hd (by simp [hq])
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  let C (l : ℂ) : ℂ := ((sdTarget ++ sdScaleless).map fun t =>
    Poly.eval d t.2 * Iline8 (toVec lbl.nProp t.1) d l).sum
  have hC : MeromorphicOn C halfPlane := meromorphicOn_list_sum _ fun t _ z hz =>
    analyticAt_const.meromorphicAt.mul (meromorphicOn_Iline8 _ d z hz)
  have hU : IsOpen {l : ℂ | -δ' < l.re} := isOpen_lt continuous_const continuous_re
  have hI : AnalyticOnNhd ℂ (fun l => ∫ x in posOrthant 8, sdMergedIntegrand d l x)
      {l : ℂ | -δ' < l.re} := by
    refine analyticOnNhd_integral_of_dominated hU
      (fun l _ => aestronglyMeasurable_merged d l) ?_ fun l₀ hl₀ => ?_
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx l _
      exact (differentiable_merged_regulator d hx).analyticAt l
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU l₀ hl₀
      obtain ⟨g, hg, hb⟩ := hdom (‖l₀‖ + r)
      refine ⟨r, hr, g, hg, fun l hl => ?_⟩
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
      have hre : -δ' < l.re := hball hl
      refine hb d l hd4 (by linarith [min_le_left δ 1]) ?_ x hx
      have h := norm_le_norm_add_norm_sub' l l₀
      have h' : ‖l - l₀‖ < r := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hl
      linarith
  have h1 : Tendsto C (𝓝[≠] 0) (𝓝 (∫ x in posOrthant 8, sdMergedIntegrand d 0 x)) :=
    tendsto_nhdsNE_of_eventuallyEq_atRe hδ' (min_le_right _ _) hC hI
      (eventually_integral_merged d)
  have h2 : Tendsto C (𝓝[≠] 0) (𝓝 ((sdTarget ++ sdScaleless).map fun t =>
      Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum) :=
    TwoLoopSESector.tendsto_list_sum _ fun t _ => tendsto_const_nhds.mul (tendsto_Iline8 _ hirr)
  rw [tendsto_nhds_unique h1 h2, List.map_append, List.sum_append, add_eq_left]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  rw [val8_sdScaleless hirr t ht, mul_zero]

/-- **The merged set (d) integral**, under the domination hypothesis. -/
theorem integral_sdMerged_eq (hdom : SdMergedDominated) :
    ∫ x in posOrthant 8, sdMergedIntegrand 4 0 x =
      -3072 * (QED.ThreeLoopD.a1SixSetDJN : ℂ) := by
  obtain ⟨δ, hδ, hdom⟩ := hdom
  have := nonreal_nhdsWithin_neBot
  let l := 𝓝[{d : ℂ | d.im ≠ 0}] (4 : ℂ)
  have hnear : ∀ᶠ d in l, ‖d - 4‖ < δ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (4 : ℂ) hδ)] with d hd
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hd
  obtain ⟨g, hg, hb⟩ := hdom 0
  have h1 : Tendsto (fun d => ∫ x in posOrthant 8, sdMergedIntegrand d 0 x) l
      (𝓝 (∫ x in posOrthant 8, sdMergedIntegrand 4 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun d => aestronglyMeasurable_merged d 0) ?_ hg ?_
    · filter_upwards [hnear] with d hd
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
      exact hb d 0 hd (by simpa using hδ) (by simp) x hx
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant 8)] with x hx
      exact ((continuous_merged_dimension hx).tendsto 4).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (tendsto_sdTargetSum_nonreal.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, hnear] with d hd hd4
  exact (integral_merged_nonreal hδ hdom hd hd4).symm

end QED.ChainProof.SetDModel
