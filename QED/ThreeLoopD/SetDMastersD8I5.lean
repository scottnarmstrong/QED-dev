/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I5Sector
public import QED.ThreeLoopD.SetDMastersI5Def
import QED.ThreeLoopD.SetDMastersD8I5Schwinger
import QED.ThreeLoopD.SetDMastersD8I8Radial
import QED.ThreeLoopD.SetDMastersI5Bound
import QED.ThreeLoopD.SetDMastersI5Small
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Identification of the I₅ master

On the positive part of the small disk the Schwinger integral
is the absolutely convergent unsubtracted master. The two
meromorphic germs therefore agree at nearby nonreal dimensions.
-/

public section

open Complex Filter Metric MeasureTheory Set Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont

namespace QED.ThreeLoopD

private theorem i5Asym_integral {ε : ℂ} (ha : 0 < ε.re) :
    IntegrableOn (i5Asym ε) (Ioi 1) ∧
      (∫ t in Ioi (1 : ℝ), i5Asym ε t) = i5Tail ε := by
  let c := i13Al0 ε / ε / (1 - 2 * ε)
  let d := i13Al0 ε / ε * i13G ε
  obtain ⟨h₁, e₁⟩ := d8_integral_tail_power
    (p := -1 - 2 * ε) (by norm_num [sub_re, mul_re]; linarith) c
  obtain ⟨h₂, e₂⟩ := d8_integral_tail_power
    (p := -1 - 3 * ε) (by norm_num [sub_re, mul_re]; linarith) d
  have he (t : ℝ) : i5Asym ε t = c * (t : ℂ) ^ (-1 - 2 * ε) - d * (t : ℂ) ^ (-1 - 3 * ε) := by
    unfold i5Asym c d
    ring
  refine ⟨(h₁.sub h₂).congr_fun (fun t _ => (he t).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => he t), integral_sub h₁ h₂, e₁, e₂,
    show -1 - 2 * ε + 1 = -(2 * ε) by ring, show -1 - 3 * ε + 1 = -(3 * ε) by ring,
    neg_div_neg_eq (1 : ℂ) (2 * ε), neg_div_neg_eq (1 : ℂ) (3 * ε)]
  unfold i5Tail c d
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem i5T_eq_radial {ε : ℂ} (ha : 0 < ε.re)
    (hi : IntegrableOn (fun t => i5RemInt1 t ε) (Ioi 0)) :
    i5T ε = ∫ t in Ioi (0 : ℝ), i5RemInt1 t ε := by
  obtain ⟨hA, he⟩ := i5Asym_integral ha
  have h₁ : IntegrableOn (fun t => i5RemInt1 t ε) (Ioo 0 1) :=
    hi.mono_set Ioo_subset_Ioi_self
  have h₂ := hi.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  rw [d8_integral_split_radial h₁ h₂]
  unfold i5T i5Rem
  change i5Tail ε + ((∫ t in Ioo (0 : ℝ) 1, i5RemInt1 t ε) +
    ∫ t in Ioi (1 : ℝ), (i5RemInt1 t ε - i5Asym ε t)) = _
  rw [integral_sub h₂ hA, he]
  ring

private theorem i5_normalize (ε : ℂ) :
    setDMasterI5 ε = Gamma ε * Gamma (1 + ε) / Gamma (2 - ε) * i5T ε / Gamma (1 + ε) ^ 3 := by
  simp only [setDMasterI5, lr96I5, lr96C, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem i5_meromorphicAt_Rem : MeromorphicAt i5Rem 0 := by
  obtain ⟨C, hC⟩ := norm_i5RemInt2_le
  obtain ⟨R, hR, hEq⟩ := hasTruncLaurent_i5Rem_coeff_of_bound₂
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(119 / 100 : ℝ) < -1) one_pos).const_mul C) hC
  have hP : AnalyticAt ℂ (fun z : ℂ => ∑ k ∈ Finset.range 3, i5RemCoeff k * z ^ k) 0 :=
    Finset.analyticAt_fun_sum _ (fun k _ => by fun_prop)
  have hZ : AnalyticAt ℂ (fun z : ℂ => z ^ (3 : ℕ)) 0 := by fun_prop
  change i5Rem =ᶠ[𝓝[≠] (0 : ℂ)]
    (fun z => (∑ k ∈ Finset.range 3, i5RemCoeff k * z ^ k) + z ^ (3 : ℕ) * R z) at hEq
  exact (hP.add (hZ.mul hR)).meromorphicAt.congr hEq.symm

private theorem i5_gamma_meromorphic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    MeromorphicAt (fun z => Gamma (f z)) 0 :=
  (Meromorphic.Gamma _).comp_analyticAt hf

private theorem i5_meromorphicAt_T : MeromorphicAt i5T 0 := by
  have g : MeromorphicAt i13G 0 := by
    exact ((i5_gamma_meromorphic (f := fun z => 1 - z) (by fun_prop)).pow 2).div
      (i5_gamma_meromorphic (f := fun z => 1 - 2 * z) (by fun_prop))
  have h₂ : MeromorphicAt (fun z : ℂ => 1 - 2 * z) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => 1 - 2 * z) 0 by fun_prop).meromorphicAt
  have h₃ : MeromorphicAt (fun z : ℂ => (2 : ℂ) * z) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) * z) 0 by fun_prop).meromorphicAt
  have h₄ : MeromorphicAt (fun z : ℂ => (3 : ℂ) * z) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => (3 : ℂ) * z) 0 by fun_prop).meromorphicAt
  have hA : MeromorphicAt i13Al0 0 := g.div h₂
  exact (hA.div (MeromorphicAt.id _) |>.mul
    (((MeromorphicAt.const 1 _).div (h₂.mul h₃)).sub (g.div h₄))).add i5_meromorphicAt_Rem

private theorem i5_meromorphicAt_master : MeromorphicAt setDMasterI5 0 := by
  rw [show setDMasterI5 = _ from funext i5_normalize]
  have hΓ := i5_gamma_meromorphic (f := fun z => 1 + z) (by fun_prop)
  exact ((((Meromorphic.Gamma _).mul hΓ).div
    (i5_gamma_meromorphic (f := fun z => 2 - z) (by fun_prop))).mul
      i5_meromorphicAt_T).div (hΓ.pow 3)

private theorem i5Physical_eq_master {ε : ℂ} (ha : 0 < ε.re) (hb : ‖ε‖ < 1 / 40) :
    setDMasterI5 ε = d8UnitVal d8I5Sector ε / Gamma (1 + ε) ^ 3 := by
  have h := d8_i5Schwinger_eq_radial ha hb
  rw [i5_normalize, (d8_i5_eq_schwinger ha ((re_le_norm ε).trans_lt hb)).2,
    h.2, i5T_eq_radial ha h.1]

/-- Near zero, at irrational dimensions, I₅ agrees with its normalized val8 value. -/
theorem setDMasterI5_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), TwoLoopSESector.Irr (4 - 2 * ε) →
      setDMasterI5 ε = setDVal8Normalized SetDCertFull.sdM5.1 ε := by
  let G (ε : ℂ) := d8UnitVal d8I5Sector ε / Gamma (1 + ε) ^ 3
  have hG : MeromorphicAt G 0 :=
    (meromorphicAt_d8UnitVal d8I5Sector (d8_i5_reGt (by norm_num))).div
      ((i5_gamma_meromorphic (f := fun z => 1 + z) (by fun_prop)).pow 3)
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_zero] using
        (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h : (0 : ℝ) < r := hr
      simpa only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero] using h.ne'
  have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), setDMasterI5 z = G z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 40))]
      with r hr hB
    change 0 < r at hr
    apply i5Physical_eq_master (by simpa using hr)
    simpa only [mem_ball, dist_zero_right, norm_real] using hB
  have he := (i5_meromorphicAt_master.frequently_eq_iff_eventuallyEq hG).mp hf
  filter_upwards [he,
    nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40))] with z hz hB hd
  change setDMasterI5 z = d8UnitVal d8I5Sector z / Gamma (1 + z) ^ 3 at hz
  have hre : |z.re| < 1 / 2 := (abs_re_le_norm z).trans_lt
    ((by simpa only [mem_ball, dist_zero_right] using hB : ‖z‖ < 1 / 40).trans (by norm_num))
  rw [d8_i5_eq_val8_of_irr hre hd] at hz
  exact hz

/-- Near zero, at nonreal dimensions, I₅ agrees with its normalized val8 value. -/
theorem setDMasterI5_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI5 ε = setDVal8Normalized SetDCertFull.sdM5.1 ε :=
  eventually_nonreal_of_irr setDMasterI5_eq_val8Normalized_of_irr

end QED.ThreeLoopD
