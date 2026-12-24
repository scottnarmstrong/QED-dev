/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I8Sector
public import QED.ThreeLoopD.SetDMastersI8Def
import QED.ThreeLoopD.SetDMastersD8I8Radial
import QED.ThreeLoopD.SetDMastersD8I8Schwinger

/-!
# Identification of the I₈ master

The Schwinger and radial integrals agree on their common absolute strip.
The leading subtraction carries the identity to the meromorphic germ at zero.
-/

public section

open Complex Filter Metric Set Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont

namespace QED.ThreeLoopD

private theorem i8_normalize (ε : ℂ) :
    setDMasterI8 ε = Gamma ε ^ 2 / Gamma (2 - ε) * i8T ε / Gamma (1 + ε) ^ 3 := by
  simp only [setDMasterI8, lr96I8, lr96C, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem i8_gamma_meromorphic {ε : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) :
    MeromorphicAt (fun z => Gamma (f z)) ε :=
  (Meromorphic.Gamma _).comp_analyticAt hf

private theorem i8_master_meromorphic {ε : ℂ} (h : MeromorphicAt i8T ε) :
    MeromorphicAt setDMasterI8 ε := by
  rw [show setDMasterI8 = _ from funext i8_normalize]
  exact (((Meromorphic.Gamma ε).pow 2 |>.div
    (i8_gamma_meromorphic (f := fun z => 2 - z) (by fun_prop))).mul h).div
    ((i8_gamma_meromorphic (f := fun z => 1 + z) (by fun_prop)).pow 3)

/-- Near zero, at irrational dimensions, I₈ agrees with its normalized val8 value. -/
theorem setDMasterI8_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), TwoLoopSESector.Irr (4 - 2 * ε) →
      setDMasterI8 ε = setDVal8Normalized SetDCertFull.sdM8.1 ε := by
  let B := ball (0 : ℂ) (1 / 20)
  let P : Set ℂ := {z | 0 < z.re} ∩ ball 0 (1 / 2)
  let U := B ∪ P
  let V : Set ℂ := {z | z.re ∈ Ioo (9 / 25) (11 / 25)} ∩ ball 0 (1 / 2)
  let G (ε : ℂ) := d8UnitVal d8I8Sector ε / Gamma (1 + ε) ^ 3
  have hPc : Convex ℝ P := (convex_halfSpace_re_gt _).inter (convex_ball _ _)
  have hX : ((1 / 40 : ℝ) : ℂ) ∈ B ∩ P := by
    norm_num [B, P, mem_ball, dist_zero_right, norm_real]
  have hU : IsPreconnected U :=
    IsPreconnected.union _ hX.1 hX.2 (convex_ball _ _).isPreconnected hPc.isPreconnected
  have hVU : V ⊆ U := by
    intro z hz
    exact Or.inr ⟨(by norm_num : (0 : ℝ) < 9 / 25).trans hz.1.1, hz.2⟩
  have hVo : IsOpen V := (continuous_re.isOpen_preimage _ isOpen_Ioo).inter isOpen_ball
  have hVn : V.Nonempty :=
    ⟨((2 / 5 : ℝ) : ℂ), by norm_num [V, mem_ball, dist_zero_right, norm_real]⟩
  have hM : MeromorphicOn setDMasterI8 U := by
    intro z hz
    rcases hz with hB | hP
    · exact i8_master_meromorphic (d8_meromorphicAt_i8T_disk hB)
    · exact i8_master_meromorphic (d8_meromorphicAt_i8T_positive hP.1
        (by simpa only [mem_ball, dist_zero_right] using hP.2))
  have hG : MeromorphicOn G U := by
    intro z hz
    have hm : |z.re| < 1 / 2 := by
      rcases hz with hB | hP
      · change z ∈ ball (0 : ℂ) (1 / 20) at hB
        rw [mem_ball, dist_zero_right] at hB
        exact (abs_re_le_norm z).trans_lt (hB.trans (by norm_num))
      · exact (abs_re_le_norm z).trans_lt (by simpa only [mem_ball, dist_zero_right] using hP.2)
    exact (meromorphicAt_d8UnitVal d8I8Sector (d8_i8_reGt hm)).div
      ((i8_gamma_meromorphic (f := fun w => 1 + w) (by fun_prop)).pow 3)
  have he := eventuallyEq_nhdsNE_of_meromorphicOn hM hG hU hVU hVo hVn (fun z hz => by
    have hp : 1 / 3 < z.re := (by norm_num : (1 / 3 : ℝ) < 9 / 25).trans hz.1.1
    have hn : ‖z‖ < 1 / 2 := by simpa only [mem_ball, dist_zero_right] using hz.2
    change setDMasterI8 z = d8UnitVal d8I8Sector z / Gamma (1 + z) ^ 3
    rw [i8_normalize, (d8_i8_eq_schwinger hz.1).2, d8_i8Schwinger_eq_radial hp hn,
      d8_i8T_eq_radial hp hn]) (Or.inl (mem_ball_self (by norm_num)))
  filter_upwards [he,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 20))] with z hz hB hd
  change setDMasterI8 z = d8UnitVal d8I8Sector z / Gamma (1 + z) ^ 3 at hz
  have hre : |z.re| < 1 / 2 := (abs_re_le_norm z).trans_lt
    ((by simpa only [mem_ball, dist_zero_right] using hB : ‖z‖ < 1 / 20).trans (by norm_num))
  rw [d8_i8_eq_val8_of_irr hre hd] at hz
  exact hz

/-- Near zero, at nonreal dimensions, I₈ agrees with its normalized val8 value. -/
theorem setDMasterI8_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI8 ε = setDVal8Normalized SetDCertFull.sdM8.1 ε :=
  eventually_nonreal_of_irr setDMasterI8_eq_val8Normalized_of_irr

end QED.ThreeLoopD
