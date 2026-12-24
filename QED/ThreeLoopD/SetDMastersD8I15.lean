/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I15Continuation
import QED.ThreeLoopD.SetDMastersD8I15Analytic
import QED.ThreeLoopD.SetDMastersI15Analytic

/-!
# Identification of the I₁₅ master

On the positive strip the sunrise integral furnishes a meromorphic
representation of the master. Its overlap with the subtracted
representation determines the continued germ at zero.
-/

public section

open Complex Filter Metric Set Topology QED.DimReg

namespace QED.ThreeLoopD

private theorem i15_normalize (ε : ℂ) :
    setDMasterI15 ε = Gamma (ε - 1) * (Gamma (2 * ε - 1) * i15T ε) / Gamma (1 + ε) ^ 3 := by
  simp only [setDMasterI15, lr96I15, lr96C, lr96LoopFactor_four_sub, mul_pow]
  have h : tadpole 1 1 (4 - 2 * ε) = Gamma (ε - 1) := by
    simp [tadpole]
    congr 1
    ring
  rw [h]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem i15_meromorphic_disk {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    MeromorphicAt setDMasterI15 ε := by
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) : MeromorphicAt (fun z => Gamma (f z)) ε :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  have b {f h : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) (hh : AnalyticAt ℂ h ε) :
      MeromorphicAt (fun z => i9Beta (f z) (h z)) ε :=
    ((g hf).mul (g hh)).div (g (hf.add hh))
  have h₁ := b (f := id) (h := id) analyticAt_id analyticAt_id
  have h₂ := b (f := fun z => 1 - z) (h := fun z => 1 - z) (by fun_prop) (by fun_prop)
  have hK := (analyticOnNhd_i15K ε hε).meromorphicAt
  have hT : MeromorphicAt i15T ε :=
    ((h₁.div ((show AnalyticAt ℂ (fun z : ℂ => 1 - z) ε by fun_prop).meromorphicAt)).add
      (h₂.div (MeromorphicAt.id _))).add hK
  rw [show setDMasterI15 = _ from funext i15_normalize]
  exact ((g (f := fun z => z - 1) (by fun_prop)).mul
    ((g (f := fun z => 2 * z - 1) (by fun_prop)).mul hT)).div
    ((g (f := fun z => 1 + z) (by fun_prop)).pow 3)

private noncomputable def i15Positive (ε : ℂ) : ℂ :=
  Gamma (ε - 1) * (Gamma (2 * ε - 1) * i15Feyn ε) / Gamma (1 + ε) ^ 3

private theorem i15Positive_meromorphic {ε : ℂ} (he : 0 < ε.re) :
    MeromorphicAt i15Positive ε := by
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) : MeromorphicAt (fun z => Gamma (f z)) ε :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  exact ((g (f := fun z => z - 1) (by fun_prop)).mul
    ((g (f := fun z => 2 * z - 1) (by fun_prop)).mul
      (analyticAt_i15Feyn_of_pos he).meromorphicAt)).div
    ((g (f := fun z => 1 + z) (by fun_prop)).pow 3)

private noncomputable def i15Glued (ε : ℂ) : ℂ :=
  if 0 < ε.re then i15Positive ε else setDMasterI15 ε

private theorem i15Glued_disk {ε : ℂ} (hε : ε ∈ ball (0 : ℂ) (1 / 40)) :
    i15Glued ε = setDMasterI15 ε := by
  unfold i15Glued
  split_ifs with h
  · have hre := re_le_norm ε
    rw [mem_ball, dist_zero_right] at hε
    rw [i15Positive, i15_normalize, i15T_eq_i15Feyn h (by linarith)]
  · rfl

/-- Near zero, at irrational dimensions, I₁₅ agrees with its normalized val8 value. -/
theorem setDMasterI15_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), TwoLoopSESector.Irr (4 - 2 * ε) →
      setDMasterI15 ε = setDVal8Normalized SetDCertFull.sdM15.1 ε := by
  let B := ball (0 : ℂ) (1 / 40)
  let P : Set ℂ := {z | 0 < z.re ∧ z.re < 13 / 20}
  let U := B ∪ P
  let V : Set ℂ := {z | |z.re - 5 / 8| < 1 / 40 ∧ z.im ≠ 0}
  let G (ε : ℂ) := d8I15PhysicalVal ε / Gamma (1 + ε) ^ 3
  have hPo : IsOpen P :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hPc : Convex ℝ P :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hX : ((1 / 80 : ℝ) : ℂ) ∈ B ∩ P := by
    norm_num [B, P, mem_ball, dist_zero_right, norm_real]
  have hU : IsPreconnected U :=
    IsPreconnected.union _ hX.1 hX.2 (convex_ball _ _).isPreconnected hPc.isPreconnected
  have hVU : V ⊆ U := by
    intro z hz
    have H := abs_sub_lt_iff.mp hz.1
    exact Or.inr ⟨by linarith [H.2], by linarith [H.1]⟩
  have hVo : IsOpen V := (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const).inter
    (continuous_im.isOpen_preimage _ isOpen_ne)
  have hVn : V.Nonempty := ⟨5 / 8 + I, by norm_num [V, add_re, div_ofNat_re, add_im, div_ofNat_im]⟩
  have hM : MeromorphicOn i15Glued U := by
    intro z hz
    rcases hz with hB | hP
    · refine (i15_meromorphic_disk hB).congr ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hB)] with w hw
      exact (i15Glued_disk hw).symm
    · refine (i15Positive_meromorphic hP.1).congr ?_
      filter_upwards [nhdsWithin_le_nhds (hPo.mem_nhds hP)] with w hw
      exact (ite_eq_left hw.1).symm
  have hG : MeromorphicOn G U := by
    intro z hz
    have hm : |z.re| < 13 / 20 := by
      rcases hz with hB | hP
      · change z ∈ ball (0 : ℂ) (1 / 40) at hB
        rw [mem_ball, dist_zero_right] at hB
        exact (abs_re_le_norm z).trans_lt (hB.trans (by norm_num))
      · rw [abs_of_pos hP.1]
        exact hP.2
    exact (meromorphicAt_d8I15PhysicalVal hm).div
      ((Meromorphic.Gamma _).comp_analyticAt
        (show AnalyticAt ℂ (fun w : ℂ => 1 + w) z by fun_prop) |>.pow 3)
  have he := eventuallyEq_nhdsNE_of_meromorphicOn hM hG hU hVU hVo hVn (fun z hz => by
    have hpos : 0 < z.re := by
      have h := (abs_sub_lt_iff.mp hz.1).2
      linarith
    change i15Glued z = d8I15PhysicalVal z / Gamma (1 + z) ^ 3
    rw [i15Glued, ite_eq_left hpos, d8I15PhysicalVal_eq_sunrise hz.1 hz.2]
    rfl) (Or.inl (mem_ball_self (by norm_num)))
  filter_upwards [he,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 40))] with z hz hB hd
  change i15Glued z = d8I15PhysicalVal z / Gamma (1 + z) ^ 3 at hz
  rw [i15Glued_disk hB] at hz
  have hre : |z.re| < 13 / 20 := (abs_re_le_norm z).trans_lt
    ((by simpa only [mem_ball, dist_zero_right] using hB : ‖z‖ < 1 / 40).trans (by norm_num))
  rw [d8I15PhysicalVal_eq_val8_of_irr hre hd] at hz
  exact hz

/-- Near zero, at nonreal dimensions, I₁₅ agrees with its normalized val8 value. -/
theorem setDMasterI15_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI15 ε = setDVal8Normalized SetDCertFull.sdM15.1 ε :=
  eventually_nonreal_of_irr setDMasterI15_eq_val8Normalized_of_irr

end QED.ThreeLoopD
