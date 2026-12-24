/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3BananaContinue
public import QED.ThreeLoopD.SetDMastersI12Def
import QED.ThreeLoopD.SetDMastersI3IdentifyI12Overlap
import QED.ThreeLoopD.SetDMastersI12RestAnalytic
import QED.DimReg.Tadpole

/-!
# Identification of the I₁₂ master with the normalized val8 value

The small positive overlap joins the source subtraction and the
unsplit angular representation. Meromorphic uniqueness transfers the
convergent comparison to nonreal dimensions near four.
-/

@[expose] public section

open Complex Filter Metric Set Topology QED.DimReg

namespace QED.ThreeLoopD

private theorem setDMasterI12_normalized_expr (ε : ℂ) :
    setDMasterI12 ε = (Gamma (3 * ε - 2) * i12Bracket ε) / Gamma (1 + ε) ^ 3 := by
  simp only [setDMasterI12, lr96I12, lr96C, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem meromorphicAt_i12Faces_zero :
    MeromorphicAt i12FaceAValue 0 ∧ MeromorphicAt i12FaceBValue 0 := by
  have ha : MeromorphicAt (fun z : ℂ => 2 - 3 * z) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => 2 - 3 * z) 0 by fun_prop).meromorphicAt
  have A : MeromorphicAt (fun z : ℂ => i9Beta (1 + z) (1 - 2 * z)) 0 :=
    meromorphicAt_i12Beta_comp (by fun_prop) (by fun_prop)
  have B : MeromorphicAt (fun z : ℂ => i9Beta (1 - 2 * z) (1 + z)) 0 :=
    meromorphicAt_i12Beta_comp (by fun_prop) (by fun_prop)
  have C : MeromorphicAt (fun z : ℂ => i9Beta z (1 - z)) 0 :=
    meromorphicAt_i12Beta_comp (by fun_prop) (by fun_prop)
  have g : MeromorphicAt (fun z : ℂ => (4 : ℂ) ^ z) 0 := by
    simpa only [ofReal_ofNat, id_eq] using
      (analyticAt_ofReal_cpow (by norm_num : (0 : ℝ) < 4) id differentiable_id 0).meromorphicAt
  have h : MeromorphicAt (fun z : ℂ => (2 : ℂ) ^ (1 - 2 * z)) 0 := by
    simpa only [ofReal_ofNat] using
      (analyticAt_ofReal_cpow (by norm_num : (0 : ℝ) < 2)
        (fun z => 1 - 2 * z) (by fun_prop) 0).meromorphicAt
  have d : MeromorphicAt (fun z : ℂ => 2 * z) 0 :=
    (show AnalyticAt ℂ (fun z : ℂ => 2 * z) 0 by fun_prop).meromorphicAt
  exact ⟨((ha.mul A).mul g).div ((MeromorphicAt.id _).pow 2),
    (((ha.mul h).mul B).mul C).div d⟩

/-- The subtracted source definition is meromorphic at zero independently of its Taylor
coefficient evaluations. -/
theorem meromorphicAt_setDMasterI12_zero : MeromorphicAt setDMasterI12 0 := by
  obtain ⟨hA,hB⟩ := meromorphicAt_i12Faces_zero
  have gr : MeromorphicAt (fun z : ℂ => Gamma (3 * z - 2)) 0 :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have gc : MeromorphicAt (fun z : ℂ => Gamma (1 + z)) 0 :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have hR := analyticAt_i12Rest.meromorphicAt.div (MeromorphicAt.id _)
  have h := (gr.mul (((meromorphicAt_i12Closed4 0).add (hA.add hB)).add hR)).div (gc.pow 3)
  refine h.congr ?_
  have hs : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := self_mem_nhdsWithin
  filter_upwards [hs] with z hz
  change (Gamma (3 * z - 2) *
    (i12Closed4 z + (i12FaceAValue z + i12FaceBValue z) + i12Rest z / z)) /
      Gamma (1 + z) ^ 3 = setDMasterI12 z
  rw [← i12Closed_eq_faces hz, ← i12Bracket, ← setDMasterI12_normalized_expr]

private noncomputable def i12WideNormalized (ε : ℂ) : ℂ :=
  (Gamma (3 * ε - 2) * i12WideBracket ε) / Gamma (1 + ε) ^ 3

private noncomputable def i12CompareMaster (ε : ℂ) : ℂ :=
  if 0 < ε.re then i12WideNormalized ε else setDMasterI12 ε

private theorem i12CompareMaster_eq_source :
    i12CompareMaster =ᶠ[𝓝 (0 : ℂ)] setDMasterI12 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 200)] with z hz
  have hb : ‖z‖ < 1 / 200 := by rwa [mem_ball, dist_zero_right] at hz
  unfold i12CompareMaster
  split_ifs with h
  · rw [i12WideNormalized, i12WideBracket_eq_i12Bracket h hb, setDMasterI12_normalized_expr]
  · rfl

private theorem meromorphicOn_i12CompareMaster :
    MeromorphicOn i12CompareMaster i12CompareStrip := by
  intro ε hε
  have gr : MeromorphicAt (fun z : ℂ => Gamma (3 * z - 2)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have gc : MeromorphicAt (fun z : ℂ => Gamma (1 + z)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have hWide : MeromorphicAt i12WideNormalized ε :=
    (gr.mul (meromorphicOn_i12WideBracket ε hε)).div (gc.pow 3)
  refine hWide.congr (nhdsWithin_le_nhds ?_)
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hε.1] with z hz
  exact (ite_eq_left hz).symm

private theorem i12CompareMaster_eq_bananaNormalized_convergent (ε : ℂ)
    (hε : 3 / 4 < ε.re) (hε' : ε.re < 19 / 25) :
    i12CompareMaster ε = bananaNormalized false ε := by
  have h1 : 0 < (2 - ε).re := by norm_num [sub_re]; linarith
  have h2 : 0 < (4 - 4 * ε).re := by norm_num [sub_re,mul_re]; linarith
  have g1 := Gamma_ne_zero_of_re_pos h1
  have g2 := Gamma_ne_zero_of_re_pos h2
  have g3 : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [i12CompareMaster, ite_eq_left (by linarith : 0 < ε.re), i12WideNormalized,
    ← bananaAngular_onshell_eq_i12WideBracket (by linarith) (by linarith), bananaNormalized,
    (bananaLP_eq_angular false hε hε').2]
  field_simp [g1, g2, g3]
  ring_nf
  have g : Gamma (4 - ε * 4) ≠ 0 := by rwa [mul_comm ε 4]
  simp only [mul_assoc, mul_inv_cancel₀ g, mul_one]

/-- Near zero, at irrational dimensions, I₁₂ agrees with the checked normalized val8 value. -/
theorem setDMasterI12_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), TwoLoopSESector.Irr (4 - 2 * ε) →
      setDMasterI12 ε = setDVal8Normalized SetDCertI3.sdM12.1 ε := by
  have h₀ := meromorphicAt_setDMasterI12_zero.congr
    (nhdsWithin_le_nhds i12CompareMaster_eq_source.symm)
  filter_upwards [nhdsWithin_le_nhds i12CompareMaster_eq_source.symm,
    bananaNormalized_of_meromorphic_of_irr false h₀ meromorphicOn_i12CompareMaster
      i12CompareMaster_eq_bananaNormalized_convergent] with ε h₁ h₂ hd using h₁.trans (h₂ hd)

/-- Near zero, at nonreal dimensions, I₁₂ agrees with the checked normalized val8 value. -/
theorem setDMasterI12_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI12 ε = setDVal8Normalized SetDCertI3.sdM12.1 ε :=
  eventually_nonreal_of_irr setDMasterI12_eq_val8Normalized_of_irr

end QED.ThreeLoopD
