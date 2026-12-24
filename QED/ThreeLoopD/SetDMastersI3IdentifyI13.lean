/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3BananaContinue
public import QED.ThreeLoopD.SetDMastersI13Def
import QED.ThreeLoopD.SetDMastersI13R4
import QED.ThreeLoopD.SetDMastersI3IdentifyI13Convergent
import QED.DimReg.Tadpole

/-!
# Identification of the I₁₃ master with the normalized val8 value

The convergent I₁₃ angular and bubble integrals define the same
meromorphic function. The point with a removable bubble coefficient
singularity has no effect on the continued germ.
-/

@[expose] public section

open Complex Filter Set Topology QED.DimReg

namespace QED.ThreeLoopD

private theorem setDMasterI13_normalized_expr (ε : ℂ) :
    setDMasterI13 ε = (Gamma ε ^ 2 / Gamma (2 - ε) * i13T ε) / Gamma (1 + ε) ^ 3 := by
  simp only [setDMasterI13, lr96I13, lr96C, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem meromorphicAt_setDMasterI13_zero : MeromorphicAt setDMasterI13 0 := by
  obtain ⟨R, hR, hEq⟩ := hasTruncLaurent_setDMasterI13
  have inv₀ : MeromorphicAt (fun z : ℂ => z⁻¹) 0 :=
    (MeromorphicAt.id (0 : ℂ)).inv
  have hL : MeromorphicAt setDLaurentI13 0 := by
    have hid := MeromorphicAt.id (0 : ℂ)
    exact (((((MeromorphicAt.const 2 0).mul (inv₀.pow 3)).add
      ((MeromorphicAt.const _ _).mul (inv₀.pow 2))).add
      ((MeromorphicAt.const _ _).mul inv₀)).add (.const _ _)).add
      ((MeromorphicAt.const _ _).mul hid) |>.add
      ((MeromorphicAt.const _ _).mul (hid.pow 2))
  change setDMasterI13 =ᶠ[𝓝[≠] (0 : ℂ)] (fun ε => setDLaurentI13 ε + ε ^ 3 * R ε) at hEq
  exact (hL.add (((MeromorphicAt.id _).pow 3).mul hR.meromorphicAt)).congr hEq.symm

private theorem meromorphicOn_setDMasterI13_positive :
    MeromorphicOn setDMasterI13 i13RadialStrip := by
  intro ε hε
  have g : MeromorphicAt Gamma ε := Meromorphic.Gamma ε
  have g₂ : MeromorphicAt (fun z : ℂ => Gamma (2 - z)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have g₁ : MeromorphicAt (fun z : ℂ => Gamma (1 + z)) ε :=
    meromorphicAt_Gamma_comp (by fun_prop)
  have H := (((g.pow 2).div g₂).mul (meromorphicOn_i13TStrip ε hε)).div (g₁.pow 3)
  refine H.congr ?_
  have h : ∀ᶠ z in 𝓝[≠] ε, z ≠ (1 / 2 : ℂ) := by
    rcases eq_or_ne ε (1 / 2 : ℂ) with h | h
    · subst ε
      have hs : ({(1 / 2 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] (1 / 2 : ℂ) :=
        self_mem_nhdsWithin
      filter_upwards [hs] with z hz using hz
    · exact eventually_ne_nhdsWithin h
  filter_upwards [h] with z hz
  have he : 1 - 2 * z ≠ 0 := fun hzero => hz (by linear_combination -hzero / 2)
  change (Gamma z ^ 2 / Gamma (2 - z) * i13TStrip z) / Gamma (1 + z) ^ 3 = _
  rw [setDMasterI13_normalized_expr, i13TStrip_eq_old he]

private theorem setDMasterI13_eq_bananaNormalized_convergent (ε : ℂ)
    (hε : 3 / 4 < ε.re) (hε' : ε.re < 19 / 25) :
    setDMasterI13 ε = bananaNormalized true ε := by
  have h1 : 0 < (2 - ε).re := by norm_num [sub_re]; linarith
  have h2 : 0 < (4 - 4 * ε).re := by norm_num [sub_re,mul_re]; linarith
  have g1 := Gamma_ne_zero_of_re_pos h1
  have g2 := Gamma_ne_zero_of_re_pos h2
  have h : 1 - 2 * ε ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    norm_num [sub_re,mul_re] at H
    linarith
  rw [setDMasterI13_normalized_expr, ← i13TStrip_eq_old h,
    ← bananaAngular_vacuum_eq_i13Radial hε hε', bananaNormalized,
    (bananaLP_eq_angular true hε hε').2]
  have g3 : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  field_simp [g1, g2, g3]
  ring_nf
  have g : Gamma (4 - ε * 4) ≠ 0 := by rwa [mul_comm ε 4]
  simp only [mul_assoc, mul_inv_cancel₀ g, mul_one]

/-- Near zero, at irrational dimensions, I₁₃ agrees with the checked normalized val8 value. -/
theorem setDMasterI13_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), TwoLoopSESector.Irr (4 - 2 * ε) →
      setDMasterI13 ε = setDVal8Normalized SetDCertI3.sdM13.1 ε :=
  bananaNormalized_of_meromorphic_of_irr true meromorphicAt_setDMasterI13_zero
    meromorphicOn_setDMasterI13_positive setDMasterI13_eq_bananaNormalized_convergent

/-- Near zero, at nonreal dimensions, I₁₃ agrees with the checked normalized val8 value. -/
theorem setDMasterI13_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI13 ε = setDVal8Normalized SetDCertI3.sdM13.1 ε :=
  eventually_nonreal_of_irr setDMasterI13_eq_val8Normalized_of_irr

end QED.ThreeLoopD
