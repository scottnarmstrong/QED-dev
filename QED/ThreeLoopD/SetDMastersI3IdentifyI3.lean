/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3ActiveLine

/-!
# The continued I₃ in the IBP normalization

Both six-line labels have integer powers with unit Gamma factors.
The ratio of the source loop normalization to the Laurent-table
normalization is the reciprocal of `Γ(1 + ε)^3`.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.ThreeLoop

namespace QED.ThreeLoopD

theorem i3CertLabel_factor (dot : Bool) (d : ℂ) :
    mellinActiveFactor8 (i3CertLabel dot) d =
      Gamma (d / 2) / Gamma (2 * d - (if dot then 7 else 6)) := by
  have hh (i : Fin 9) : max 1 (i3CertLabel dot i) = 1 ∨ max 1 (i3CertLabel dot i) = 2 := by
    cases dot <;> fin_cases i <;> decide +kernel
  have hΓ (i : Fin 9) : Gamma ((max 1 (i3CertLabel dot i) : ℤ) : ℂ) = 1 := by
    rcases hh i with h | h
    · simp [h]
    · simp [h]
  have hs : ∑ i : Fin 9, (i3CertLabel dot i : ℂ) = if dot then 7 else 6 := by
    cases dot
    · exact_mod_cast (show ∑ i : Fin 9, i3CertLabel false i = 6 by decide +kernel)
    · exact_mod_cast (show ∑ i : Fin 9, i3CertLabel true i = 7 by decide +kernel)
  simp only [mellinActiveFactor8, hs, hΓ, inv_one, Finset.prod_const_one, mul_one, div_eq_mul_inv]

/-- At irrational dimensions near four, the undotted certificate value is LR96's I₃. -/
theorem setDMasterI3_eq_val8Normalized_of_irr {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hd : TwoLoopSESector.Irr (4 - 2 * ε)) :
    setDMasterI3 ε = setDVal8Normalized SetDCertI3.sdM3.1 ε := by
  have hval := val8_i3CertLabel_eq_lp_of_irr false hε hd
  rw [i3CertLabel_factor] at hval
  unfold setDVal8Normalized
  change _ = val8 (i3CertLabel false) (i3PhysDim ε) / Gamma (1 + ε) ^ 3
  rw [hval]
  simp only [Bool.false_eq_true, ↓reduceIte, setDMasterI3, lr96I3, lr96C, i3PhysDim,
    lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

/-- At nonreal dimensions near four, the undotted certificate value is LR96's I₃. -/
theorem setDMasterI3_eq_val8Normalized_of_nonreal {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (him : ε.im ≠ 0) : setDMasterI3 ε = setDVal8Normalized SetDCertI3.sdM3.1 ε :=
  setDMasterI3_eq_val8Normalized_of_irr hε (irr_dim him)

/-- The dotted certificate value is holomorphic near ε = 0 and is represented
there by an absolutely convergent LP integral. -/
theorem val8_i3Dot_eq_integral {ε : ℂ} (hε : |ε.re| < 1 / 40) (him : ε.im ≠ 0) :
    val8 (toVec 9 SetDCertI3.sdTarget_0.head!.1) (i3PhysDim ε) =
      Gamma (i3PhysDim ε / 2) / Gamma (2 * i3PhysDim ε - 7) *
        lpIntegral (fun x => i3ActivePoly.eval x) (i3PhysNu true ε) (i3PhysDim ε) := by
  change val8 (i3CertLabel true) _ = _
  rw [val8_i3CertLabel_eq_lp true hε him, i3CertLabel_factor,
    i3PhysLP_eq_integral true hε (Or.inl rfl)]
  rfl

theorem continuousAt_setDMasterI3 {ε : ℂ} (hε : |ε.re| < 1 / 40) (h0 : ε ≠ 0) :
    ContinuousAt setDMasterI3 ε := by
  have he := abs_lt.mp hε
  have hr₁ : 0 < (i3PhysDim ε / 2).re := by
    simp [i3PhysDim, div_ofNat_re, sub_re, mul_re]
    linarith
  have hr₂ : 0 < (2 * i3PhysDim ε - 6).re := by
    simp [i3PhysDim, sub_re, mul_re]
    linarith
  have hr₃ : 0 < (1 + ε).re := by simp; linarith
  have hG (x : ℂ) (hx : 0 < x.re) : ContinuousAt Gamma x := by
    refine (differentiableAt_Gamma _ fun k hk => ?_).continuousAt
    have H := congrArg Complex.re hk
    simp at H
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₁ : ContinuousAt (fun z => Gamma (i3PhysDim z / 2)) ε := by
    have H : ContinuousAt (fun z => i3PhysDim z / 2) ε := by unfold i3PhysDim; fun_prop
    exact ContinuousAt.comp (f := fun z => i3PhysDim z / 2) (hG _ hr₁) H
  have h₂ : ContinuousAt (fun z => Gamma (2 * i3PhysDim z - 6)) ε := by
    have H : ContinuousAt (fun z => 2 * i3PhysDim z - 6) ε := by unfold i3PhysDim; fun_prop
    exact ContinuousAt.comp (f := fun z => 2 * i3PhysDim z - 6) (hG _ hr₂) H
  have h₃ : ContinuousAt (fun z => Gamma (1 + z)) ε :=
    (hG _ hr₃).comp (show ContinuousAt (fun z : ℂ => 1 + z) ε by fun_prop)
  have hπ : ContinuousAt (fun z : ℂ => (Real.pi : ℂ) ^ z) ε :=
    (continuous_const_cpow' (ofReal_ne_zero.mpr Real.pi_ne_zero)).continuousAt
  have hz : (Real.pi : ℂ) ^ ε * Gamma (1 + ε) ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Gamma_ne_zero_of_re_pos hr₃)
  have hP := (analyticAt_i3PhysLP false hε (Or.inr h0)).continuousAt
  change ContinuousAt (fun z => setDMasterI3 z) ε
  simpa only [setDMasterI3, lr96I3, lr96C, i3PhysDim, lr96LoopFactor_four_sub] using
    ((hπ.fun_pow 3).fun_mul ((h₁.div₀ h₂ (Gamma_ne_zero_of_re_pos hr₂)).fun_mul hP)).div₀
      ((hπ.fun_mul h₃).fun_pow 3) (pow_ne_zero 3 hz)

end QED.ThreeLoopD
