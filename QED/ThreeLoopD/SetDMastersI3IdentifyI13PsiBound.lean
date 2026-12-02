/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI13Asym

/-!
# Uniform vacuum-bubble Taylor bounds on the positive strip

On a closed real-part interval inside `0 < Re ε < 1`, the third-order
remainder is bounded by an integrable power of the beta weight.
-/

@[expose] public section

open Complex MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

/-- The coefficient of the binomial remainder of order three. -/
noncomputable def i13ThirdBinomial (ε : ℂ) : ℂ := (-ε) * (-ε - 1) * (-ε - 2) / 2

/-- A positive endpoint majorant for the subtracted bubble. -/
noncomputable def i13PsiMajorant (b : ℝ) : ℝ → ℝ :=
  fun w => w ^ (-b) * i13Phi w

theorem integrable_i13PsiMajorant {b : ℝ} (hb : b < 1) (hb' : 1 / 2 ≤ b) :
    IntegrableOn (i13PsiMajorant b) (Ioo (0 : ℝ) 1) := by
  have H := integrableOn_rpow_mul_phi (r := 1 - b) (by linarith) (by linarith)
  change IntegrableOn (fun w : ℝ => w ^ (-b) * i13Phi w) (Ioo 0 1)
  simpa only [sub_sub_cancel_left, zero_sub] using H

private noncomputable def i13PsiPower (ε : ℂ) (j : ℕ) (w : ℝ) : ℂ :=
  (w : ℂ) ^ (-ε) * (w : ℂ) ^ (3 - j) * (i13Psi w : ℂ)

private theorem i13PsiInt_eq_power (ε : ℂ) (j : ℕ) (hj : j ≤ 3) :
    i13PsiInt (1 - ε - j) = ∫ w in Ioo (0 : ℝ) 1, i13PsiPower ε j w := by
  unfold i13PsiInt i13PsiPower
  exact setIntegral_congr_fun measurableSet_Ioo fun w hw => by
    rw [i13_cpow_psi_exp hw.1 ε j hj]

private theorem integrable_i13PsiPower {ε : ℂ} (hε : ε.re < 1) {j : ℕ} (hj : j ≤ 2) :
    IntegrableOn (i13PsiPower ε j) (Ioo (0 : ℝ) 1) := by
  have H : -3 < (1 - ε - (j : ℂ)).re := by
    simp only [sub_re, one_re, natCast_re]
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    linarith
  refine (integrableOn_i13PsiInt H).congr_fun (fun w hw => ?_) measurableSet_Ioo
  unfold i13PsiPower
  dsimp only
  rw [i13_cpow_psi_exp hw.1 ε j (hj.trans (by decide))]

private noncomputable def i13PsiShift (ε : ℂ) (δ w : ℝ) : ℂ :=
  ((δ + w : ℝ) : ℂ) ^ (-ε) * ((w ^ 3 * i13Psi w : ℝ) : ℂ)

private theorem integrable_i13PsiShift {ε : ℂ} (hp : 0 ≤ ε.re) {b : ℝ}
    (hε : ε.re ≤ b) (hb : b < 1) (hb' : 1 / 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (i13PsiShift ε δ) (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (i13PsiShift ε δ) := by unfold i13PsiShift; fun_prop
  refine (integrable_i13PsiMajorant hb hb').mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_)
  have hψ := i13Psi_bounds hw
  have h₁ : 0 < δ + w := add_pos hδ hw.1
  unfold i13PsiShift i13PsiMajorant
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h₁, neg_re, norm_real,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw.1.le _) hψ.1)]
  have hw₃ : w ^ 3 ≤ 1 := pow_le_one₀ hw.1.le hw.2.le
  have hW : (δ + w) ^ (-ε.re) ≤ w ^ (-b) :=
    (Real.rpow_le_rpow_of_nonpos hw.1 (le_add_of_nonneg_left hδ.le) (neg_nonpos.mpr hp)).trans
      (Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2.le (neg_le_neg hε))
  exact mul_le_mul hW ((mul_le_of_le_one_left hψ.1 hw₃).trans hψ.2)
    (mul_nonneg (pow_nonneg hw.1.le _) hψ.1) (Real.rpow_nonneg hw.1.le _)

private theorem i13Psi_pointwise (ε : ℂ) {δ w : ℝ} (hδ : 0 < δ) (hw : w ∈ Ioo (0 : ℝ) 1) :
    i13PsiShift ε δ w -
      (i13PsiPower ε 0 w - ε * δ * i13PsiPower ε 1 w +
        ε * (ε + 1) / 2 * δ ^ 2 * i13PsiPower ε 2 w) =
      (w : ℂ) ^ (-ε) * (i13Psi w : ℂ) *
        (δ ^ 3 * i13ThirdBinomial ε * i13Bin3 (-ε) (δ / w)) := by
  have hw₀ : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.1.ne'
  unfold i13PsiShift i13PsiPower i13ThirdBinomial
  rw [i13_cpow_shift hδ.le hw.1, i13_cpow_taylor3 (-ε) (div_nonneg hδ.le hw.1.le)]
  simp only [Nat.sub_zero, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, pow_one]
  push_cast
  field_simp
  ring

/-- A third-order bound, uniform on any compact positive real-part interval. -/
theorem norm_i13Rpsi_strip {ε : ℂ} (hp : 0 ≤ ε.re) {b : ℝ}
    (hε : ε.re ≤ b) (hb : b < 1) (hb' : 1 / 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ‖i13Rpsi ε δ‖ ≤
      δ ^ 3 * ‖i13ThirdBinomial ε‖ * ∫ w in Ioo (0 : ℝ) 1, i13PsiMajorant b w := by
  have hε' := hε.trans_lt hb
  have i₀ := integrable_i13PsiPower hε' (j := 0) (by decide)
  have i₁ := (integrable_i13PsiPower hε' (j := 1) (by decide)).const_mul (ε * δ)
  have i₂ := (integrable_i13PsiPower hε' (j := 2) (by decide)).const_mul
    (ε * (ε + 1) / 2 * δ ^ 2)
  have hI := integrable_i13PsiShift hp hε hb hb' hδ
  have he : i13Rpsi ε δ = ∫ w in Ioo (0 : ℝ) 1, (i13PsiShift ε δ w -
      (i13PsiPower ε 0 w - ε * δ * i13PsiPower ε 1 w +
        ε * (ε + 1) / 2 * δ ^ 2 * i13PsiPower ε 2 w)) := by
    unfold i13Rpsi
    have hh := integral_sub hI ((i₀.sub i₁).add i₂)
    have hplus := integral_add (i₀.sub i₁) i₂
    have hminus := integral_sub i₀ i₁
    simp only [Pi.sub_apply, Pi.add_apply] at hh hplus hminus
    rw [hh, hplus, hminus, integral_const_mul, integral_const_mul]
    have e₀ := i13PsiInt_eq_power ε 0 (by decide)
    have e₁ := i13PsiInt_eq_power ε 1 (by decide)
    have e₂ := i13PsiInt_eq_power ε 2 (by decide)
    simp only [Nat.cast_zero] at e₀
    simp only [Nat.cast_one] at e₁
    simp only [Nat.cast_ofNat] at e₂
    rw [e₀, e₁, e₂]
    rfl
  rw [he, setIntegral_congr_fun measurableSet_Ioo (fun w hw => i13Psi_pointwise ε hδ hw)]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_i13PsiMajorant hb hb').const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_)
  have hψ := i13Psi_bounds hw
  have hB := norm_i13Bin3_le (c := -ε) (by simp; linarith) (div_nonneg hδ.le hw.1.le)
  have hW : ‖(w : ℂ) ^ (-ε)‖ ≤ w ^ (-b) :=
    i13_norm_cpow_le hw (by simpa using neg_le_neg hε)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_real, norm_real,
    Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg hψ.1]
  unfold i13PsiMajorant
  calc
    _ ≤ (w ^ (-b) * i13Phi w) * (δ ^ 3 * ‖i13ThirdBinomial ε‖ * 1) := by
      exact mul_le_mul (mul_le_mul hW hψ.2 hψ.1 (Real.rpow_nonneg hw.1.le _))
        (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)
        (mul_nonneg (Real.rpow_nonneg hw.1.le _) (i13Phi_pos hw.2).le)
    _ = _ := by ring

end QED.ThreeLoopD
