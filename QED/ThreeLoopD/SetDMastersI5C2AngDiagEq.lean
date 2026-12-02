/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngDiagonal

/-!
# Evaluation of the diagonal correction

The normalized angular square moment with one resolvent is the diagonal
parameter correction in the outer triangle integrand.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

theorem i5C2_angularCorrection_diagonal {k : ℝ} (hk : k ∈ Ioo 0 1) :
    i5C2AngularCorrection k k = i5C2AngularDiagonal k := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  let S := fun z : ℝ => ((√(1 - z ^ 2) : ℝ) : ℂ)
  let W := fun z : ℝ => ((√(1 - z ^ 2) * log (1 - z ^ 2) : ℝ) : ℂ)
  let W2 := fun z : ℝ => ((√(1 - z ^ 2) * log (1 - z ^ 2) ^ 2 : ℝ) : ℂ)
  let d := fun z => Complex.log (i5Dk k z)
  let a := fun z => S z * d z ^ 2 / i5Dk k z
  let b := fun z => W z * d z / i5Dk k z
  let c := fun z => W2 z / i5Dk k z
  have hc : Continuous (i5Dk k) := by unfold i5Dk; fun_prop
  have cS : Continuous S := by unfold S; fun_prop
  have cd : Continuous d := continuous_log_i5Dk hk2
  have cW : Continuous W := Complex.continuous_ofReal.comp continuous_i5SqLog
  have cW2 : Continuous W2 := by
    have h := i5C2AngDensity_continuous (k := 0) (by norm_num) 2 0 (by decide)
    have he (z : ℝ) : i5Dk 0 z = 1 := by simp [i5Dk]
    have hEq : i5C2AngDensity 0 2 0 = W2 := by
      funext z
      simp only [W2, i5C2AngDensity, i5C2AngLog, he, Complex.log_one, zero_add,
        pow_zero, div_one, Complex.ofReal_mul, Complex.ofReal_pow]
    rwa [hEq] at h
  have hA : IntegrableOn a (Ioo (-1 : ℝ) 1) :=
    ((cS.mul (cd.pow 2)).div hc (i5Dk_ne_zero hk2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hB : IntegrableOn b (Ioo (-1 : ℝ) 1) :=
    ((cW.mul cd).div hc (i5Dk_ne_zero hk2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hC : IntegrableOn c (Ioo (-1 : ℝ) 1) :=
    (cW2.div hc (i5Dk_ne_zero hk2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he (z : ℝ) : i5C2AngDensity k 2 1 z = a z + 2 * b z + c z := by
    unfold i5C2AngDensity i5C2AngLog a b c S W W2 d
    push_cast
    ring
  have h : i5C2AngularPower k 2 1 = ((π / 2 * i5C2AngularCorrection k k : ℝ) : ℂ) := by
    unfold i5C2AngularPower
    simp_rw [he]
    have e1 := integral_add hA (hB.const_mul (2 : ℂ))
    have e2 := integral_add (hA.add (hB.const_mul (2 : ℂ))) hC
    simp only [Pi.add_apply] at e1 e2
    rw [e2, e1, integral_const_mul]
    unfold a b c S W W2 d
    rw [integral_i5C2_angular_square hk hk, integral_i5C2_angular_mixed hk hk,
      integral_i5C2_angular_weight_sq hk]
    unfold i5C2AngularCorrection
    push_cast
    ring
  rw [i5C2_angularPower_two_carrier_closed hk] at h
  have hπ : (π : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) two_ne_zero
  push_cast at h
  exact Complex.ofReal_injective (mul_left_cancel₀ hπ h).symm

end QED.ThreeLoopD
