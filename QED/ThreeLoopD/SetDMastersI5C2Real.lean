/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Rad
public import QED.ThreeLoopD.SetDMastersI5C2Ker
public import QED.ThreeLoopD.SetDMastersI5C1Ftc

/-!
# Reality of the second radial coefficient of master `I₅`

Reflection of the angular variable conjugates the triangle Taylor coefficients
and fixes the angular weight. The resulting real coefficient supplies the
integrand for the radial primitive in `QED/ThreeLoopD/SetDMastersI5C2Rad.lean`.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace QED.ThreeLoopD

private theorem i5C2_conj_W (t z : ℝ) : conj (i5W t z) = i5W t (-z) := by
  simp [i5W, mul_neg, map_ofNat]

private theorem i5C2_conj_X (t : ℝ) (w : ℂ) (q : ℝ × ℝ) :
    conj (i5X t w q) = i5X t (conj w) q := by
  simp [i5X]

private theorem i5C2_conj_TriC {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w.re = t) (k : ℕ) :
    conj (i5TriC t w k) = i5TriC t (conj w) k := by
  unfold i5TriC
  rw [← integral_conj]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
  intro q hq
  have ha : (i5X t w q).arg ≠ Real.pi :=
    (arg_lt_pi_iff.mpr (Or.inl (re_i5X hw q ▸ (le_of_lt (i5X0_pos ht hq))))).ne
  simp only [i5TriFC, i5TriL, map_mul, map_inv₀, map_div₀, map_pow, map_sub, map_ofNat,
    conj_ofReal, map_natCast, ← log_conj _ ha, i5C2_conj_X]

private theorem i5C2_conj_KerFC {t : ℝ} (ht : 0 < t) (z : ℝ) (k : ℕ) :
    conj (i5KerFC t z k) = i5KerFC t (-z) k := by
  simp only [i5KerFC, i13Cauchy, map_mul, map_inv₀, map_sum,
    i5C2_conj_TriC ht (re_i5W t z), i5C2_conj_W]
  simp [i5WtC]

/-- Reflection of the angular integration variable fixes each angular Taylor coefficient. -/
theorem i5C2_conj_KerIC {t : ℝ} (ht : 0 < t) (k : ℕ) :
    conj (i5KerIC t k) = i5KerIC t k := by
  unfold i5KerIC
  rw [← integral_conj]
  simp_rw [i5C2_conj_KerFC ht]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (f := fun z => i5KerFC t z k) (a := -1) (b := 1))

/-- The real second coefficient before the large-radius subtraction. -/
@[expose] noncomputable def i5C2Radial (t : ℝ) : ℝ :=
  ((t : ℂ) * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) *
    i5Ker 0 t + (-(Real.log t : ℂ) + i13Be1r t) * i5KerC t 1 + i5KerC t 2)).re

/-- The second radial coefficient equals the complex embedding of its real part. -/
theorem i5C2_radial_eq {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) *
      i5Ker 0 t + (-(Real.log t : ℂ) + i13Be1r t) * i5KerC t 1 + i5KerC t 2) =
      (i5C2Radial t : ℂ) := by
  unfold i5C2Radial
  symm
  apply conj_eq_iff_re.mp
  rw [i5KerC_two_eq ht, i5KerC_one_eq ht, i5Ker_zero_eq_KerIC ht]
  simp only [map_mul, map_add, map_sub, map_div₀, map_neg, map_pow, map_ofNat,
    map_one, conj_ofReal, i5C2_conj_KerIC ht]

/-- The order-zero and order-one kernel terms of the second radial coefficient in closed form. -/
theorem i5C2_radial_eq_lower_closed {t : ℝ} (ht : 0 < t) :
    i5C2Radial t =
      (Real.log t ^ 2 / 2 - Real.log t * i13Be1r t + i13Be2r t) * i5F0 (i13Xi t) +
      (-Real.log t + i13Be1r t) * i5K1x (i13Xi t) + t * (i5KerC t 2).re := by
  have hξ : i13Xi t ∈ Ioo (0 : ℝ) 1 := ⟨i13Xi_pos ht.le, i13Xi_lt_one ht⟩
  have hK := i5KerC_one_eq_repv hξ
  rw [← i13Xi_t ht.le, integral_i5K1G hξ, integral_i5K1I hξ] at hK
  unfold i5C2Radial
  rw [i5Ker_zero_eq ht]
  have h :
      (t : ℂ) * (((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) *
        ((i5F0 (i13Xi t) / t : ℝ) : ℂ) +
        (-(Real.log t : ℂ) + i13Be1r t) * i5KerC t 1 + i5KerC t 2) =
      ((Real.log t : ℂ) ^ 2 / 2 - (Real.log t : ℂ) * i13Be1r t + i13Be2r t) *
        i5F0 (i13Xi t) + (-(Real.log t : ℂ) + i13Be1r t) * i5K1x (i13Xi t) +
        (t : ℂ) * i5KerC t 2 := by
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    push_cast
    rw [mul_add, mul_add, mul_left_comm (↑t) _ (i5KerC t 1), hK]
    field_simp
  rw [h]
  simp only [← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul, ← ofReal_sub,
    ← ofReal_neg, ← ofReal_add, add_re, ofReal_re, re_ofReal_mul]

end QED.ThreeLoopD
