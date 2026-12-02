/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngPower
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts in the diagonal angular moment

The primitive is the angular density with two logarithms and one denominator,
multiplied by the additional factor vanishing at each endpoint.
-/

public section

open Set Real Complex MeasureTheory

namespace QED.ThreeLoopD

private noncomputable def i5C2AngPrimitive (k z : ℝ) : ℂ :=
  (-2 * (k : ℂ) * I) * ((1 - (z : ℂ) ^ 2) * i5C2AngDensity k 2 1 z)

private noncomputable def i5C2AngIBPDensity (k z : ℝ) : ℂ :=
  let a : ℂ := 1 - (k : ℂ) ^ 2
  let c : ℂ := 1 + (k : ℂ) ^ 2;
  -2 * i5C2AngDensity k 2 0 z + a * i5C2AngDensity k 2 1 z +
    c ^ 2 * i5C2AngDensity k 2 2 z - 6 * i5C2AngDensity k 1 0 z +
    8 * a * i5C2AngDensity k 1 1 z - 2 * c ^ 2 * i5C2AngDensity k 1 2 z

private theorem i5C2_hasDerivAt_Dk_arg (k z : ℝ) :
    HasDerivAt (i5Dk k) (-2 * (k : ℂ) * I) z := by
  have h := (hasDerivAt_id z).ofReal_comp.const_mul (-2 * (k : ℂ) * I)
    |>.const_add (1 - (k : ℂ) ^ 2)
  have he : (fun y : ℝ => 1 - (k : ℂ) ^ 2 + (-2 * (k : ℂ) * I) * (y : ℂ)) = i5Dk k := by
    funext y
    rw [i5Dk_eq]
    ring
  rw [← he]
  simpa only [id_eq, Complex.ofReal_one, mul_one] using h

private theorem hasDerivAt_i5C2AngPrimitive {k z : ℝ} (hk : k ∈ Ioo 0 1)
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (i5C2AngPrimitive k) (i5C2AngIBPDensity k z) z := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hz1 : 0 < z + 1 := by linarith [hz.1]
  have hz2 : 0 < 1 - z ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) hz1]
  have hD0 := i5Dk_ne_zero hk2 z
  have hb : (i5Dk k z).re > 0 := by rw [re_i5Dk]; linarith
  let b := -2 * (k : ℂ) * I
  let S := ((√(1 - z ^ 2) : ℝ) : ℂ)
  have hS0 : S ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz2).ne'
  have hu : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * z) z := by
    simpa using ((hasDerivAt_id z).fun_pow 2).const_sub (1 : ℝ)
  have hS : HasDerivAt (fun y : ℝ => ((√(1 - y ^ 2) : ℝ) : ℂ)) (-(z : ℂ) / S) z := by
    refine (hu.sqrt hz2.ne').ofReal_comp.congr_deriv ?_
    unfold S
    rw [← ofReal_neg, ← ofReal_div, ofReal_inj]
    ring
  have hD := i5C2_hasDerivAt_Dk_arg k z
  have hL : HasDerivAt (i5C2AngLog k)
      (b / i5Dk k z - (2 * (z : ℂ)) / (1 - (z : ℂ) ^ 2)) z := by
    have h := (hD.clog_real (mem_slitPlane_iff.mpr (Or.inl hb))).add (hu.log hz2.ne').ofReal_comp
    apply h.congr_deriv
    push_cast
    unfold b
    ring
  have h3 := (hS.fun_pow 3).mul (hL.fun_pow 2)
  have h := (h3.div hD hD0).const_mul b
  have hFun : (fun y : ℝ => b * (((√(1 - y ^ 2) : ℝ) : ℂ) ^ 3 *
      i5C2AngLog k y ^ 2 / i5Dk k y)) =ᶠ[nhds z] i5C2AngPrimitive k := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    have hy1 : 0 < y + 1 := by linarith [hy.1]
    have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) hy1]
    have e : ((√(1 - y ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (y : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hy2
    rw [i5C2AngPrimitive, i5C2AngDensity, pow_one]
    rw [pow_succ, e]
    ring
  refine ((h.congr_deriv ?_).congr_of_eventuallyEq hFun.symm)
  have hSsq : S ^ 2 = 1 - (z : ℂ) ^ 2 := by
    unfold S
    exact_mod_cast Real.sq_sqrt hz2.le
  have hzC : 1 - (z : ℂ) ^ 2 ≠ 0 := by
    rw [← hSsq]
    exact pow_ne_zero _ hS0
  have Dform : i5Dk k z = 1 - (k : ℂ) ^ 2 + b * (z : ℂ) := by
    rw [i5Dk_eq]
    unfold b
    ring
  simp only [Pi.mul_apply, Nat.cast_ofNat]
  change b * (((3 * S ^ (3 - 1) * (-(z : ℂ) / S) * i5C2AngLog k z ^ 2 +
      S ^ 3 * (2 * i5C2AngLog k z ^ (2 - 1) *
        (b / i5Dk k z - 2 * (z : ℂ) / (1 - (z : ℂ) ^ 2)))) * i5Dk k z -
    S ^ 3 * i5C2AngLog k z ^ 2 * b) / i5Dk k z ^ 2) = _
  unfold i5C2AngIBPDensity i5C2AngDensity
  dsimp only
  change _ = -2 * (S * i5C2AngLog k z ^ 2 / i5Dk k z ^ 0) +
    (1 - (k : ℂ) ^ 2) * (S * i5C2AngLog k z ^ 2 / i5Dk k z ^ 1) +
    (1 + (k : ℂ) ^ 2) ^ 2 * (S * i5C2AngLog k z ^ 2 / i5Dk k z ^ 2) -
    6 * (S * i5C2AngLog k z ^ 1 / i5Dk k z ^ 0) +
    8 * (1 - (k : ℂ) ^ 2) * (S * i5C2AngLog k z ^ 1 / i5Dk k z ^ 1) -
    2 * (1 + (k : ℂ) ^ 2) ^ 2 * (S * i5C2AngLog k z ^ 1 / i5Dk k z ^ 2)
  simp only [show (3 - 1 : ℕ) = 2 by decide, show (2 - 1 : ℕ) = 1 by decide, pow_zero,
    pow_one, div_one]
  rw [← hSsq]
  field_simp [hS0, hD0]
  rw [Dform]
  unfold b
  ring_nf
  rw [I_sq]
  ring_nf
  rw [hSsq]
  ring

/-- The diagonal angular relation obtained by integrating the derivative in `z`. -/
theorem i5C2_angularPower_ibp {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let a : ℂ := 1 - (k : ℂ) ^ 2
    let c : ℂ := 1 + (k : ℂ) ^ 2;
    -2 * i5C2AngularPower k 2 0 + a * i5C2AngularPower k 2 1 +
      c ^ 2 * i5C2AngularPower k 2 2 - 6 * i5C2AngularPower k 1 0 +
      8 * a * i5C2AngularPower k 1 1 - 2 * c ^ 2 * i5C2AngularPower k 1 2 = 0 := by
  intro a c
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hc : Continuous (i5C2AngPrimitive k) :=
    ((by fun_prop : Continuous (fun z : ℝ => 1 - (z : ℂ) ^ 2)).mul
      (i5C2AngDensity_continuous hk2 2 1 le_rfl)).const_mul _
  have hn (n m : ℕ) (h : n ≤ 2) := integrableOn_i5C2AngDensity hk2 n m h
  have h0 := (hn 2 0 (by decide)).const_mul (-2 : ℂ)
  have h1 := (hn 2 1 (by decide)).const_mul a
  have h2 := (hn 2 2 (by decide)).const_mul (c ^ 2)
  have h3 := (hn 1 0 (by decide)).const_mul (6 : ℂ)
  have h4 := (hn 1 1 (by decide)).const_mul (8 * a)
  have h5 := (hn 1 2 (by decide)).const_mul (2 * c ^ 2)
  have hI : IntegrableOn (i5C2AngIBPDensity k) (Ioo (-1 : ℝ) 1) :=
    ((((h0.add h1).add h2).sub h3).add h4).sub h5
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2 hI
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
    (fun z hz => hasDerivAt_i5C2AngPrimitive hk hz) hi
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at H
  have he0 : i5C2AngPrimitive k 1 = 0 := by simp [i5C2AngPrimitive]
  have he1 : i5C2AngPrimitive k (-1) = 0 := by simp [i5C2AngPrimitive]
  rw [he0, he1, sub_zero] at H
  have e01 := integral_add h0 h1
  have e02 := integral_add (h0.add h1) h2
  have e03 := integral_sub ((h0.add h1).add h2) h3
  have e04 := integral_add (((h0.add h1).add h2).sub h3) h4
  have e05 := integral_sub ((((h0.add h1).add h2).sub h3).add h4) h5
  simp only [Pi.add_apply, Pi.sub_apply] at e01 e02 e03 e04 e05
  change (∫ z in Ioo (-1 : ℝ) 1, -2 * i5C2AngDensity k 2 0 z + a * i5C2AngDensity k 2 1 z +
    c ^ 2 * i5C2AngDensity k 2 2 z - 6 * i5C2AngDensity k 1 0 z +
    (8 * a) * i5C2AngDensity k 1 1 z - (2 * c ^ 2) * i5C2AngDensity k 1 2 z) = 0 at H
  rw [e05, e04, e03, e02, e01] at H
  simp only [integral_const_mul] at H
  exact H

end QED.ThreeLoopD
