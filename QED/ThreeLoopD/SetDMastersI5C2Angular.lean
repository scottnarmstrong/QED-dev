/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Fub
public import QED.ThreeLoopD.SetDMastersI5C1Fub
public import QED.ThreeLoopD.SetDMastersI5C2AngParam
public import QED.ThreeLoopD.SetDMastersI5C2AngWeightV

/-!
# Angular moments for the second kernel coefficient of master `I₅`

At fixed triangle parameters the two angular denominators combine by partial
fractions. Both resulting terms use the same squared logarithm.
-/

public section

open MeasureTheory Set Complex

namespace QED.ThreeLoopD

private noncomputable def i5C2MomentIntegrand (t v x C z : ℝ) : ℂ :=
  ((√(1 - z ^ 2) : ℝ) : ℂ) *
    ((C : ℂ) + log (i5V t x z) + (Real.log (1 - z ^ 2) : ℂ)) ^ 2 / i5V t v z

/-- The angular moment with a squared logarithm and one linear angular denominator. -/
noncomputable def i5C2AngularMoment (t v x C : ℝ) : ℂ :=
  ∫ z in Ioo (-1 : ℝ) 1, i5C2MomentIntegrand t v x C z

private theorem i5C2_continuous_sqLog :
    Continuous fun z : ℝ => √(1 - z ^ 2) * Real.log (1 - z ^ 2) ^ 2 := by
  have he (u : ℝ) : √u * Real.log u ^ 2 =
      16 * (√(√u) * Real.log (√(√u))) ^ 2 := by
    rcases le_or_gt 0 u with hu | hu
    · rw [Real.log_sqrt (Real.sqrt_nonneg u), Real.log_sqrt hu, mul_pow,
        Real.sq_sqrt (Real.sqrt_nonneg u)]
      ring
    · rw [Real.sqrt_eq_zero_of_nonpos hu.le, Real.sqrt_zero]
      ring
  simp_rw [he]
  exact ((Real.continuous_mul_log.comp (by fun_prop :
    Continuous fun z : ℝ => √(√(1 - z ^ 2)))).pow 2).const_mul 16

private theorem i5C2_integrableOn_moment {t v x : ℝ} (ht : 0 < t)
    (hv : 0 < v) (hvt : v < √t) (hx : 0 < x) (hxt : x < √t) (C : ℝ) :
    IntegrableOn (i5C2MomentIntegrand t v x C) (Ioo (-1 : ℝ) 1) := by
  have hL : Continuous fun z => (C : ℂ) + log (i5V t x z) :=
    continuous_const.add (continuous_log_i5V hx hxt)
  have hs : Continuous fun z : ℝ => ((√(1 - z ^ 2) : ℝ) : ℂ) := by fun_prop
  have hsL := continuous_ofReal.comp continuous_i5SqLog
  have hsL2 := continuous_ofReal.comp i5C2_continuous_sqLog
  have he : i5C2MomentIntegrand t v x C = fun z =>
      (((√(1 - z ^ 2) : ℝ) : ℂ) * ((C : ℂ) + log (i5V t x z)) ^ 2 +
        (2 * ((C : ℂ) + log (i5V t x z))) * ((√(1 - z ^ 2) * Real.log (1 - z ^ 2) : ℝ) : ℂ) +
        ((√(1 - z ^ 2) * Real.log (1 - z ^ 2) ^ 2 : ℝ) : ℂ)) / i5V t v z := by
    funext z
    unfold i5C2MomentIntegrand
    push_cast
    ring
  rw [he]
  exact (continuous_div_i5V ht hv hvt
    (((hs.mul (hL.pow 2)).add ((hL.const_mul 2).mul hsL)).add
      hsL2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Partial fraction reduction of the second angular coefficient at fixed triangle parameters. -/
theorem i5C2_integral_triangle_angular_two {t : ℝ} (ht : 0 < t) {q : ℝ × ℝ}
    (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    (∫ z in Ioo (-1 : ℝ) 1, i5C2TriangleAngular t (z, q) 2) =
      let x := i5xq t q
      let C := Real.log q.2 - 2 * Real.log (1 + q.1 + q.2)
      ((2 * (1 + q.1 + q.2) * (q.2 ^ 2 + q.1 * t) : ℝ) : ℂ)⁻¹ *
        (i5C2AngularMoment t (i5xA t t) x C - i5C2AngularMoment t x x C) := by
  obtain ⟨a, c⟩ := q
  have ha : 0 < a := hq.1
  have hc : 0 < c := hq.2
  set D := c ^ 2 + a * t
  set U := 1 + a + c
  set y := i5xA t t
  set x := i5xq t (a, c)
  set C := Real.log c - 2 * Real.log U
  have hD : 0 < D := by positivity
  have hU : 0 < U := by positivity
  have hT : 0 < t + D / c := by positivity
  have hy : 0 < y := i5xA_pos ht ht
  have hyt : y < √t := i5xA_lt ht ht
  have hx : 0 < x := i5xA_pos ht hT
  have hxt : x < √t := i5xA_lt ht hT
  have hyi : t / y - y = t := i5xA_inv ht ht
  have hxi : t / x - x = t + D / c := i5xA_inv ht hT
  change _ = ((2 * U * D : ℝ) : ℂ)⁻¹ *
    (i5C2AngularMoment t y x C - i5C2AngularMoment t x x C)
  unfold i5C2AngularMoment
  rw [← integral_sub (i5C2_integrableOn_moment ht hy hyt hx hxt C)
    (i5C2_integrableOn_moment ht hx hxt hx hxt C), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z _
  have hW : i5W t z = i5V t y z := by
    unfold i5W i5V
    rw [hyi]
    push_cast
    ring
  have hV : i5V t x z = i5W t z + ((D / c : ℝ) : ℂ) := by
    unfold i5W i5V
    rw [hxi]
    push_cast
    ring
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  have hU' : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  have hX : i5X t (i5W t z) (a, c) = (c : ℂ) * i5V t x z := by
    rw [hV]
    change (D : ℂ) + (c : ℂ) * i5W t z = _
    push_cast
    field_simp
    ring
  have hvx := i5V_ne_zero ht hx hxt z
  have hw : i5W t z ≠ 0 := hW ▸ i5V_ne_zero ht hy hyt z
  simp only [i5C2TriangleAngular, i13Cauchy, Finset.sum_range_succ, Finset.sum_range_zero,
    i5WtC, i5TriFC, i5TriL, i5C2MomentIntegrand, hX, log_ofReal_mul hc hvx]
  norm_num [Nat.factorial]
  rw [← hW]
  have hpartial : (i5W t z)⁻¹ - (i5V t x z)⁻¹ =
      (D : ℂ) / c / (i5W t z * i5V t x z) := by
    calc
      _ = (i5V t x z - i5W t z) / (i5W t z * i5V t x z) := by
        field_simp
      _ = _ := by rw [hV, add_sub_cancel_left, ofReal_div]
  rw [div_eq_mul_inv _ (i5W t z), div_eq_mul_inv _ (i5V t x z), ← mul_sub, hpartial]
  unfold C
  have hUeq : (U : ℂ) = 1 + (a : ℂ) + (c : ℂ) := by simp [U]
  rw [← hUeq]
  push_cast
  field_simp
  ring

/-- The nonconstant part of the normalized quadratic angular moment. -/
@[expose] noncomputable def i5C2AngularCorrection (k a : ℝ) : ℝ :=
  2 * (∫ j in Ioo 0 a,
    i5C2AngularA k j * i5C2AngularJ k j + i5C2AngularB k j * i5C2AngularJ j j) +
  2 * (∫ j in Ioo 0 a,
    i5C2AngularA k j * i5C2AngularW k + i5C2AngularB k j * i5C2AngularW j) +
  i5C2AngularW2 k

private theorem i5C2_integral_Dk_sq {k a : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (C : ℝ) :
    (∫ z in Ioo (-1 : ℝ) 1, ((√(1 - z ^ 2) : ℝ) : ℂ) *
      ((C : ℂ) + log (i5Dk a z) + (Real.log (1 - z ^ 2) : ℂ)) ^ 2 / i5Dk k z) =
      ((Real.pi / 2 * (C ^ 2 + 2 * C * (i5C2AngularJ k a + i5C2AngularW k) +
        i5C2AngularCorrection k a) : ℝ) : ℂ) := by
  let s : ℝ → ℂ := fun z => ((√(1 - z ^ 2) : ℝ) : ℂ)
  let d : ℝ → ℂ := fun z => log (i5Dk a z)
  let sl : ℝ → ℂ := fun z => ((√(1 - z ^ 2) * Real.log (1 - z ^ 2) : ℝ) : ℂ)
  let sl2 : ℝ → ℂ := fun z => ((√(1 - z ^ 2) * Real.log (1 - z ^ 2) ^ 2 : ℝ) : ℂ)
  let divK (f : ℝ → ℂ) (z : ℝ) := f z / i5Dk k z
  have intK (f : ℝ → ℂ) (hf : Continuous f) : IntegrableOn (divK f) (Ioo (-1 : ℝ) 1) :=
    (Continuous.div hf (by unfold i5Dk; fun_prop)
      (i5Dk_ne_zero (by nlinarith [hk.1, hk.2]))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have cs : Continuous s := by unfold s; fun_prop
  have cd : Continuous d := continuous_log_i5Dk (by nlinarith [ha.1, ha.2])
  have cl : Continuous sl := continuous_ofReal.comp continuous_i5SqLog
  have cl2 : Continuous sl2 := continuous_ofReal.comp i5C2_continuous_sqLog
  have e (z : ℝ) : s z * ((C : ℂ) + d z + (Real.log (1 - z ^ 2) : ℂ)) ^ 2 / i5Dk k z =
      ((C : ℂ) ^ 2 * divK s z + (2 * C : ℂ) * divK (fun u => s u * d u) z +
        (2 * C : ℂ) * divK sl z) +
      (divK (fun u => s u * d u ^ 2) z + 2 * divK (fun u => sl u * d u) z + divK sl2 z) := by
    unfold divK sl sl2
    push_cast
    unfold s
    ring
  change (∫ z in Ioo (-1 : ℝ) 1, s z *
      ((C : ℂ) + d z + (Real.log (1 - z ^ 2) : ℂ)) ^ 2 / i5Dk k z) = _
  simp_rw [e]
  have i0 := (intK s cs).const_mul ((C : ℂ) ^ 2)
  have i1 := (intK (fun u => s u * d u) (cs.mul cd)).const_mul (2 * (C : ℂ))
  have i2 := (intK sl cl).const_mul (2 * (C : ℂ))
  have i3 := intK (fun u => s u * d u ^ 2) (cs.mul (cd.pow 2))
  have i4 := (intK (fun u => sl u * d u) (cl.mul cd)).const_mul (2 : ℂ)
  have i6 := intK sl2 cl2
  have hsum := integral_add ((i0.add i1).add i2) ((i3.add i4).add i6)
  have hleft := integral_add (i0.add i1) i2
  have hright := integral_add (i3.add i4) i6
  simp only [Pi.add_apply] at hsum hleft hright
  rw [hsum, hleft, hright, integral_add i0 i1, integral_add i3 i4]
  simp only [integral_const_mul, divK, s, d, sl, sl2]
  rw [i5_integral_angD hk, i5_integral_angLogDD hk ha, i5_integral_angLogW hk,
    integral_i5C2_angular_square ha hk, integral_i5C2_angular_mixed ha hk,
    integral_i5C2_angular_weight_sq hk]
  unfold i5C2AngularCorrection i5C2AngularJ i5C2AngularW
  push_cast
  ring

/-- All angular moments in `i5C2AngularMoment` reduced to real parameter integrals. -/
theorem i5C2_angular_moment_eq {t v x : ℝ} (ht : 0 < t)
    (hv : 0 < v) (hv' : v < √t) (hx : 0 < x) (hx' : x < √t) (C : ℝ) :
    i5C2AngularMoment t v x C =
      let k := v / √t
      let a := x / √t
      let A := C + Real.log (t / x)
      ((v / t * (Real.pi / 2) * (A ^ 2 +
        2 * A * (i5C2AngularJ k a + i5C2AngularW k) + i5C2AngularCorrection k a) : ℝ) : ℂ) := by
  let k := v / √t
  let a := x / √t
  let A := C + Real.log (t / x)
  have hk := i5V_k ht hv hv'
  have ha := i5V_k ht hx hx'
  have hxD : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hvC : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.ne'
  have e : i5C2MomentIntegrand t v x C = fun z =>
      ((v / t : ℝ) : ℂ) * (((√(1 - z ^ 2) : ℝ) : ℂ) *
        ((A : ℂ) + log (i5Dk a z) + (Real.log (1 - z ^ 2) : ℂ)) ^ 2 / i5Dk k z) := by
    funext u
    unfold i5C2MomentIntegrand
    rw [i5V_eq ht hx, i5V_eq ht hv, log_ofReal_mul (div_pos ht hx) (i5Dk_ne_zero hxD u)]
    unfold A
    push_cast
    field_simp
    ring
  unfold i5C2AngularMoment
  rw [e, integral_const_mul, i5C2_integral_Dk_sq hk ha A]
  dsimp only [A]
  push_cast
  ring

end QED.ThreeLoopD
