/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Angular
public import QED.ThreeLoopD.SetDMastersI5C1Ftc
public import QED.ThreeLoopD.SetDMastersI5C1Sub

/-!
# Real triangle representation of the second kernel coefficient

After taking the angular moments, use the same signed triangle substitution
as in the first coefficient. The resulting inner integrand is quadratic in
the shifted triangle logarithm.
-/

public section

open MeasureTheory Set Complex

namespace QED.ThreeLoopD

/-- The angular polynomial with the factor from the resolvent `V_v`. -/
@[expose] noncomputable def i5C2AngularPoly (t v x A : ℝ) : ℝ :=
  let k := v / √t
  let a := x / √t
  v * (A ^ 2 + 2 * A * (i5C2AngularJ k a + i5C2AngularW k) + i5C2AngularCorrection k a)

/-- The real integrand of the second kernel contribution in the variables `(v,c)`. -/
@[expose] noncomputable def i5C2KernelUV (ξ v c : ℝ) : ℝ :=
  let y := 1 - ξ
  let t := y ^ 2 / ξ
  let x := v * y
  let u := i5U ξ v
  let U := (c + x) * (t / x - c) / t
  let A := Real.log c - 2 * Real.log U + Real.log (t / x)
  ((y / ξ) * (1 / v ^ 2 + ξ)) / (2 * t * u * U) *
    (i5C2AngularPoly t y x A - i5C2AngularPoly t x x A)

private noncomputable def i5C2KernelQ (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  (2 * t / Real.pi) * (∫ z in Ioo (-1 : ℝ) 1, i5C2TriangleAngular t (z, q) 2).re

private theorem i5C2KernelQ_measurable (t : ℝ) : Measurable (i5C2KernelQ t) := by
  have hm := (StronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo (-1 : ℝ) 1))
    ((measurable_i5C2TriangleAngular t 2).comp measurable_swap).stronglyMeasurable).measurable
  exact measurable_const.mul (measurable_re.comp hm)

private theorem i5C2KernelQ_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (i5C2KernelQ t) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
  ((integrableOn_i5C2TriangleAngular_inner ht 2).re).const_mul _

private theorem i5C2KernelQ_eq {t : ℝ} (ht : 0 < t) {q : ℝ × ℝ}
    (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
    i5C2KernelQ t q =
      let y := i5xA t t
      let x := i5xq t q
      let A := Real.log q.2 - 2 * Real.log (1 + q.1 + q.2) + Real.log (t / x)
      (i5C2AngularPoly t y x A - i5C2AngularPoly t x x A) /
        (2 * (1 + q.1 + q.2) * (q.2 ^ 2 + q.1 * t)) := by
  have hq1 : 0 < q.1 := hq.1
  have hq2 : 0 < q.2 := hq.2
  have hT : 0 < t + (q.2 ^ 2 + q.1 * t) / q.2 := by positivity
  unfold i5C2KernelQ
  rw [i5C2_integral_triangle_angular_two ht hq]
  simp only
  have hx : 0 < i5xq t q := i5xA_pos ht hT
  have hx' : i5xq t q < √t := i5xA_lt ht hT
  rw [i5C2_angular_moment_eq ht (i5xA_pos ht ht) (i5xA_lt ht ht) hx hx',
    i5C2_angular_moment_eq ht hx hx' hx hx']
  simp only [← ofReal_sub, ← ofReal_inv, ← ofReal_mul, ofReal_re]
  unfold i5C2AngularPoly
  have hπ := Real.pi_pos.ne'
  field_simp

private theorem i5C2KernelUV_eq {ξ v c : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo 0 (i5U ξ v)) :
    |-((1 - ξ) / ξ * (1 / v ^ 2 + ξ))| * (|c / ((1 - ξ) ^ 2 / ξ)| *
      i5C2KernelQ ((1 - ξ) ^ 2 / ξ) (c * (i5U ξ v - c) / ((1 - ξ) ^ 2 / ξ), c)) =
      i5C2KernelUV ξ v c := by
  have hx0 := hξ.1
  have hy : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have hv0 := hv.1
  have hc0 := hc.1
  set y := 1 - ξ
  set t := y ^ 2 / ξ
  set x := v * y
  set u := i5U ξ v
  have ht0 : 0 < t := by positivity
  have hx : 0 < x := by positivity
  have hu : 0 < u := hc.1.trans hc.2
  set a := c * (u - c) / t
  have ha : 0 < a := by
    have := sub_pos.mpr hc.2
    positivity
  have hux : u = t / x - x - t := i5U_eq hξ hv.1
  have hyi : t / y - y = t := by
    dsimp [t, y]
    field_simp
  have hY : i5xA t t = y := by
    have h := i5xA_inv' ht0 hy
    rwa [hyi] at h
  have hD : c ^ 2 + a * t = c * u := by dsimp [a]; field_simp; ring
  have hUU : 1 + a + c = (c + x) * (t / x - c) / t := by
    dsimp only [a]
    rw [hux]
    field_simp
    ring
  have hT : t + (c ^ 2 + a * t) / c = t / x - x := by
    rw [hD, mul_div_cancel_left₀ _ hc0.ne', hux]
    ring
  have hxq : i5xq t (a, c) = x := by
    unfold i5xq
    simp only
    rw [hT, i5xA_inv' ht0 hx]
  have hJ : 0 < (y / ξ) * (1 / v ^ 2 + ξ) := by positivity
  have hQ : (a, c) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨ha, hc0⟩
  change |-((y / ξ) * (1 / v ^ 2 + ξ))| * (|c / t| * i5C2KernelQ t (a, c)) = _
  rw [abs_neg, abs_of_pos hJ, abs_of_pos (div_pos hc0 ht0), i5C2KernelQ_eq ht0 hQ]
  simp only
  rw [hY, hxq, hD]
  let U := (c + x) * (t / x - c) / t
  let A := Real.log c - 2 * Real.log U + Real.log (t / x)
  change _ = (y / ξ * (1 / v ^ 2 + ξ)) / (2 * t * u * U) *
    (i5C2AngularPoly t y x A - i5C2AngularPoly t x x A)
  unfold A U
  rw [← hUU]
  have hU0 : 0 < 1 + a + c := by positivity
  field_simp

private theorem i5C2_kernel_normalize {t : ℝ} (ht : 0 < t) :
    t * (i5KerC t 2).re =
      (2 * Real.log 2 ^ 2 - 2 * Real.log 2 + 2 - Real.pi ^ 2 / 6 -
          (1 - 2 * Real.log 2) ^ 2) * i5F0 (i13Xi t) +
      (1 - 2 * Real.log 2) * i5K1x (i13Xi t) + 2 * t / Real.pi * (i5KerIC t 2).re := by
  let N := 1 - 2 * Real.log 2
  let M := 2 * Real.log 2 ^ 2 - 2 * Real.log 2 + 2 - Real.pi ^ 2 / 6
  have h : i5KerC t 2 = ((M - N ^ 2 : ℝ) : ℂ) * i5Ker 0 t +
      (N : ℂ) * i5KerC t 1 + ((2 / Real.pi : ℝ) : ℂ) * i5KerIC t 2 := by
    rw [i5KerC_two_eq ht, i5KerC_one_eq ht]
    unfold M N
    push_cast
    ring
  have h0 : t * (i5Ker 0 t).re = i5F0 (i13Xi t) := by
    rw [i5Ker_zero_eq ht, ofReal_re]
    field_simp
  have hξ : i13Xi t ∈ Ioo (0 : ℝ) 1 := ⟨i13Xi_pos ht.le, i13Xi_lt_one ht⟩
  have h1 := i5KerC_one_eq_repv hξ
  rw [← i13Xi_t ht.le, integral_i5K1G hξ, integral_i5K1I hξ] at h1
  have hr := congrArg Complex.re h1
  change ((t : ℂ) * i5KerC t 1).re = _ at hr
  rw [re_ofReal_mul, ofReal_re] at hr
  rw [h]
  simp only [add_re, re_ofReal_mul]
  change _ = (M - N ^ 2) * i5F0 (i13Xi t) + N * i5K1x (i13Xi t) + _
  rw [← h0, ← hr]
  ring

/-- The second kernel coefficient reduced to the real triangle integrals. -/
theorem i5C2_kernel_rep {t : ℝ} (ht : 0 < t) :
    t * (i5KerC t 2).re =
      (2 * Real.log 2 ^ 2 - 2 * Real.log 2 + 2 - Real.pi ^ 2 / 6 -
          (1 - 2 * Real.log 2) ^ 2) * i5F0 (i13Xi t) +
      (1 - 2 * Real.log 2) * i5K1x (i13Xi t) +
      ∫ v in Ioo (0 : ℝ) 1, ∫ c in Ioo 0 (i5U (i13Xi t) v), i5C2KernelUV (i13Xi t) v c := by
  rw [i5C2_kernel_normalize ht]
  congr 1
  have hre := integral_re (integrableOn_i5C2TriangleAngular_inner ht 2)
  change (∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    (∫ z in Ioo (-1 : ℝ) 1, i5C2TriangleAngular t (z, q) 2).re) =
    (∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ∫ z in Ioo (-1 : ℝ) 1, i5C2TriangleAngular t (z, q) 2).re at hre
  rw [i5KerIC_eq_integral_i5C2TriangleAngular ht, ← hre, ← integral_const_mul]
  change (∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), i5C2KernelQ t q) = _
  generalize he : i13Xi t = ξ
  have hξ : ξ ∈ Ioo (0 : ℝ) 1 := he ▸ ⟨i13Xi_pos ht.le, i13Xi_lt_one ht⟩
  have htξ : t = (1 - ξ) ^ 2 / ξ := he ▸ i13Xi_t ht.le
  rw [htξ]
  have ht' : 0 < (1 - ξ) ^ 2 / ξ := htξ ▸ ht
  rw [i5_integral_sub_ac hξ (i5C2KernelQ_measurable _) (i5C2KernelQ_integrable ht')]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun c hc => i5C2KernelUV_eq hξ hv hc

/-- The pushforward through the triangle substitutions is integrable. -/
theorem integrableOn_i5C2KernelUV_inner {ξ : ℝ} (hξ : ξ ∈ Ioo 0 1) :
    IntegrableOn (fun v => ∫ c in Ioo 0 (i5U ξ v), i5C2KernelUV ξ v c) (Ioo 0 1) := by
  let t := (1 - ξ) ^ 2 / ξ
  have hx0 := hξ.1
  have hx1 := sub_pos.mpr hξ.2
  have ht : 0 < t := by unfold t; positivity
  let f := i5C2KernelQ t
  let g := fun u => ∫ c in Ioi (0 : ℝ), i5SubG t f (c, u)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    (integrable_i5SubG ht (i5C2KernelQ_measurable t)
      (i5C2KernelQ_integrable ht)).integral_prod_right
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (g := g)
    measurableSet_Ioo (fun v hv => (hasDerivAt_i5U hξ hv.1).hasDerivWithinAt)
    (i5U_injOn hξ)
  rw [i5U_image hξ] at h
  apply (h.1 hg).congr_fun _ measurableSet_Ioo
  intro v hv
  have he : (fun c => i5SubG t f (c, i5U ξ v)) =
      (Iio (i5U ξ v)).indicator (fun c => |c / t| * f (c * (i5U ξ v - c) / t, c)) := by
    funext c
    simp only [i5SubG, indicator, mem_Iio]
  change |(-((1 - ξ) / ξ * (1 / v ^ 2 + ξ)))| •
      (∫ c in Ioi (0 : ℝ), i5SubG t f (c, i5U ξ v)) =
    ∫ c in Ioo 0 (i5U ξ v), i5C2KernelUV ξ v c
  rw [smul_eq_mul, he, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun c hc => i5C2KernelUV_eq hξ hv hc

end QED.ThreeLoopD
