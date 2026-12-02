/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15Def
import QED.ThreeLoopD.SetDMastersI15Analytic
import QED.DimReg.OneLoopBridge
import QED.DimReg.BetaPrimeNested

/-!
# The unsubtracted sunrise integral in I₁₅

The integrand is holomorphic throughout the positive half-plane.
On the strip below real part one, its two subtractions integrate
to the explicit terms in `QED/ThreeLoopD/SetDMastersI15Def.lean`.
-/

public section

open Complex Filter Metric MeasureTheory Set QED.DimReg

namespace QED.ThreeLoopD

private abbrev i15Square : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

private noncomputable def i15Density (ε : ℂ) (z : ℝ × ℝ) : ℂ :=
  i15Wt ε z.1 z.2 * (i9Poly z.1 z.2 1 : ℂ) ^ (1 - 2 * ε)

private theorem measurable_i15Density (ε : ℂ) : Measurable (i15Density ε) := by
  unfold i15Density i15Wt i9Poly
  fun_prop

private theorem i15Poly_bounds {x u : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    let c := x * (1 - x)
    let p := i9Poly x u 1
    0 < p ∧ p ≤ 1 ∧ c * u ≤ p ^ 2 := by
  let c := x * (1 - x)
  let p := i9Poly x u 1
  have hc : 0 < c := i9_c_pos hx
  have hc' : c ≤ 1 / 4 := i9_c_le x
  have hP : p = c * (1 - u) ^ 2 + u := by simp [p, i9Poly, c]
  have hu₀ := hu.1
  have hu₁ := hu.2
  have hp₁ : u ≤ p := by
    rw [hP]
    exact le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _))
  have hp₂ : c ≤ p := by
    have H : 0 ≤ u * (1 - 2 * c + c * u) := by
      exact mul_nonneg hu₀.le (by nlinarith [mul_nonneg hc.le hu₀.le])
    linarith [show p - c = u * (1 - 2 * c + c * u) by rw [hP]; ring]
  refine ⟨hu₀.trans_le hp₁, ?_, ?_⟩
  · have H : 0 ≤ (1 - u) * (1 - c * (1 - u)) := by
      have hon : c * (1 - u) ≤ c := mul_le_of_le_one_right hc.le (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
    linarith [show 1 - p = (1 - u) * (1 - c * (1 - u)) by rw [hP]; ring]
  · simpa only [pow_two] using mul_le_mul hp₂ hp₁ hu₀.le (hu₀.trans_le hp₁).le

private theorem i15Density_norm_le {ε : ℂ} {a : ℝ} (ha : a ≤ 1 / 2) (hε : a ≤ ε.re)
    {z : ℝ × ℝ} (hz : z ∈ i15Square) :
    ‖i15Density ε z‖ ≤ (z.1 * (1 - z.1)) ^ (a - 1) * z.2 ^ (a - 1) := by
  let c := z.1 * (1 - z.1)
  let u := z.2
  let p := i9Poly z.1 u 1
  have hc : 0 < c := i9_c_pos hz.1
  have hc₁ : c ≤ 1 := (i9_c_le z.1).trans (by norm_num)
  have hu : 0 < u := hz.2.1
  have hu₁ : u ≤ 1 := hz.2.2.le
  obtain ⟨hp, hp₁, hcu⟩ := i15Poly_bounds hz.1 hz.2
  change ‖(c : ℂ) ^ (ε - 1) * (u : ℂ) ^ (ε - 1) * (p : ℂ) ^ (1 - 2 * ε)‖ ≤ _
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hc, norm_cpow_eq_rpow_re_of_pos hu,
    norm_cpow_eq_rpow_re_of_pos hp]
  simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  change c ^ (ε.re - 1) * u ^ (ε.re - 1) * p ^ (1 - 2 * ε.re) ≤ c ^ (a - 1) * u ^ (a - 1)
  rw [← Real.mul_rpow hc.le hu.le, ← Real.mul_rpow hc.le hu.le]
  have hcupos : 0 < c * u := mul_pos hc hu
  have hcu₁ : c * u ≤ 1 := (mul_le_of_le_one_right hc.le hu₁).trans hc₁
  by_cases h : ε.re ≤ 1 / 2
  · have hp' : p ^ (1 - 2 * ε.re) ≤ 1 := Real.rpow_le_one hp.le hp₁ (by linarith)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hcupos.le _) hp').trans
      (Real.rpow_le_rpow_of_exponent_ge hcupos hcu₁ (by linarith))
  · have hP : p ^ (1 - 2 * ε.re) ≤ (c * u) ^ (1 / 2 - ε.re) := by
      have H := Real.rpow_le_rpow_of_nonpos hcupos hcu (show 1 / 2 - ε.re ≤ 0 by linarith)
      rwa [← Real.rpow_natCast p 2, ← Real.rpow_mul hp.le,
        show (↑(2 : ℕ) : ℝ) * (1 / 2 - ε.re) = 1 - 2 * ε.re by push_cast; ring] at H
    calc
      _ ≤ (c * u) ^ (ε.re - 1) * (c * u) ^ (1 / 2 - ε.re) :=
        mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hcupos.le _)
      _ = (c * u) ^ (1 / 2 - 1 : ℝ) := by rw [← Real.rpow_add hcupos]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hcupos hcu₁ (by linarith)

private theorem i15Density_majorant {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℝ × ℝ => (z.1 * (1 - z.1)) ^ (a - 1) * z.2 ^ (a - 1))
      i15Square := by
  unfold IntegrableOn i15Square
  rw [volume_restrict_prod2]
  exact (integrableOn_mul_one_sub_rpow_Ioo (by linarith)).mul_prod
    (integrableOn_rpow_Ioo (by linarith))

private theorem integrableOn_i15Density {ε : ℂ} (hε : 0 < ε.re) :
    IntegrableOn (i15Density ε) i15Square := by
  let a := min ε.re (1 / 2)
  exact (i15Density_majorant (lt_min hε (by norm_num))).mono'
    (measurable_i15Density ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) fun _ hz =>
      i15Density_norm_le (min_le_right _ _) (min_le_left _ _) hz)

/-- The unsubtracted sunrise integral is analytic on the positive half-plane. -/
theorem analyticAt_i15Feyn_of_pos {ε : ℂ} (hε : 0 < ε.re) : AnalyticAt ℂ i15Feyn ε := by
  apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_
    ((isOpen_lt continuous_const continuous_re).mem_nhds hε)
  intro w hw
  change 0 < w.re at hw
  let a := min (w.re / 2) (1 / 2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have hm : MeasurableSet i15Square := measurableSet_Ioo.prod measurableSet_Ioo
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun ω => ∫ z in i15Square, i15Density ω z) w
  refine differentiableAt_integral_of_holomorphic (R := w.re / 2) (by positivity)
    (b := fun z : ℝ × ℝ => (z.1 * (1 - z.1)) ^ (a - 1) * z.2 ^ (a - 1))
    (i15Density_majorant ha) (fun ω _ => (measurable_i15Density ω).aestronglyMeasurable) ?_ ?_
  · refine ae_restrict_of_forall_mem hm fun z hz ω hω => ?_
    have he := (abs_re_le_norm (ω - w)).trans_lt (by rwa [mem_ball, dist_eq_norm] at hω)
    rw [sub_re, abs_sub_lt_iff] at he
    exact i15Density_norm_le (min_le_right _ _) ((min_le_left _ _).trans (by linarith [he.2])) hz
  · refine ae_restrict_of_forall_mem hm fun z hz ω _ => ?_
    have hp := (i15Poly_bounds hz.1 hz.2).1
    have hP : Differentiable ℂ (fun u : ℂ => (i9Poly z.1 z.2 1 : ℂ) ^ (1 - 2 * u)) :=
      Differentiable.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hp.ne'))
    exact ((differentiableAt_i15Wt (i9_c_pos hz.1) hz.2.1 ω).mul
      hP.differentiableAt).differentiableWithinAt

private noncomputable def i15BetaPair (a b : ℂ) (z : ℝ × ℝ) : ℂ :=
  ((z.1 * (1 - z.1) : ℝ) : ℂ) ^ (a - 1) * (z.2 : ℂ) ^ (b - 1)

private theorem integral_i15BetaPair {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (i15BetaPair a b) i15Square ∧
      (∫ z in i15Square, i15BetaPair a b z) = i9Beta a a / b := by
  have hA := betaIntegral_convergent ha ha
  have hB := betaIntegral_convergent hb (by simp : 0 < (1 : ℂ).re)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hA hB
  simp only [sub_self, cpow_zero, mul_one] at hB
  have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ((x * (1 - x) : ℝ) : ℂ) ^ (a - 1) = (x : ℂ) ^ (a - 1) * (1 - x) ^ (a - 1) := by
    rw [cpow_ofReal_mul hx.1.le (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  have hA' := hA.congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioo
  have hI := hA'.mul_prod hB
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn i15Square
    rw [volume_restrict_prod2]
    exact hI
  · rw [Measure.volume_eq_prod]
    unfold i15Square i15BetaPair
    rw [setIntegral_prod_mul (fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ) ^ (a - 1))
      (fun x : ℝ => (x : ℂ) ^ (b - 1)), setIntegral_congr_fun measurableSet_Ioo he]
    simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ ha ha,
      OneLoopBridge.integral_cpow_zero_one (by simp; linarith : -1 < (b - 1).re),
      show b - 1 + 1 = b by ring, i9Beta, div_eq_mul_inv, one_div]
    rfl

/-- On the common strip the subtracted and unsubtracted sunrise integrals agree. -/
theorem i15T_eq_i15Feyn {ε : ℂ} (hε : 0 < ε.re) (hε' : ε.re < 1) :
    i15T ε = i15Feyn ε := by
  have h₁ : 0 < (1 - ε).re := by simp; linarith
  obtain ⟨hI₁, he₁⟩ := integral_i15BetaPair hε h₁
  obtain ⟨hI₂, he₂⟩ := integral_i15BetaPair h₁ hε
  have hf := integrableOn_i15Density hε
  unfold i15T i15Closed i15K
  rw [← he₁, ← he₂]
  have he (z : ℝ × ℝ) (hz : z ∈ i15Square) :
      i15Wt ε z.1 z.2 * i15Psi ε z.1 z.2 =
        i15Density ε z - i15BetaPair ε (1 - ε) z - i15BetaPair (1 - ε) ε z := by
    have hc := ofReal_ne_zero.mpr (i9_c_pos hz.1).ne'
    have hu := ofReal_ne_zero.mpr hz.2.1.ne'
    unfold i15Density i15BetaPair i15Psi i15Wt
    rw [mul_sub, mul_sub]
    congr 1
    · congr 1
      rw [mul_assoc, ← cpow_add _ _ hu]
      congr 1
      ring
    · rw [mul_right_comm, ← cpow_add _ _ hc]
      congr 2
      ring
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) he]
  change _ + (∫ z in i15Square,
    ((i15Density ε - i15BetaPair ε (1 - ε)) - i15BetaPair (1 - ε) ε) z) = _
  have hsub := integral_sub (hf.sub hI₁) hI₂
  have he'' : (∫ z in i15Square, (i15Density ε - i15BetaPair ε (1 - ε) -
        i15BetaPair (1 - ε) ε) z) =
      (∫ z in i15Square, i15Density ε z) -
        (∫ z in i15Square, i15BetaPair ε (1 - ε) z) -
        (∫ z in i15Square, i15BetaPair (1 - ε) ε z) :=
    hsub.trans (congrArg (· - (∫ z in i15Square, i15BetaPair (1 - ε) ε z))
      (integral_sub hf hI₁))
  rw [he'']
  change _ = ∫ z in i15Square, i15Density ε z
  ring

end QED.ThreeLoopD
