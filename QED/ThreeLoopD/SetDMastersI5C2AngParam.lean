/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C1Fub

/-!
# Parameter integrals for the second-order angular moments

Differentiate the angular logarithm in its parameter and use the same
two-denominator partial fractions as in the first coefficient. This reduces
the mixed and squared triangle logarithms to real parameter integrals.
-/

public section

open MeasureTheory Set Complex

namespace QED.ThreeLoopD

/-- The coefficient of `1 / D_k` in the partial fraction for the angular derivative. -/
@[expose] noncomputable def i5C2AngularA (k j : ℝ) : ℝ :=
  (k ^ 2 - 1 - 2 * k * j) / ((k - j) * (1 + j * k))

/-- The coefficient of `1 / D_j` in the partial fraction for the angular derivative. -/
@[expose] noncomputable def i5C2AngularB (k j : ℝ) : ℝ :=
  (1 + j ^ 2) / ((k - j) * (1 + j * k))

/-- The normalized first angular moment of the angular-weight logarithm. -/
@[expose] noncomputable def i5C2AngularW (k : ℝ) : ℝ :=
  -2 * Real.log 2 + (1 + k ^ 2) / k ^ 2 * Real.log (1 + k ^ 2)

/-- The normalized first angular moment of the triangle logarithm. -/
@[expose] noncomputable def i5C2AngularJ (k j : ℝ) : ℝ :=
  -j / k + (1 + k ^ 2) / k ^ 2 * Real.log (1 + k * j)

private theorem i5C2_angular_pf {j k : ℝ} (hj : j ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hjk : j ≠ k) (z : ℝ) :
    (-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z / i5Dk k z =
      (i5C2AngularA k j : ℂ) / i5Dk k z + (i5C2AngularB k j : ℂ) / i5Dk j z := by
  have hj0 : (j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hj.1.ne'
  have hjk' : (k : ℂ) - j ≠ 0 := by
    rw [← ofReal_sub]
    exact ofReal_ne_zero.mpr (sub_ne_zero.mpr hjk.symm)
  have h1 : (1 : ℂ) + (j : ℂ) * k ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_one, ← ofReal_add]
    have hj0r := hj.1
    have hk0r := hk.1
    exact ofReal_ne_zero.mpr (by positivity)
  have hDj := i5Dk_ne_zero (show j ^ 2 < 1 by nlinarith [hj.1, hj.2]) z
  have hDk := i5Dk_ne_zero (show k ^ 2 < 1 by nlinarith [hk.1, hk.2]) z
  rw [i5Dk_eq] at hDj hDk
  rw [i5Dk_eq, i5Dk_eq, i5_pf_Dk hj0 hjk' h1 hDj hDk]
  unfold i5C2AngularA i5C2AngularB
  push_cast
  field_simp
  ring

private theorem i5C2_integral_angular_pf {j k : ℝ}
    (hj : j ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hjk : j ≠ k)
    {f : ℝ → ℂ}
    (hi : IntegrableOn (fun z => f z / i5Dk k z) (Ioo (-1 : ℝ) 1))
    (hj' : IntegrableOn (fun z => f z / i5Dk j z) (Ioo (-1 : ℝ) 1)) :
    (∫ z in Ioo (-1 : ℝ) 1, f z * ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z)
      / i5Dk k z) =
      (i5C2AngularA k j : ℂ) * (∫ z in Ioo (-1 : ℝ) 1, f z / i5Dk k z) +
      (i5C2AngularB k j : ℂ) * (∫ z in Ioo (-1 : ℝ) 1, f z / i5Dk j z) := by
  have h (z : ℝ) : f z * ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z) / i5Dk k z =
      (i5C2AngularA k j : ℂ) * (f z / i5Dk k z) +
      (i5C2AngularB k j : ℂ) * (f z / i5Dk j z) := by
    rw [mul_div_assoc, i5C2_angular_pf hj hk hjk]
    ring
  simp_rw [h]
  rw [integral_add (hi.const_mul _) (hj'.const_mul _), integral_const_mul, integral_const_mul]

private theorem i5C2_continuousOn_angular_param {a : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ => i5Dk p.2 p.1) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a) := by
  unfold i5Dk
  fun_prop

private theorem i5C2_param_sq_lt {a j : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hj : j ∈ Icc 0 a) : j ^ 2 < 1 := by
  nlinarith [hj.1, hj.2, ha.2]

private theorem i5C2_integrableOn_param {a k : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a)) :
    Integrable (fun p : ℝ × ℝ => f p *
        ((-2 * (p.2 : ℂ) - 2 * ((p.1 : ℂ) * I)) / i5Dk p.2 p.1) / i5Dk k p.1)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo 0 a))) := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hc : ContinuousOn (fun p : ℝ × ℝ => f p *
      ((-2 * (p.2 : ℂ) - 2 * ((p.1 : ℂ) * I)) / i5Dk p.2 p.1) / i5Dk k p.1)
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a) :=
    (hf.mul (ContinuousOn.div (by fun_prop) i5C2_continuousOn_angular_param
    (fun p hp => i5Dk_ne_zero (i5C2_param_sq_lt ha hp.2) p.1))).div
    (by unfold i5Dk; fun_prop) fun p _ => i5Dk_ne_zero hk2 p.1
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem i5C2_integrableOn_div_Dk {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn (fun z => f z / i5Dk k z) (Ioo (-1 : ℝ) 1) :=
  (Continuous.div hf (by unfold i5Dk; fun_prop)
    (i5Dk_ne_zero (by nlinarith [hk.1, hk.2]))).integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Parameter integral for the product of the angular-weight and triangle logarithms. -/
theorem integral_i5C2_angular_mixed {a k : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (∫ z in Ioo (-1 : ℝ) 1,
      ((√(1 - z ^ 2) * Real.log (1 - z ^ 2) : ℝ) : ℂ) * log (i5Dk a z) / i5Dk k z) =
      ((Real.pi / 2 * ∫ j in Ioo 0 a,
        i5C2AngularA k j * i5C2AngularW k + i5C2AngularB k j * i5C2AngularW j : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun z => ((√(1 - z ^ 2) * Real.log (1 - z ^ 2) : ℝ) : ℂ)
  have hf : Continuous f := continuous_ofReal.comp continuous_i5SqLog
  let F : ℝ → ℝ → ℂ := fun z j => f z *
    ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z) / i5Dk k z
  have hF (z : ℝ) : f z * log (i5Dk a z) / i5Dk k z =
      ∫ j in Ioo 0 a, F z j := by
    rw [i5_log_Dk_eq ha z, intervalIntegral.integral_of_le ha.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_div]
  change (∫ z in Ioo (-1 : ℝ) 1, f z * log (i5Dk a z) / i5Dk k z) = _
  simp_rw [hF]
  rw [integral_integral_swap (i5C2_integrableOn_param ha hk
    (hf.comp continuous_fst).continuousOn)]
  rw [← integral_const_mul, ← integral_complex_ofReal]
  apply setIntegral_congr_ae measurableSet_Ioo
  filter_upwards [(countable_singleton k).ae_notMem (volume : Measure ℝ)] with j hjk hj
  have hj' : j ∈ Ioo (0 : ℝ) 1 := ⟨hj.1, hj.2.trans ha.2⟩
  unfold F
  rw [i5C2_integral_angular_pf hj' hk hjk (i5C2_integrableOn_div_Dk hk hf)
    (i5C2_integrableOn_div_Dk hj' hf)]
  unfold f
  rw [i5_integral_angLogW hk, i5_integral_angLogW hj']
  unfold i5C2AngularW
  push_cast
  ring

private theorem i5C2_log_Dk_sq_eq {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    log (i5Dk a z) ^ 2 = 2 * ∫ j in Ioo 0 a,
      log (i5Dk j z) * ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z) := by
  have hD : ContinuousOn (fun j => i5Dk j z) (uIcc 0 a) := by
    unfold i5Dk
    fun_prop
  have hpos : ∀ j ∈ uIcc 0 a, i5Dk j z ∈ slitPlane := by
    intro j hj
    rw [uIcc_of_le ha.1.le] at hj
    exact mem_slitPlane_iff.mpr (Or.inl (by rw [re_i5Dk]; linarith [i5C2_param_sq_lt ha hj]))
  have hne : ∀ j ∈ uIcc 0 a, i5Dk j z ≠ 0 := fun j hj => slitPlane_ne_zero (hpos j hj)
  have hc : ContinuousOn (fun j : ℝ =>
      2 * log (i5Dk j z) * ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z)) (uIcc 0 a) :=
    (continuousOn_const.mul (hD.clog hpos)).mul (ContinuousOn.div (by fun_prop) hD hne)
  have hd : ∀ j ∈ uIcc 0 a, HasDerivAt (fun j => log (i5Dk j z) ^ 2)
      (2 * log (i5Dk j z) * ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z)) j := by
    intro j hj
    have h := (hasDerivAt_i5Dk j z).clog_real (hpos j hj)
    have he : (fun b => log (i5Dk b z) ^ 2) =
        (fun b => log (i5Dk b z)) * (fun b => log (i5Dk b z)) := by
      funext b
      exact pow_two _
    rw [he]
    exact (h.mul h).congr_deriv (by ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_of_le ha.1.le, integral_Ioc_eq_integral_Ioo] at h
  have he : i5Dk 0 z = 1 := by unfold i5Dk; simp
  rw [he, log_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
  rw [← h, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun j _ => by ring

/-- Parameter integral for the square of the triangle logarithm. -/
theorem integral_i5C2_angular_square {a k : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (∫ z in Ioo (-1 : ℝ) 1, ((√(1 - z ^ 2) : ℝ) : ℂ) * log (i5Dk a z) ^ 2 / i5Dk k z) =
      ((Real.pi * ∫ j in Ioo 0 a,
        i5C2AngularA k j * i5C2AngularJ k j + i5C2AngularB k j * i5C2AngularJ j j : ℝ) : ℂ) := by
  let f : ℝ → ℝ → ℂ := fun z j => ((√(1 - z ^ 2) : ℝ) : ℂ) * log (i5Dk j z)
  let F : ℝ → ℝ → ℂ := fun z j => f z j *
    ((-2 * (j : ℂ) - 2 * ((z : ℂ) * I)) / i5Dk j z) / i5Dk k z
  have hF (z : ℝ) : ((√(1 - z ^ 2) : ℝ) : ℂ) * log (i5Dk a z) ^ 2 / i5Dk k z =
      2 * ∫ j in Ioo 0 a, F z j := by
    rw [i5C2_log_Dk_sq_eq ha z, ← mul_left_comm, mul_div_assoc, ← integral_const_mul,
      ← integral_div]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun j _ => ?_
    unfold F f
    ring
  have hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a) :=
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => ((√(1 - p.1 ^ 2) : ℝ) : ℂ))
      (Icc (-1 : ℝ) 1 ×ˢ Icc 0 a)).mul (i5C2_continuousOn_angular_param.clog fun p hp =>
      mem_slitPlane_iff.mpr (Or.inl (by rw [re_i5Dk]; linarith [i5C2_param_sq_lt ha hp.2])))
  simp_rw [hF]
  rw [integral_const_mul, integral_integral_swap (i5C2_integrableOn_param ha hk hf)]
  have he :
      (∫ j in Ioo 0 a, ∫ z in Ioo (-1 : ℝ) 1, F z j) =
        (((Real.pi / 2) * ∫ j in Ioo 0 a,
          i5C2AngularA k j * i5C2AngularJ k j + i5C2AngularB k j * i5C2AngularJ j j : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [(countable_singleton k).ae_notMem (volume : Measure ℝ)] with j hjk hj
    have hj' : j ∈ Ioo (0 : ℝ) 1 := ⟨hj.1, hj.2.trans ha.2⟩
    have hc : Continuous (fun z => f z j) :=
      (by fun_prop : Continuous fun z : ℝ => ((√(1 - z ^ 2) : ℝ) : ℂ)).mul
        (continuous_log_i5Dk (by nlinarith [hj'.1, hj'.2]))
    unfold F
    rw [i5C2_integral_angular_pf hj' hk hjk (i5C2_integrableOn_div_Dk hk hc)
      (i5C2_integrableOn_div_Dk hj' hc)]
    unfold f
    rw [i5_integral_angLogDD hk hj', i5_integral_angLogDD hj' hj']
    unfold i5C2AngularJ
    push_cast
    ring
  rw [he]
  push_cast
  ring

end QED.ThreeLoopD
