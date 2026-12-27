/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Group IV(c): the integral over the photon parameter from its two halves

* `min_le_rpow`: for `s ≤ 1` the smaller of `1/s` and `B/√s` is at most `B^(1/8) s^(-15/16)`;
* `integral_halves`: a function with the bound of the line for `s ≤ 1` and for `s ≥ 1` is
  integrable, with the norm at most `16 (A B^(1/8) + A')`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.OpenPhoton

theorem min_le_rpow {s B : ℝ} (hs : 0 < s) (hB : 0 < B) :
    min (1 / s) (B / √s) ≤ B ^ (1 / 8 : ℝ) * s ^ (-(15 / 16) : ℝ) := by
  have h1 : 0 < 1 / s := by positivity
  have h2 : 0 < B / √s := by positivity
  set m := min (1 / s) (B / √s)
  have hm : 0 < m := lt_min h1 h2
  have e : m = m ^ (7 / 8 : ℝ) * m ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hm]; norm_num
  rw [e]
  refine (mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) (by norm_num))
    (Real.rpow_le_rpow hm.le (min_le_right _ _) (by norm_num)) (by positivity)
      (by positivity)).trans (le_of_eq ?_)
  have e1 : (1 / s) ^ (7 / 8 : ℝ) = s ^ (-(7 / 8) : ℝ) := by
    rw [Real.div_rpow zero_le_one hs.le, Real.one_rpow, Real.rpow_neg hs.le, one_div]
  have e2 : (B / √s) ^ (1 / 8 : ℝ) = B ^ (1 / 8 : ℝ) * s ^ (-(1 / 16) : ℝ) := by
    rw [Real.div_rpow hB.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le,
      Real.rpow_neg hs.le, div_eq_mul_inv]
    norm_num
  rw [e1, e2, mul_left_comm, ← Real.rpow_add hs]
  norm_num

theorem integral_halves {f : ℝ → ℂ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    {A A' B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, ‖f s‖ ≤ A * min (1 / s) (B / √s))
    (h2 : ∀ s : ℝ, 1 ≤ s → ‖f s‖ ≤ A' * s ^ (-(17 / 16) : ℝ)) :
    IntegrableOn f (Ioi 0) ∧ ∫ s in Ioi 0, ‖f s‖ ≤ 16 * (A * B ^ (1 / 8 : ℝ) + A') := by
  have u : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have g1 : IntegrableOn (fun s : ℝ => A * B ^ (1 / 8 : ℝ) * s ^ (-(15 / 16) : ℝ)) (Ioc 0 1) := by
    refine Integrable.const_mul ?_ _
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have g2 : IntegrableOn (fun s : ℝ => A' * s ^ (-(17 / 16) : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
  have b1 : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1),
      ‖f s‖ ≤ A * B ^ (1 / 8 : ℝ) * s ^ (-(15 / 16) : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => (h1 s hs).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (min_le_rpow hs.1 hB) hA))
  have b2 : ∀ᵐ s ∂volume.restrict (Ioi (1 : ℝ)), ‖f s‖ ≤ A' * s ^ (-(17 / 16) : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => h2 s (le_of_lt hs))
  have i1 : IntegrableOn f (Ioc 0 1) :=
    Integrable.mono' g1 (hf.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) b1
  have i2 : IntegrableOn f (Ioi 1) :=
    Integrable.mono' g2 (hf.mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) b2
  refine ⟨u ▸ i1.union i2, ?_⟩
  have v1 : ∫ s in Ioc (0 : ℝ) 1, s ^ (-(15 / 16) : ℝ) = 16 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have v2 : ∫ s in Ioi (1 : ℝ), s ^ (-(17 / 16) : ℝ) = 16 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num
  have d : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Ioc_disjoint_Ioi le_rfl
  rw [← u, setIntegral_union d measurableSet_Ioi i1.norm i2.norm]
  refine (add_le_add (integral_mono_ae i1.norm g1 b1) (integral_mono_ae i2.norm g2 b2)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, v1, v2]
  ring

end QED.FourLoop.OpenPhoton

end
