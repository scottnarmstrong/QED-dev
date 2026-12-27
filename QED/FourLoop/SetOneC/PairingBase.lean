/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces
public import QED.ChainProof.SetAKSKUVBCov

/-!
# Group I(c): bounds for the integral of a power over a triangle of squared masses

For `0 < γ ≤ 1` and `x, z > 0`, `∫₀¹ (x w + z (1 - w)) ^ (-1 - γ) dw ≤ 1 / (γ x z ^ γ)`
(`segment_le`). It gives two bounds for `knots f x y z` when `|f u| ≤ K u ^ (-2 - β)`:
`K / (β x y z ^ β)` and `K / (β² y z x ^ β)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.ChainProof.SetAKS
open QED.Integration.Feynman (simplexSet simplexPoint)

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {f : ℝ → ℝ} {x y z β γ K : ℝ}

/-- A point of the segment between two positive numbers is positive. -/
theorem segment_pos (hx : 0 < x) (hz : 0 < z) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    0 < x * w + z * (1 - w) := by
  rcases hw.1.eq_or_lt with h | h
  · simpa [← h] using hz
  · exact add_pos_of_pos_of_nonneg (mul_pos hx h) (mul_nonneg hz.le (sub_nonneg.mpr hw.2))

theorem segment_continuousOn (hx : 0 < x) (hz : 0 < z) (p : ℝ) :
    ContinuousOn (fun w : ℝ => (x * w + z * (1 - w)) ^ p) (Icc 0 1) :=
  ContinuousOn.rpow_const (by fun_prop) fun _ hw => Or.inl (segment_pos hx hz hw).ne'

/-- The integral of a power over the segment between `z` and `x`. -/
theorem segment_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hx : 0 < x) (hz : 0 < z) :
    ∫ w in (0 : ℝ)..1, (x * w + z * (1 - w)) ^ (-1 - γ) ≤ 1 / (γ * (x * z ^ γ)) := by
  have hxg := Real.rpow_pos_of_pos hx γ
  have hzg := Real.rpow_pos_of_pos hz γ
  rcases eq_or_ne x z with rfl | hne
  · have e (w : ℝ) : x * w + x * (1 - w) = x := by ring
    simp only [e, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, Real.rpow_neg hx.le, ← mul_inv,
      ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left (by positivity) hγ1)
  have hd : x - z ≠ 0 := sub_ne_zero.mpr hne
  have hD (w : ℝ) (hw : w ∈ uIcc (0 : ℝ) 1) : HasDerivAt
      (fun w : ℝ => -(x * w + z * (1 - w)) ^ (-γ) / (γ * (x - z)))
      ((x * w + z * (1 - w)) ^ (-1 - γ)) w := by
    rw [uIcc_of_le zero_le_one] at hw
    have h1 : HasDerivAt (fun w : ℝ => x * w + z * (1 - w)) (x - z) w := by
      have e : (fun w : ℝ => x * w + z * (1 - w)) = fun w => (x - z) * w + z := by
        funext w; ring
      rw [e]
      simpa using ((hasDerivAt_id w).const_mul (x - z)).add_const z
    have h2 := ((h1.rpow_const (p := -γ) (Or.inl (segment_pos hx hz hw).ne')).neg).div_const
      (γ * (x - z))
    convert h2 using 1
    rw [show -γ - 1 = -1 - γ by ring]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((segment_continuousOn hx hz _).intervalIntegrable_of_Icc zero_le_one)]
  simp only [mul_one, sub_self, mul_zero, add_zero, sub_zero, zero_add]
  rw [Real.rpow_neg hx.le, Real.rpow_neg hz.le]
  have e : -(x ^ γ)⁻¹ / (γ * (x - z)) - -(z ^ γ)⁻¹ / (γ * (x - z)) =
      1 / (γ * (x * z ^ γ)) - (x / x ^ γ - z / z ^ γ) / (x - z) / (γ * x) := by
    field_simp
    ring
  rw [e, sub_le_self_iff]
  refine div_nonneg ?_ (by positivity)
  have hm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a / a ^ γ ≤ b / b ^ γ := by
    have h (c : ℝ) (hc : 0 < c) : c / c ^ γ = c ^ (1 - γ) := by
      rw [Real.rpow_sub hc, Real.rpow_one]
    rw [h a ha, h b (ha.trans_le hab)]
    exact Real.rpow_le_rpow ha.le hab (by linarith)
  rcases hne.lt_or_gt with h | h
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hx h.le)) (by linarith)
  · exact div_nonneg (sub_nonneg.mpr (hm hz h.le)) (by linarith)

/-- The unit square. -/
abbrev unitSquare : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- `knots` in the coordinates `λ = (r (1 - w), r w, 1 - r)`. -/
theorem knots_eq (f : ℝ → ℝ) (x y z : ℝ) : knots f x y z =
    ∫ p in unitSquare, p.1 * f ((y * p.2 + x * (1 - p.2)) * p.1 + z * (1 - p.1)) := by
  rw [knots, ksU_integral_simplex_eq fun l => f (x * l 0 + y * l 1 + z * l 2)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ksUPtB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  congr 2
  ring

/-- The majorant of the integrand of `knots`. -/
def knotBound (β x y z : ℝ) (p : ℝ × ℝ) : ℝ :=
  (y * p.2 + x * (1 - p.2))⁻¹ *
    ((y * p.2 + x * (1 - p.2)) * p.1 + z * (1 - p.1)) ^ (-1 - β)

theorem knotBound_integrable (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IntegrableOn (knotBound β x y z) unitSquare := by
  have h : ContinuousOn (knotBound β x y z) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun p hp =>
      (segment_pos hy hx hp.2).ne') (ContinuousOn.rpow_const (by fun_prop) fun p hp =>
        Or.inl (segment_pos (segment_pos hy hx hp.2) hz hp.1).ne')
  exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- `knots` is bounded by the integral of its majorant, in the order `w` outside, `r` inside. -/
theorem knots_le_iterated (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    |knots f x y z| ≤ K * ∫ w in Ioo (0 : ℝ) 1, (y * w + x * (1 - w))⁻¹ *
      ∫ r in (0 : ℝ)..1, ((y * w + x * (1 - w)) * r + z * (1 - r)) ^ (-1 - β) := by
  have hi := knotBound_integrable (β := β) hx hy hz
  have hs : MeasurableSet unitSquare := measurableSet_Ioo.prod measurableSet_Ioo
  have h1 : |knots f x y z| ≤ ∫ p in unitSquare, K * knotBound β x y z p := by
    rw [knots_eq, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.const_mul K) ((ae_restrict_mem hs).mono fun p hp => ?_)
    have hE := segment_pos hy hx (Ioo_subset_Icc_self hp.2)
    have hD := segment_pos hE hz (Ioo_subset_Icc_self hp.1)
    rw [knotBound]
    set E := y * p.2 + x * (1 - p.2)
    set D := E * p.1 + z * (1 - p.1)
    have hr : p.1 * D⁻¹ ≤ E⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hD, inv_mul_eq_div, le_div_iff₀ hE]
      nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hp.1.2.le)]
    have hp1 := Real.rpow_nonneg hD.le (-1 - β)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp.1.1]
    calc p.1 * |f D| ≤ p.1 * (K * D ^ (-2 - β)) :=
          mul_le_mul_of_nonneg_left (hf D hD) hp.1.1.le
      _ = K * (p.1 * D⁻¹ * D ^ (-1 - β)) := by
          rw [show -2 - β = -1 + (-1 - β) by ring, Real.rpow_add hD, Real.rpow_neg_one]
          ring
      _ ≤ _ := by gcongr
  refine h1.trans_eq ?_
  rw [integral_const_mul]
  congr 1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [knotBound, integral_const_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem segment_integrable (hx : 0 < x) (hy : 0 < y) (p c : ℝ) :
    IntegrableOn (fun w : ℝ => c * (y * w + x * (1 - w)) ^ p) (Ioo 0 1) :=
  ((((segment_continuousOn hy hx p).integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self).const_mul c)

/-- The two bounds follow from a bound of the inner integral by a power. -/
theorem knots_le_of (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β))
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {c : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (h : ∀ E, 0 < E →
      ∫ r in (0 : ℝ)..1, (E * r + z * (1 - r)) ^ (-1 - β) ≤ c * E ^ (-γ)) :
    |knots f x y z| ≤ K * (c * (1 / (γ * (y * x ^ γ)))) := by
  refine (knots_le_iterated hK hf hx hy hz).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine (integral_mono_of_nonneg ?_ (segment_integrable hx hy (-1 - γ) c) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hE := segment_pos hy hx (Ioo_subset_Icc_self hw)
    refine mul_nonneg (inv_nonneg.mpr hE.le) (intervalIntegral.integral_nonneg zero_le_one
      fun r hr => Real.rpow_nonneg (segment_pos hE hz hr).le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hE := segment_pos hy hx (Ioo_subset_Icc_self hw)
    refine (mul_le_mul_of_nonneg_left (h _ hE) (inv_nonneg.mpr hE.le)).trans_eq ?_
    rw [show -1 - γ = -1 + -γ by ring, Real.rpow_add hE, Real.rpow_neg_one]
    ring
  · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact mul_le_mul_of_nonneg_left (segment_le hγ hγ1 hy hx) hc

/-- **The bound of `knots` that is uniform in `x` and `y` after multiplication by `x y`.** -/
theorem knots_le (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β)) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * |knots f x y z| ≤ K / β * z ^ (-β) := by
  have h := knots_le_of (γ := 1) hK hf hx hy hz (c := 1 / (β * z ^ β)) (by positivity) one_pos
    le_rfl fun E hE => (segment_le hβ hβ1 hE hz).trans_eq (by
      rw [Real.rpow_neg_one]; field_simp)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [Real.rpow_one, Real.rpow_neg hz.le]
  field_simp

/-- **The bound of `knots` that shows the terms with a small squared mass `x` to be small.** -/
theorem knots_le_small (hK : 0 ≤ K) (hf : ∀ u, 0 < u → |f u| ≤ K * u ^ (-2 - β)) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x * y * |knots f x y z| ≤ K / (β ^ 2 * z) * x ^ (1 - β) := by
  have h := knots_le_of (γ := β) hK hf hx hy hz (c := 1 / (β * z)) (by positivity) hβ
    hβ1 fun E hE => by
      have h := segment_le hβ hβ1 hz hE
      have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun w : ℝ => (z * w + E * (1 - w)) ^ (-1 - β)) 1
      simp only [sub_self, sub_zero, sub_sub_cancel] at e
      rw [← e] at h
      calc _ = ∫ r in (0 : ℝ)..1, (z * (1 - r) + E * r) ^ (-1 - β) := by simp only [add_comm]
        _ ≤ _ := h
        _ = _ := by rw [Real.rpow_neg hE.le]; field_simp
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp

end

end QED.FourLoop.DressedLoop

end
