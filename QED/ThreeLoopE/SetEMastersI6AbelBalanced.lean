/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6AbelCoV
import QED.ThreeLoopD.SetDMastersI3FValXInt
import QED.Polylog.ExtraIntegrals

/-!
# Balanced dilogarithms in the constant period

Separate the balanced difference into two nonnegative terms. Tonelli and
the real dilogarithm derivative reduce their difference to a cubic logarithm.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog QED.ThreeLoopD QED.TwoLoop.UnitXClose
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable def i6DeltaDilog (v k : ℝ) : ℝ := Li₂ v - Li₂ (v * k)

/-- The positive part of the balanced dilogarithm decomposition. -/
@[expose] noncomputable def i6AbelBalancedP (p k : ℝ) : ℝ :=
  (Li₂ 1 - Li₂ k) - (Li₂ (1 - p) - Li₂ ((1 - p) * k))

/-- The subtracted nonnegative term of the balanced decomposition. -/
@[expose] noncomputable def i6AbelBalancedN (p k : ℝ) : ℝ := Li₂ p - Li₂ (p * k)

private theorem i6_delta_dilog_integral {v k : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun y => -log (1 - v * y) / y) (Ioo k 1) ∧
      (∫ y in Ioo k 1, -log (1 - v * y) / y) = i6DeltaDilog v k := by
  let f (y : ℝ) := -log (1 - v * y) / y
  let F (y : ℝ) := Li₂ (v * y)
  have hc : ContinuousOn F (Icc k 1) := by
    refine continuousOn_Li₂.comp (by fun_prop : ContinuousOn (fun y => v * y) (Icc k 1)) ?_
    intro x hx
    have h0 := mul_nonneg hv.1.le (hk.1.le.trans hx.1)
    exact ⟨by linarith, (mul_le_of_le_one_right hv.1.le hx.2).trans hv.2⟩
  have hd (x : ℝ) (hx : x ∈ Ioo k 1) : HasDerivAt F (f x) x := by
    have hx0 := hk.1.trans hx.1
    have hh : v * x ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hv.1 hx0, (mul_lt_mul_of_pos_left hx.2 hv.1).trans_le (by simpa using hv.2)⟩
    refine ((hasDerivAt_Li₂' hh).comp x ((hasDerivAt_id' x).const_mul v)).congr_deriv ?_
    unfold f
    field_simp [hx0.ne', hv.1.ne']
  have hp (x : ℝ) (hx : x ∈ Ioo k 1) : 0 ≤ f x := by
    have hx0 := hk.1.trans hx.1
    have hh : 0 ≤ v * x := mul_nonneg hv.1.le hx0.le
    have hh' : v * x ≤ 1 := (mul_le_of_le_one_right hv.1.le hx.2.le).trans hv.2
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hh') (by linarith))) hx0.le
  have hi : IntervalIntegrable f volume k 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hk.2.le).mpr
    exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp
  refine ⟨hi.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  change (∫ y in Ioo k 1, f y) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk.2.le hc hd hi]
  simp only [F, i6DeltaDilog, mul_one]

private theorem i6_delta_dilog_pos {v k : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i6DeltaDilog v k :=
  sub_nonneg.mpr (monotoneOn_Li₂
    ⟨by have := mul_pos hv.1 hk.1; linarith,
      (mul_le_of_le_one_right hv.1.le hk.2.le).trans hv.2⟩
    ⟨by linarith [hv.1], hv.2⟩ (mul_le_of_le_one_right hv.1.le hk.2.le))

/-- The subtracted balanced term is nonnegative on the unit square. -/
theorem i6_abelBalancedN_nonneg {p k : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) : 0 ≤ i6AbelBalancedN p k :=
  i6_delta_dilog_pos ⟨hp.1, hp.2.le⟩ hk

/-- The positive balanced term is nonnegative on the unit square. -/
theorem i6_abelBalancedP_nonneg {p k : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) : 0 ≤ i6AbelBalancedP p k := by
  obtain ⟨hi₁, hv₁⟩ := i6_delta_dilog_integral (v := 1) ⟨one_pos, le_rfl⟩ hk
  obtain ⟨hi₂, hv₂⟩ := i6_delta_dilog_integral
    (v := 1 - p) ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩ hk
  have he : i6AbelBalancedP p k = i6DeltaDilog 1 k - i6DeltaDilog (1 - p) k := by
    simp only [i6AbelBalancedP, i6DeltaDilog, one_mul]
  rw [he, ← hv₁, ← hv₂]
  apply sub_nonneg.mpr
  refine integral_mono_ae hi₂ hi₁ (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_)
  have hy0 := hk.1.trans hy.1
  apply div_le_div_of_nonneg_right _ hy0.le
  apply neg_le_neg
  apply log_le_log
  · simpa only [one_mul] using sub_pos.mpr hy.2
  · have hh := mul_nonneg hp.1.le hy0.le
    nlinarith only [hh]

private theorem i6_delta_plus_density {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (i6AbelBalancedP p k) =
      ∫⁻ y in Ioo k 1,
        ENNReal.ofReal ((log (1 - (1 - p) * y) - log (1 - y)) / y) := by
  let f (y : ℝ) := -log (1 - 1 * y) / y
  let g (y : ℝ) := -log (1 - (1 - p) * y) / y
  obtain ⟨hi₁, hv₁⟩ := i6_delta_dilog_integral (v := 1) ⟨one_pos, le_rfl⟩ hk
  obtain ⟨hi₂, hv₂⟩ := i6_delta_dilog_integral
    (v := 1 - p) ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩ hk
  have he (y : ℝ) : f y - g y = (log (1 - (1 - p) * y) - log (1 - y)) / y := by
    unfold f g
    simp only [one_mul]
    ring
  simp_rw [← he]
  have hn : 0 ≤ᵐ[volume.restrict (Ioo k 1)] (fun y => f y - g y) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    change (0 : ℝ) ≤ f y - g y
    rw [he]
    have hy0 := hk.1.trans hy.1
    refine div_nonneg (sub_nonneg.mpr (log_le_log (sub_pos.mpr hy.2) ?_)) hy0.le
    have hh := mul_nonneg hp.1.le hy0.le
    nlinarith only [hh]
  have hi : IntegrableOn (fun y => f y - g y) (Ioo k 1) := hi₁.sub hi₂
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_sub (f := f) (g := g) hi₁ hi₂]
  change ENNReal.ofReal (i6AbelBalancedP p k) =
    ENNReal.ofReal ((∫ y in Ioo k 1, -log (1 - 1 * y) / y) -
      (∫ y in Ioo k 1, -log (1 - (1 - p) * y) / y))
  rw [hv₁, hv₂]
  simp only [i6DeltaDilog, i6AbelBalancedP, one_mul]

private theorem i6_delta_minus_density {p k : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (i6AbelBalancedN p k) =
      ∫⁻ y in Ioo k 1, ENNReal.ofReal (-log (1 - p * y) / y) := by
  obtain ⟨hi, hv⟩ := i6_delta_dilog_integral ⟨hp.1, hp.2.le⟩ hk
  have hnon : 0 ≤ᵐ[volume.restrict (Ioo k 1)] (fun y => -log (1 - p * y) / y) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_
    have hy0 := hk.1.trans hy.1
    have hh := (mul_le_of_le_one_right hp.1.le hy.2.le).trans hp.2.le
    have hh0 := mul_nonneg hp.1.le hy0.le
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hh) (by linarith))) hy0.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnon, hv]
  rfl

private theorem i6_unit_tail_weight {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ) :
    (∫⁻ k in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 - k)) * ∫⁻ y in Ioo k 1, ρ y) =
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (-log (1 - y)) * ρ y := by
  simp_rw [← lintegral_const_mul _ hρ]
  let g (k y : ℝ) := ENNReal.ofReal (1 / (1 - k)) * ρ y
  change (∫⁻ k in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo k 1, g k y) = _
  rw [← i6_unit_triangle_swap g (by unfold g; fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  unfold g
  rw [lintegral_mul_const _ (by fun_prop)]
  let f (k : ℝ) := 1 / (1 - k)
  have hd (k : ℝ) (hk : k ∈ uIcc (0 : ℝ) y) :
      HasDerivAt (fun k => -log (1 - k)) (f k) k := by
    rw [uIcc_of_le hy.1.le] at hk
    simpa only [f, neg_div, neg_neg, Pi.neg_def] using
      (((hasDerivAt_id' k).const_sub 1).log (sub_pos.mpr (hk.2.trans_lt hy.2)).ne').neg
  have hi : IntervalIntegrable f volume 0 y := by
    refine ContinuousOn.intervalIntegrable ((by fun_prop :
      ContinuousOn (fun _ : ℝ => (1 : ℝ)) (uIcc 0 y)).div
      (by fun_prop : ContinuousOn (fun k : ℝ => 1 - k) (uIcc 0 y)) ?_)
    rw [uIcc_of_le hy.1.le]
    exact fun k hk => (sub_pos.mpr (hk.2.trans_lt hy.2)).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun k hk =>
      div_nonneg zero_le_one (sub_nonneg.mpr (hk.2.trans hy.2).le)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

private theorem i6_unit_scaled_dilog {z : ℝ} (hz : z < 1) :
    IntervalIntegrable (fun x => -log (1 - z * x) / x) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, -log (1 - z * x) / x) = dilogI z := by
  by_cases h0 : z = 0
  · subst z
    simp
  have hc : ContinuousOn (fun x : ℝ => -z * dilogKer (z * x)) (uIcc 0 1) := by
    refine continuousOn_const.mul (continuousOn_dilogKer.comp (by fun_prop) ?_)
    rw [uIcc_of_le zero_le_one]
    intro x hx
    change z * x < 1
    by_cases hz0 : 0 ≤ z
    · exact (mul_le_of_le_one_right hz0 hx.2).trans_lt hz
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz0) hx.1).trans_lt one_pos
  have he (x : ℝ) (hx : x ∈ uIoo (0 : ℝ) 1) :
      -z * dilogKer (z * x) = -log (1 - z * x) / x := by
    rw [uIoo_of_le zero_le_one] at hx
    rw [dilogKer, ite_eq_right (mul_ne_zero h0 hx.1.ne')]
    field_simp
  refine ⟨hc.intervalIntegrable.congr_uIoo he, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left dilogKer h0]
  simp [dilogI, smul_eq_mul, h0]

private theorem i6_abel_moment_unfold (D f : ℝ → ℝ → ℝ)
    (hf : Measurable (fun q : ℝ × ℝ => f q.1 q.2))
    (hD : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (D p k) = ∫⁻ y in Ioo k 1, ENNReal.ofReal (f p y)) :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (D p k / (p * (1 - k)))) =
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (-log (1 - y)) *
        ∫⁻ p in Ioo (0 : ℝ) 1, ENNReal.ofReal (f p y / p) := by
  let G (p y : ℝ) := ENNReal.ofReal (1 / p) * ENNReal.ofReal (-log (1 - y)) *
    ENNReal.ofReal (f p y)
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (1 / q.1) * ENNReal.ofReal (-log (1 - q.2)) * ENNReal.ofReal (f q.1 q.2))
    exact ((by fun_prop : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (1 / q.1))).mul
      (by fun_prop)).mul hf.ennreal_ofReal
  calc
    _ = ∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, G p y := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      have hF : Measurable (fun y => ENNReal.ofReal (f p y)) :=
        (hf.comp (show Measurable (fun y : ℝ => (p, y)) by fun_prop)).ennreal_ofReal
      let F (k : ℝ) := ENNReal.ofReal (1 / (1 - k)) * ∫⁻ y in Ioo k 1, ENNReal.ofReal (f p y)
      have hFi : Measurable F := by
        have hI : Measurable (fun q : ℝ × ℝ =>
            if q.1 < q.2 ∧ q.2 < 1 then ENNReal.ofReal (f p q.2) else 0) :=
          Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const))
            (hF.comp measurable_snd) measurable_const
        have hI' := hI.lintegral_prod_right' (ν := volume)
        have he (k : ℝ) :
            (∫⁻ y : ℝ, if k < y ∧ y < 1 then ENNReal.ofReal (f p y) else 0) =
              ∫⁻ y in Ioo k 1, ENNReal.ofReal (f p y) :=
          by
            simpa only [Set.indicator, mem_Ioo] using
              (lintegral_indicator (μ := volume) (s := Ioo k 1) measurableSet_Ioo
                (fun y => ENNReal.ofReal (f p y)))
        simp_rw [he] at hI'
        exact (by fun_prop : Measurable (fun k : ℝ => ENNReal.ofReal (1 / (1 - k)))).mul hI'
      have hY : Measurable (fun y : ℝ =>
          ENNReal.ofReal (-log (1 - y)) * ENNReal.ofReal (f p y)) :=
        (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (-log (1 - y)))).mul hF
      have he (k : ℝ) (hk : k ∈ Ioo (0 : ℝ) 1) :
          ENNReal.ofReal (D p k / (p * (1 - k))) = ENNReal.ofReal (1 / p) * F k := by
        have hp0 := hp.1
        have hk1 := sub_pos.mpr hk.2
        rw [show D p k / (p * (1 - k)) = (1 / p) * ((1 / (1 - k)) * D p k) by
          simp only [div_eq_mul_inv, mul_inv, one_mul]
          ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hD p hp k hk]
      rw [setLIntegral_congr_fun measurableSet_Ioo he, lintegral_const_mul _ hFi]
      change _ * (∫⁻ k in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 - k)) *
        ∫⁻ y in Ioo k 1, ENNReal.ofReal (f p y)) = _
      rw [i6_unit_tail_weight hF, ← lintegral_const_mul _ hY]
      simp only [G, mul_assoc]
    _ = _ := by
      rw [lintegral_lintegral_swap (f := G) hG.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
      have hfY : Measurable (fun p : ℝ => ENNReal.ofReal (f p y / p)) := by
        exact ((hf.comp (show Measurable (fun p : ℝ => (p, y)) by fun_prop)).div
          measurable_id).ennreal_ofReal
      rw [← lintegral_const_mul _ hfY]
      refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      have h1 := one_div_nonneg.mpr hp.1.le
      unfold G
      rw [show f p y / p = (1 / p) * f p y by ring, ENNReal.ofReal_mul h1]
      ac_rfl

private theorem i6_integral_weight_square_dilog :
    (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (-log (1 - y) * Li₂ y / y)) =
      ENNReal.ofReal (π ^ 4 / 72) := by
  have hp (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ -log (1 - y) * Li₂ y / y :=
    div_nonneg
      (mul_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hy.2.le) (by linarith [hy.1])))
        (Li₂_nonneg hy.1.le)) hy.1.le
  obtain ⟨hi, hv⟩ := intervalIntegrable_and_integral_eq_of_nonneg (F := fun y => Li₂ y ^ 2 / 2)
    (f := fun y => -log (1 - y) * Li₂ y / y)
    (fun y hy => by
      refine ((hasDerivAt_Li₂' hy).pow 2 |>.div_const 2).congr_deriv ?_
      ring)
    hp ((tendsto_Li₂_zero_right.pow 2).div_const 2) ((tendsto_Li₂_one_left.pow 2).div_const 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hp), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, hv]
  congr 1
  ring

/-- The subtracted nonnegative term of the balanced moment. -/
theorem i6_abelBalancedN_moment :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (i6AbelBalancedN p k / (p * (1 - k)))) = ENNReal.ofReal (π ^ 4 / 72) := by
  rw [i6_abel_moment_unfold i6AbelBalancedN (fun p y => -log (1 - p*y) / y)
    (by fun_prop) (fun _ hp _ hk => i6_delta_minus_density hp hk)]
  rw [← i6_integral_weight_square_dilog]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hy0 := hy.1
  obtain ⟨hi, hv⟩ := i6_unit_scaled_dilog hy.2
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun p => -log (1 - y * p) / p) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun p hp => ?_
    have h := (mul_le_of_le_one_right hy.1.le hp.2.le).trans hy.2.le
    have h' := mul_nonneg hy.1.le hp.1.le
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr h) (by linarith))) hp.1.le
  have he (p : ℝ) : -log (1 - p * y) / y / p = (1 / y) * (-log (1 - y * p) / p) := by
    rw [mul_comm p y]
    ring
  have hn := one_div_nonneg.mpr hy.1.le
  have hy' := sub_pos.mpr hy.2
  have W : 0 ≤ -log (1 - y) := neg_nonneg.mpr (log_nonpos hy'.le (by linarith))
  simp_rw [he, ENNReal.ofReal_mul hn]
  rw [lintegral_const_mul _ (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self) h0,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hv,
    dilogI_eq_Li₂ ⟨by linarith, hy.2⟩,
    ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul W]
  congr 1
  ring

/-- The positive term of the balanced moment. -/
theorem i6_abelBalancedP_moment :
    (∫⁻ p in Ioo (0 : ℝ) 1, ∫⁻ k in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (i6AbelBalancedP p k / (p * (1 - k)))) =
        ENNReal.ofReal (π ^ 4 / 72 + π ^ 4 / 30) := by
  rw [i6_abel_moment_unfold i6AbelBalancedP
    (fun p y => (log (1 - (1 - p) * y) - log (1 - y)) / y)
    (by fun_prop) (fun _ hp _ hk => i6_delta_plus_density hp hk)]
  let f (y : ℝ) := -log (1 - y) * Li₂ y / y
  let g (y : ℝ) := -log (1 - y) ^ 3 / y
  have hg (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ g y := by
    have h := neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hy.2.le) (by linarith [hy.1]))
    have he : g y = (-log (1 - y)) ^ 3 / y := by unfold g; ring
    rw [he]
    exact div_nonneg (pow_nonneg h _) hy.1.le
  have hf (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ f y :=
    div_nonneg
      (mul_nonneg (neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hy.2.le) (by linarith [hy.1])))
        (Li₂_nonneg hy.1.le)) hy.1.le
  calc
    _ = ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (f y) + ENNReal.ofReal (g y / 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      let t := y / (1 - y)
      have hY := hy.1
      have hU := sub_pos.mpr hy.2
      have ht : 0 < t := by unfold t; positivity
      have hx (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
          (log (1 - (1 - p) * y) - log (1 - y)) / y / p =
            (1 / y) * (-(-log (1 - (-t) * p) / p)) := by
        have hp0 := hp.1
        have hh : 0 < 1 - (1 - p) * y := by
          have h := mul_nonneg hp0.le hy.1.le
          nlinarith only [h, hU]
        rw [← log_div hh.ne' hU.ne',
          show (1 - (1 - p) * y) / (1 - y) = 1 - (-t) * p by unfold t; field_simp; ring]
        ring
      obtain ⟨hi, hv⟩ := i6_unit_scaled_dilog (z := -t) (by linarith)
      have h0 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun p => -(-log (1 - (-t) * p) / p)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun p hp => ?_
        change 0 ≤ -(-log (1 - -t * p) / p)
        rw [← neg_div, neg_neg, neg_mul, sub_neg_eq_add]
        have hp0 := hp.1
        exact div_nonneg (log_nonneg (le_add_of_nonneg_right (mul_nonneg ht.le hp0.le))) hp0.le
      have hn := one_div_nonneg.mpr hy.1.le
      have W : 0 ≤ -log (1 - y) := neg_nonneg.mpr (log_nonpos hU.le (by linarith))
      have hiNeg : IntervalIntegrable (fun p => -(-log (1 - (-t) * p) / p)) volume 0 1 :=
        hi.neg
      rw [setLIntegral_congr_fun measurableSet_Ioo fun p hp => by
        rw [hx p hp, ENNReal.ofReal_mul hn],
        lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (hiNeg.1.mono_set Ioo_subset_Ioc_self) h0,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_neg, hv]
      have hL := i3X_dilogI_landen hy
      rw [dilogI_eq_Li₂ (show y ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hy.2⟩)] at hL
      rw [show dilogI (-t) = -Li₂ y - log (1 - y) ^ 2 / 2 from hL,
        ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul W,
        ← ENNReal.ofReal_add (hf y hy) (div_nonneg (hg y hy) (by norm_num))]
      unfold f g
      congr 1
      ring
    _ = _ := by
      have hLI : Measurable Li₂ := by
        unfold Li₂
        exact Measurable.tsum (fun _ => by fun_prop)
      have hfm : Measurable f := by unfold f; fun_prop
      rw [lintegral_add_left hfm.ennreal_ofReal]
      change (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (-log (1 - y) * Li₂ y / y)) + _ = _
      rw [i6_integral_weight_square_dilog]
      obtain ⟨hi, hv⟩ := i3X_integral_log_one_sub_cube_div
      have hgi : IntervalIntegrable (fun y => g y / 2) volume 0 1 := by
        have he : (fun y => g y / 2) = fun y => (-1 / 2 : ℝ) * (log (1 - y) ^ 3 / y) :=
          funext fun y => by unfold g; ring
        rw [he]
        exact hi.const_mul _
      have hvv : (∫ y in (0 : ℝ)..1, g y / 2) = π ^ 4 / 30 := by
        have he : (fun y => g y / 2) = fun y => (-1 / 2 : ℝ) * (log (1 - y) ^ 3 / y) :=
          funext fun y => by unfold g; ring
        rw [show (∫ y in (0 : ℝ)..1, g y / 2) =
          ∫ y in (0 : ℝ)..1, (-1 / 2 : ℝ) * (log (1 - y) ^ 3 / y) from
            congrArg (fun f : ℝ → ℝ => ∫ y in (0 : ℝ)..1, f y) he,
          intervalIntegral.integral_const_mul, hv]
        ring
      rw [← ofReal_integral_eq_lintegral_ofReal (hgi.1.mono_set Ioo_subset_Ioc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy =>
          div_nonneg (hg y hy) (by norm_num)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hvv,
        ENNReal.ofReal_add (by positivity) (by positivity)]

end QED.ThreeLoopE
