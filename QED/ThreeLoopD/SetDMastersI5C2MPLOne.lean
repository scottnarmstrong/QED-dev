/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPLParam
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergent words at the upper endpoint

At a fixed positive parameter the pole above one stays a positive distance
from the integration interval. Its endpoint majorant uses the HPL kernel
of `-1`. This yields the derivative at endpoint one for all convergent words.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

private def endpointShadow : I5C2Pole → Letter
  | .aboveOne => .negOne
  | a => a.shadow

private theorem endpointShadow_ne_one {a : I5C2Pole} (ha : a ≠ .one) :
    endpointShadow a ≠ Letter.one := by
  cases a <;> simp_all [endpointShadow, shadow]

private theorem endpointShadow_allZero (a : I5C2Pole) (w : List I5C2Pole) :
    AllZero (endpointShadow a :: w.map shadow) ↔ AllZero ((a :: w).map shadow) := by
  cases a <;> simp [endpointShadow, shadow]

private theorem endpointShadow_nonneg (a : I5C2Pole) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    0 ≤ (endpointShadow a).kernel v := by
  have hv0 := hv.1.le
  have hv1 := hv.2.le
  cases a <;> simp only [endpointShadow, shadow, Letter.kernel_zero, Letter.kernel_one,
    Letter.kernel_negOne] <;> positivity

private theorem norm_sub_aboveOne_lower {r s v : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s < 1) (hv : v ∈ Ioo 0 1) :
    r ^ 2 ≤ ‖(v : ℂ) - position s .aboveOne‖ := by
  have hs0 := hr.trans_le hrs
  have hsq : 0 < 1 - s ^ 2 := by nlinarith
  have hr2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.le hrs 2
  have he : 1 + s ^ 2 ≤ (1 - s ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hsq]
    nlinarith [sq_nonneg (s ^ 2)]
  rw [position, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (by linarith [hv.2] : r ^ 2 ≤ -(v - (1 - s ^ 2)⁻¹)).trans (neg_le_abs _)

private theorem norm_kernel_le_endpoint {r d : ℝ} (hr : 0 < r) (hd : d < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc r d, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a : I5C2Pole,
      ‖kernel s a v‖ ≤ B * (endpointShadow a).kernel v := by
  let B := max (normFactor d) (2 * (r ^ 2)⁻¹)
  have hB : 0 ≤ B := (by positivity : 0 ≤ 2 * (r ^ 2)⁻¹).trans (le_max_right ..)
  refine ⟨B, hB, fun s hs v hv a => ?_⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hr.trans_le hs.1, hs.2.trans_lt hd⟩
  have hF := (normFactor_mono hs'.1.le hs.2 hd).trans (le_max_left _ _ : normFactor d ≤ B)
  by_cases ha : a = .aboveOne
  · subst a
    have h := inv_anti₀ (sq_pos_of_pos hr) (norm_sub_aboveOne_lower hr hs.1 hs'.2 hv)
    rw [kernel, norm_inv]
    refine h.trans ?_
    have hhalf : 1 / 2 ≤ (endpointShadow .aboveOne).kernel v :=
      half_le_shadow_kernel .negInv hv
    have := mul_le_mul_of_nonneg_left hhalf hB
    have hmax : 2 * (r ^ 2)⁻¹ ≤ B := le_max_right _ _
    linarith
  · have he : endpointShadow a = a.shadow := by cases a <;> simp_all [endpointShadow]
    have hn := endpointShadow_nonneg a hv
    rw [he] at hn ⊢
    exact (norm_kernel_le hs' hv a).trans (mul_le_mul_of_nonneg_right hF hn)

private theorem norm_param_kernel_le_endpoint {r d : ℝ} (hr : 0 < r) (hd : d < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc r d, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a : I5C2Pole,
      ‖speed s a * kernel s a v ^ 2‖ ≤ C * (endpointShadow a).kernel v := by
  obtain ⟨C, hC, h⟩ := exists_uniform_kernel_param_bound hr hd
  let D := 8 / (1 - d ^ 2) ^ 2 * (r ^ 2)⁻¹ ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max C D, hC.trans (le_max_left _ _), fun s hs v hv a => ?_⟩
  by_cases ha : a = .aboveOne
  · subst a
    have hs0 := hr.trans_le hs.1
    have hs1 := hs.2.trans_lt hd
    have hd0 := hs0.le.trans hs.2
    have hd1 : 0 < 1 - d ^ 2 := by nlinarith
    have hden : 1 - d ^ 2 ≤ 1 - s ^ 2 := by linarith [pow_le_pow_left₀ hs0.le hs.2 2]
    have hspeed : ‖speed s .aboveOne‖ ≤ 2 / (1 - d ^ 2) ^ 2 := by
      rw [speed, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity)
        (pow_le_pow_left₀ hd1.le hden 2)
    have hkernel : ‖kernel s .aboveOne v‖ ≤ (r ^ 2)⁻¹ := by
      rw [kernel, norm_inv]
      exact inv_anti₀ (sq_pos_of_pos hr) (norm_sub_aboveOne_lower hr hs.1 hs1 hv)
    have hhalf : 1 / 2 ≤ (endpointShadow .aboveOne).kernel v :=
      half_le_shadow_kernel .negInv hv
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (2 / (1 - d ^ 2) ^ 2) * (r ^ 2)⁻¹ ^ 2 :=
        mul_le_mul hspeed (pow_le_pow_left₀ (norm_nonneg _) hkernel 2)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ ≤ D * (endpointShadow .aboveOne).kernel v := by
        have hh := mul_le_mul_of_nonneg_left hhalf hD
        have he : (2 / (1 - d ^ 2) ^ 2) * (r ^ 2)⁻¹ ^ 2 = D / 4 := by unfold D; ring
        rw [he]
        linarith
      _ ≤ max C D * (endpointShadow .aboveOne).kernel v :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (endpointShadow_nonneg _ hv)
  · have he : endpointShadow a = a.shadow := by cases a <;> simp_all [endpointShadow]
    have hn := endpointShadow_nonneg a hv
    rw [he] at hn ⊢
    exact (h s hs v hv a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)

private theorem integrableOn_endpoint_majorant {a : I5C2Pole} {w : List I5C2Pole}
    (ha : a ≠ .one) (hw : ¬AllZero ((a :: w).map shadow)) (B : ℝ) :
    IntegrableOn (fun t => B * ((endpointShadow a).kernel t * |hpl (w.map shadow) t|))
      (Ioo (0 : ℝ) 1) := by
  have h0 := intervalIntegrable_kernel_mul_hpl_one (endpointShadow_ne_one ha)
    (fun h => hw ((endpointShadow_allZero a w).1 h))
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (h0.norm.const_mul B)
  apply hi.congr
  apply (ae_restrict_iff' measurableSet_Ioo).2
  exact ae_of_all _ fun t ht => by
    change B * ‖(endpointShadow a).kernel t * hpl (w.map shadow) t‖ = _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (endpointShadow_nonneg a ht)]

private theorem endpoint_integrable_of_bound {f : ℝ → ℂ} {a : I5C2Pole} {w : List I5C2Pole}
    (ha : a ≠ .one) (hw : ¬AllZero ((a :: w).map shadow)) (hf : ContinuousOn f (Ioo 0 1))
    {B : ℝ} (hb : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖f t‖ ≤ B * ((endpointShadow a).kernel t * |hpl (w.map shadow) t|)) :
    IntervalIntegrable f volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
  exact (integrableOn_endpoint_majorant ha hw B).mono' (hf.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hb))

private theorem endpoint_bounds {r d : ℝ} (hr : 0 < r) (hd : d < 1)
    (a : I5C2Pole) (w : List I5C2Pole) :
    ∃ B : ℝ, ∀ s ∈ Icc r d, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖kernel s a t * iterated s w t‖ ≤
        B * ((endpointShadow a).kernel t * |hpl (w.map shadow) t|) ∧
      ‖paramDensity s a w t‖ ≤ B * ((endpointShadow a).kernel t * |hpl (w.map shadow) t|) := by
  obtain ⟨k, hk, hK⟩ := norm_kernel_le_endpoint hr hd
  obtain ⟨c, hc, hP⟩ := norm_param_kernel_le_endpoint hr hd
  obtain ⟨c', hc', hP'⟩ := exists_uniform_kernel_param_bound hr hd
  let F := normFactor d
  let B := (k + c) * (F + c') ^ w.length
  refine ⟨B, fun s hs t ht => ?_⟩
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hr.trans_le hs.1, hs.2.trans_lt hd⟩
  have hF := normFactor_mono hs'.1.le hs.2 hd
  have hw := norm_iterated_le_of_normFactor_le hs' ht (hF.trans (le_add_of_nonneg_right hc')) w
  have hw' := norm_deletionDerivative_le hs' hF hc' (hP' s hs) w t ht
  have hx := endpointShadow_nonneg a ht
  constructor
  · rw [norm_mul]
    calc
      _ ≤ (k * (endpointShadow a).kernel t) *
          ((F + c') ^ w.length * |hpl (w.map shadow) t|) :=
        mul_le_mul (hK s hs t ht a) hw (norm_nonneg _) (mul_nonneg hk hx)
      _ ≤ _ := by
        have he : 0 ≤ (F + c') ^ w.length * |hpl (w.map shadow) t| :=
          (norm_nonneg _).trans hw
        unfold B
        nlinarith [mul_nonneg hc (mul_nonneg hx he)]
  · unfold paramDensity
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have hp := hP s hs t ht a
    simp only [norm_mul, norm_pow] at hp ⊢
    calc
      _ ≤ (c * (endpointShadow a).kernel t) *
            ((F + c') ^ w.length * |hpl (w.map shadow) t|) +
          (k * (endpointShadow a).kernel t) *
            ((F + c') ^ w.length * |hpl (w.map shadow) t|) :=
        add_le_add (mul_le_mul hp hw (norm_nonneg _) (mul_nonneg hc hx))
          (mul_le_mul (hK s hs t ht a) hw' (norm_nonneg _) (mul_nonneg hk hx))
      _ = _ := by unfold B; ring

/-- The density of a convergent word is integrable through the upper endpoint. -/
theorem intervalIntegrable_iterated_cons_one {s : ℝ} (hs : s ∈ Ioo 0 1)
    {a : I5C2Pole} {w : List I5C2Pole} (ha : a ≠ .one)
    (hw : ¬AllZero ((a :: w).map shadow)) :
    IntervalIntegrable (fun t => kernel s a t * iterated s w t) volume 0 1 := by
  obtain ⟨B, hB⟩ := endpoint_bounds hs.1 hs.2 a w
  exact endpoint_integrable_of_bound ha hw
    ((continuousOn_kernel hs a).mul (continuousOn_iterated hs w))
    (fun t ht => (hB s ⟨le_rfl, le_rfl⟩ t ht).1)

/-- The parameter derivative at the convergent endpoint as an integral. -/
@[expose] noncomputable def iteratedOneDerivative (s : ℝ) : List I5C2Pole → ℂ
  | [] => 0
  | a :: w => ∫ t in (0 : ℝ)..1, paramDensity s a w t

private theorem paramDensity_eq_zero {s t : ℝ} {a : I5C2Pole} {w : List I5C2Pole}
    (hw : AllZero ((a :: w).map shadow)) : paramDensity s a w t = 0 := by
  have h : AllZero (a.shadow :: w.map shadow) := hw
  obtain ⟨ha, ht⟩ := allZero_cons.1 h
  have := (shadow_eq_zero_iff a).1 ha
  subst a
  simp [paramDensity, speed, deletionDerivative_of_allZero s ht]

private theorem iteratedOneDerivative_of_allZero (s : ℝ) {a : I5C2Pole} {w : List I5C2Pole}
    (hw : AllZero ((a :: w).map shadow)) : iteratedOneDerivative s (a :: w) = 0 := by
  simp only [iteratedOneDerivative, paramDensity_eq_zero hw, intervalIntegral.integral_zero]

theorem hasDerivAt_iterated_param_one (w : List I5C2Pole) {s : ℝ}
    (hs : s ∈ Ioo 0 1) (hw : ∀ u, w ≠ .one :: u) :
    HasDerivAt (fun y => iterated y w 1) (iteratedOneDerivative s w) s := by
  cases w with
  | nil => exact hasDerivAt_const s 1
  | cons a w =>
    have ha : a ≠ .one := fun h => hw w (by rw [h])
    by_cases hz : AllZero ((a :: w).map shadow)
    · rw [iteratedOneDerivative_of_allZero s hz,
        show (fun y => iterated y (a :: w) 1) = _ from
          funext (fun y => iterated_of_allZero hz y 1)]
      exact hasDerivAt_const s _
    · obtain ⟨r, hr, hrs⟩ := exists_between hs.1
      obtain ⟨d, hsd, hd⟩ := exists_between hs.2
      obtain ⟨B, hB⟩ := endpoint_bounds hr hd a w
      have hI (y : ℝ) (hy : y ∈ Icc r d) : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨hr.trans_le hy.1, hy.2.trans_lt hd⟩
      have hs' : s ∈ Icc r d := ⟨hrs.le, hsd.le⟩
      have hcm (y : ℝ) (hy : y ∈ Icc r d) :=
        (continuousOn_kernel (hI y hy) a).mul (continuousOn_iterated (hI y hy) w)
      have hdens := endpoint_integrable_of_bound ha hz (continuousOn_paramDensity hs a w)
        (fun t ht => (hB s hs' t ht).2)
      have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioo 0 1)) (s := Icc r d)
        (F := fun y t => kernel y a t * iterated y w t)
        (F' := fun y => paramDensity y a w) (Icc_mem_nhds hrs hsd)
        (by filter_upwards [Icc_mem_nhds hrs hsd] with y hy
            using (hcm y hy).aestronglyMeasurable measurableSet_Ioo)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
          (endpoint_integrable_of_bound ha hz (hcm s hs') (fun t ht => (hB s hs' t ht).1)))
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hdens).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun t ht y hy => (hB y hy t ht).2)
        (integrableOn_endpoint_majorant ha hz B)
        ((ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun t ht y hy =>
          (hasDerivAt_kernel_param (hI y hy) ht a).mul (hasDerivAt_iterated_param w (hI y hy) ht))
      have hder := hh.2
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at hder
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [] with y
      rw [congrFun (iterated_cons_of_not_allZero hz y) 1,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem tendsto_deletionDerivative_one (w : List I5C2Pole) {s : ℝ}
    (hs : s ∈ Ioo 0 1) (hw : ∀ u, w ≠ .one :: u) :
    Tendsto (deletionDerivative s w) (𝓝[<] 1) (𝓝 (iteratedOneDerivative s w)) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    have ha : a ≠ .one := fun h => hw w (by rw [h])
    by_cases hz : AllZero ((a :: w).map shadow)
    · rw [iteratedOneDerivative_of_allZero s hz,
        show deletionDerivative s (a :: w) = fun _ => 0 from
          funext (deletionDerivative_of_allZero s hz)]
      exact tendsto_const_nhds
    · obtain ⟨B, hB⟩ := endpoint_bounds hs.1 hs.2 a w
      have hi := endpoint_integrable_of_bound ha hz (continuousOn_paramDensity hs a w)
        (fun t ht => (hB s ⟨le_rfl, le_rfl⟩ t ht).2)
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
        (by rw [uIcc_of_le zero_le_one]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hi)
      rw [uIcc_of_le zero_le_one] at hc
      have ht := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT zero_lt_one)
      apply ht.congr'
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      have hix := hi.mono_set (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hx.2.le)
      have hcx := (continuousOn_deletionDerivative hs (a :: w)).continuousAt
        (isOpen_Ioo.mem_nhds hx)
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        (f' := paramDensity s a w) hx.1
        (fun _ ht => hasDerivAt_deletionDerivative_cons hs ⟨ht.1, ht.2.trans hx.2⟩ a w)
        hix (tendsto_deletionDerivative_zero hs (a :: w))
        (hcx.tendsto.mono_left nhdsWithin_le_nhds)
      simpa only [sub_zero] using he

end QED.ThreeLoopD.I5C2Pole
