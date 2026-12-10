/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1Section
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic

/-!
# Set (e), master I₄: quadratic domination of the linear moment

The two negative photon logarithms are decreasing in the photon coordinate.
Their squared differences therefore dominate the squared differences of
`log x`. Integrating the differences gives a uniform lower bound of one for
the photon variance. It also bounds the absolute first moment by the second
moment.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

private noncomputable def i4PhotonLog (A r x : ℝ) : ℝ :=
  A - log x - 3 * log (1 - r + r * x)

private theorem i4_integrableOn_base_log {lo hi : ℝ} (hs : Ioo lo hi ⊆ Ioo 0 1) :
    IntegrableOn log (Ioo lo hi) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    intervalIntegral.intervalIntegrable_log').mono_set hs

private theorem i4_integrableOn_base_log_sq :
    IntegrableOn (fun x => log x ^ 2) (Ioo 0 1) := by
  simpa only [sq_abs] using QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 2

private theorem i4_unit_const (C : ℝ) : (∫ _ in Ioo (0 : ℝ) 1, C) = C := by
  simp [Measure.real, Real.volume_Ioo]

private theorem i4_unit_const_integrable (C : ℝ) :
    IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) :=
  integrableOn_const (by simp [Real.volume_Ioo])

private theorem i4_photon_first_moment (A : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IntegrableOn (i4PhotonLog A r) (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, i4PhotonLog A r x = A + 4 + 3 * ((1 - r) / r) * log (1 - r) := by
  have hc : ContinuousOn (fun x : ℝ => log (1 - r + r * x)) (Icc 0 1) := by
    refine continuousOn_log.comp (by fun_prop) fun _ hx => ?_
    exact mem_compl_singleton_iff.mpr
      (add_pos_of_pos_of_nonneg (sub_pos.mpr hr1) (mul_nonneg hr.le hx.1)).ne'
  have hg := (hc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hl := i4_integrableOn_base_log (lo := 0) (hi := 1) subset_rfl
  have hA := i4_unit_const_integrable A
  refine ⟨(hA.sub hl).sub (hg.const_mul 3), ?_⟩
  have he : (∫ x in Ioo (0 : ℝ) 1, i4PhotonLog A r x) =
      ((∫ _ in Ioo (0 : ℝ) 1, A) - ∫ x in Ioo (0 : ℝ) 1, log x) -
        ∫ x in Ioo (0 : ℝ) 1, 3 * log (1 - r + r * x) :=
    (integral_sub (hA.sub hl) (hg.const_mul 3)).trans
      (congrArg (· - (∫ x in Ioo (0 : ℝ) 1, 3 * log (1 - r + r * x))) (integral_sub hA hl))
  rw [he, integral_const_mul, i4_unit_const, i4P2_integral_log_unit,
    i4P2_integral_log_affine hr hr1]
  ring

private theorem i4_integral_sqdiff {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Ioo 0 1)) (a : ℝ) :
    IntegrableOn (fun x => (a - f x) ^ 2) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, (a - f x) ^ 2 =
        a ^ 2 - 2 * a * (∫ x in Ioo (0 : ℝ) 1, f x) + ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 := by
  let g (x : ℝ) := a ^ 2 - (2 * a) * f x + f x ^ 2
  have e : (fun x => (a - f x) ^ 2) = g := by funext x; unfold g; ring
  have ha := i4_unit_const_integrable (a ^ 2)
  have hc := hf.const_mul (2 * a)
  have hi : IntegrableOn g (Ioo 0 1) := (ha.sub hc).add hf2
  rw [e]
  refine ⟨hi, ?_⟩
  have he : (∫ x in Ioo (0 : ℝ) 1, g x) =
      ((∫ _ in Ioo (0 : ℝ) 1, a ^ 2) - ∫ x in Ioo (0 : ℝ) 1, (2 * a) * f x) +
        ∫ x in Ioo (0 : ℝ) 1, f x ^ 2 :=
    (integral_add (ha.sub hc) hf2).trans
      (congrArg (· + (∫ x in Ioo (0 : ℝ) 1, f x ^ 2)) (integral_sub ha hc))
  rw [he, integral_const_mul, i4_unit_const]

private theorem i4_integral_sqdiff_twice {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Ioo 0 1)) :
    IntegrableOn (fun x => ∫ y in Ioo (0 : ℝ) 1, (f x - f y) ^ 2) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, (f x - f y) ^ 2 =
        2 * ((∫ x in Ioo (0 : ℝ) 1, f x ^ 2) - (∫ x in Ioo (0 : ℝ) 1, f x) ^ 2) := by
  let m := ∫ x in Ioo (0 : ℝ) 1, f x
  let q := ∫ x in Ioo (0 : ℝ) 1, f x ^ 2
  have he : (fun x => ∫ y in Ioo (0 : ℝ) 1, (f x - f y) ^ 2) =
      fun x => f x ^ 2 - (2 * m) * f x + q := by
    funext x
    rw [(i4_integral_sqdiff hf hf2 (f x)).2]
    change f x ^ 2 - 2 * f x * m + q = f x ^ 2 - 2 * m * f x + q
    ring
  rw [he]
  have hi := hf.const_mul (2 * m)
  have hq := i4_unit_const_integrable q
  refine ⟨(hf2.sub hi).add hq, ?_⟩
  have ev : (∫ x in Ioo (0 : ℝ) 1, f x ^ 2 - (2 * m) * f x + q) =
      (q - ∫ x in Ioo (0 : ℝ) 1, (2 * m) * f x) + ∫ _ in Ioo (0 : ℝ) 1, q :=
    (integral_add (hf2.sub hi) hq).trans
      (congrArg (· + (∫ _ in Ioo (0 : ℝ) 1, q)) (integral_sub hf2 hi))
  rw [ev, integral_const_mul, i4_unit_const]
  change q - 2 * m * m + q = 2 * (q - m ^ 2)
  ring

private theorem i4_photon_sqdiff_ge {A r x y : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    (log x - log y) ^ 2 ≤ (i4PhotonLog A r x - i4PhotonLog A r y) ^ 2 := by
  unfold i4PhotonLog
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 < 1 - r + r * s :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hr1) (mul_nonneg hr.le hs)
  rcases le_total x y with hxy | hyx
  · have hL := log_le_log hx.1 hxy
    have hR := log_le_log (hp x hx.1.le)
      (add_le_add_right (mul_le_mul_of_nonneg_left hxy hr.le) _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR),
      sq_nonneg (log (1 - r + r * y) - log (1 - r + r * x))]
  · have hL := log_le_log hy.1 hyx
    have hR := log_le_log (hp y hy.1.le)
      (add_le_add_right (mul_le_mul_of_nonneg_left hyx hr.le) _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR),
      sq_nonneg (log (1 - r + r * x) - log (1 - r + r * y))]

theorem i4_photon_variance_ge_one (A : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    1 ≤ i4P2UnitMoment A r - (A + 4 + 3 * ((1 - r) / r) * log (1 - r)) ^ 2 := by
  obtain ⟨hg, hv⟩ := i4_photon_first_moment A hr hr1
  have hg2 : IntegrableOn (fun x => i4PhotonLog A r x ^ 2) (Ioo 0 1) :=
    integrableOn_i4P2UnitIntegrand A hr hr1
  have hl := i4_integrableOn_base_log (lo := 0) (hi := 1) subset_rfl
  have hl2 := i4_integrableOn_base_log_sq
  obtain ⟨hil, el⟩ := i4_integral_sqdiff_twice hl hl2
  obtain ⟨hig, eg⟩ := i4_integral_sqdiff_twice hg hg2
  have hh := setIntegral_mono_on hil hig measurableSet_Ioo (fun x hx =>
    setIntegral_mono_on (i4_integral_sqdiff hl hl2 (log x)).1
      (i4_integral_sqdiff hg hg2 (i4PhotonLog A r x)).1 measurableSet_Ioo fun y hy =>
        i4_photon_sqdiff_ge hr hr1 hx hy)
  rw [el, eg, hv, i4P2_integral_log_unit, i4P2_integral_log_sq_unit] at hh
  change _ ≤ 2 * (i4P2UnitMoment A r - _) at hh
  linarith only [hh]

private theorem i4_photon_linear_abs_le (A : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    |A + 4 + 3 * ((1 - r) / r) * log (1 - r)| ≤ i4P2UnitMoment A r := by
  let m := A + 4 + 3 * ((1 - r) / r) * log (1 - r)
  have hh : 1 ≤ i4P2UnitMoment A r - m ^ 2 := i4_photon_variance_ge_one A hr hr1
  apply abs_le.mpr
  constructor
  · nlinarith only [hh, sq_nonneg (m + 1 / 2)]
  · nlinarith only [hh, sq_nonneg (m - 1 / 2)]

private theorem i4_integral_section_linear {lo hi r : ℝ} (A : ℝ)
    (hlo : 0 ≤ lo) (h : lo < hi) (hhi : hi ≤ 1) :
    IntegrableOn (fun x => A - log x - log (1 - x) + 4 +
      3 * ((1 - r) / r) * log (1 - r)) (Ioo lo hi) ∧
    ∫ x in Ioo lo hi, A - log x - log (1 - x) + 4 + 3 * ((1 - r) / r) * log (1 - r) =
      i4P1SectionValue A r lo hi := by
  let B := A + 4 + 3 * ((1 - r) / r) * log (1 - r)
  have hs : Ioo lo hi ⊆ Ioo 0 1 := Ioo_subset_Ioo hlo hhi
  have hl := i4_integrableOn_base_log hs
  have hr := i10_integrableOn_log_one_sub.mono_set hs
  have hc : IntegrableOn (fun _ : ℝ => B) (Ioo lo hi) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have he : (fun x => A - log x - log (1 - x) + 4 + 3 * ((1 - r) / r) * log (1 - r)) =
      (fun _ => B) - log - (fun x => log (1 - x)) := by
    funext x
    simp only [Pi.sub_apply, B]
    ring
  rw [he]
  refine ⟨(hc.sub hl).sub hr, ?_⟩
  have ev : (∫ x in Ioo lo hi, (((fun _ : ℝ => B) - log) - (fun x => log (1 - x))) x) =
      (((∫ _ in Ioo lo hi, B) - ∫ x in Ioo lo hi, log x) - ∫ x in Ioo lo hi, log (1 - x)) :=
    (integral_sub (hc.sub hl) hr).trans
      (congrArg (· - (∫ x in Ioo lo hi, log (1 - x))) (integral_sub hc hl))
  rw [ev, setIntegral_const, i4P2_integral_log_subinterval hlo h hhi,
    i4P2_integral_log_reflect hlo h hhi]
  simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h.le),
    smul_eq_mul, i4P1SectionValue, i4P1SectionPrim, B]
  ring

/-- Domination survives integrating the bounded section. -/
theorem i4_section_linear_abs_le_quadratic {lo hi r : ℝ} (A : ℝ)
    (hlo : 0 ≤ lo) (h : lo < hi) (hhi : hi ≤ 1) (hr : 0 < r) (hr1 : r < 1) :
    |i4P1SectionValue A r lo hi| ≤ i4P2SectionValue A r lo hi := by
  obtain ⟨hgi, he⟩ := i4_integral_section_linear (r := r) A hlo h hhi
  rw [← he, ← i4P2_integral_section A hlo h hhi hr hr1]
  let g (x : ℝ) := A - log x - log (1 - x) + 4 + 3 * ((1 - r) / r) * log (1 - r)
  let f (x : ℝ) := i4P2UnitMoment (A - log x - log (1 - x)) r
  change |∫ x in Ioo lo hi, g x| ≤ ∫ x in Ioo lo hi, f x
  have hpt : ∀ x, |g x| ≤ f x := fun x => i4_photon_linear_abs_le _ hr hr1
  have hneg : IntegrableOn (fun x => -g x) (Ioo lo hi) := hgi.neg
  have hfi : IntegrableOn f (Ioo lo hi) := by
    have hz : IntegrableOn (fun x => A - log x - log (1 - x)) (Ioo lo hi) := by
      have hh := hgi.sub (integrableOn_const (C := (4 + 3 * ((1 - r) / r) * log (1 - r)))
        (by simp [Real.volume_Ioo] : volume (Ioo lo hi) ≠ ⊤))
      exact hh.congr_fun (fun x _ => by dsimp [g]; ring) measurableSet_Ioo
    have hI : IntegrableOn (fun x => (A - log x - log (1 - x) + 4) ^ 2) (Ioo lo hi) := by
      have hl := (QED.Polylog.ParamHPL.integrableOn_abs_log_pow_Ioo 2).mono_set
        (Ioo_subset_Ioo hlo hhi)
      have hr := (QED.Polylog.ParamHPL.integrableOn_abs_log_one_sub_pow_Ioo 2).mono_set
        (Ioo_subset_Ioo hlo hhi)
      have hc : IntegrableOn (fun _ : ℝ => (A + 4) ^ 2) (Ioo lo hi) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      refine (((hc.add hl).add hr).const_mul 3).mono' (by fun_prop) ?_
      filter_upwards with x
      simp only [Pi.add_apply, sq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (A + 4 + log x), sq_nonneg (A + 4 + log (1 - x)),
        sq_nonneg (log x - log (1 - x))]
    let d := 6 * ((1 - r) / r)
    let L := log (1 - r)
    have hC : IntegrableOn (fun _ : ℝ => 16 + d * (4 * L - 2 * L ^ 2 - QED.Polylog.Li₂ r))
        (Ioo lo hi) := integrableOn_const (by simp [Real.volume_Ioo])
    refine ((hI.add hC).add (hz.const_mul (d * L))).congr_fun ?_ measurableSet_Ioo
    intro x _
    dsimp only [Pi.add_apply, f]
    rw [i4P2UnitMoment_eq _ hr hr1]
    unfold i4P2PhotonValue d L
    ring
  apply abs_le.mpr
  constructor
  · have hh := setIntegral_mono_on hneg hfi measurableSet_Ioo fun x _ =>
      (neg_le_abs (g x)).trans (hpt x)
    rw [integral_neg] at hh
    linarith only [hh]
  · exact setIntegral_mono_on hgi hfi measurableSet_Ioo fun x _ => (le_abs_self _).trans (hpt x)

end QED.ThreeLoopE

end
