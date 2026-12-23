/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3P1Half
public import QED.ThreeLoopE.SetEMastersI3P1Alpha

/-!
# The two parts of the logarithmic weight of the dotted I₃ integral

The weight splits into a part of constant sign, which involves only the bubble denominator, and
the logarithm of the invariant `U`. The first part becomes one integral over `z ∈ (0, 1)`, and
each sign of the second an integral over `(z, α, ρ)`.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

/-- The sign-definite part of the weight. -/
@[expose] noncomputable def i3p1R (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (3 * log (i3FPoly z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) -
    3 * log (z.2.1 * (1 - z.2.1) * z.2.2.2.2 * (1 + z.2.2.2.2)) - 2 * log (z.1 * (1 - z.1))) /
    ((1 + z.2.2.2.2) * i3FPoly z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

/-- The part of the weight with the logarithm of `U`. -/
@[expose] noncomputable def i3p1T (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  log (i3p1Us z.2.1 z.2.2.2.2) /
    ((1 + z.2.2.2.2) * i3FPoly z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

theorem i3p1_poly_symm (x s u v t : ℝ) : i3FPoly x (1 - s) v u t = i3FPoly x s u v t := by
  unfold i3FPoly; ring

theorem i3p1Us_symm (s t : ℝ) : i3p1Us (1 - s) t = i3p1Us s t := by
  unfold i3p1Us; rw [sub_sub_cancel, mul_comm (1 - s) s]

private theorem measurable_i3p1Li₂ : Measurable QED.Polylog.Li₂ := by
  unfold QED.Polylog.Li₂
  exact Measurable.tsum (fun _ => by fun_prop)

theorem measurable_i3p1R : Measurable i3p1R := by unfold i3p1R i3FPoly; fun_prop

theorem measurable_i3p1T : Measurable i3p1T := by unfold i3p1T i3p1Us i3FPoly; fun_prop

theorem i3p1Qs_pos {s w t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    0 < i3p1Qs s w t := by
  have h0 := hs.1
  have h1 : 0 < 1 - s := sub_pos.2 hs.2
  have h2 := hw.1
  unfold i3p1Qs
  positivity

/-- The radial variable of the electron parameters, traded for `q = (1 - y)² / y`. -/
theorem i3p1_lintegral_radial {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (h : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal u * h (u ^ 2 * i3p1Q z) =
      ∫⁻ y in Ioo z 1, ENNReal.ofReal ((1 - y ^ 2) / y ^ 2) *
        (ENNReal.ofReal (1 / (2 * i3p1Q z)) * h (i3p1Q y)) := by
  have hQ := i3p1Q_pos hz
  rw [← i3p1_lintegral_Q hz (fun q => ENNReal.ofReal (1 / (2 * i3p1Q z)) * h q)]
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => u ^ 2 * i3p1Q z) (2 * u * i3p1Q z) (Ioo 0 1) u :=
    fun u _ => (((hasDerivAt_pow 2 u).mul_const (i3p1Q z)).congr_deriv (by simp)).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => u ^ 2 * i3p1Q z) (Ioo 0 1) := by
    intro a ha b hb hab
    have := mul_right_cancel₀ hQ.ne' hab
    exact (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 this
  have him : (fun u : ℝ => u ^ 2 * i3p1Q z) '' Ioo 0 1 = Ioo 0 (i3p1Q z) := by
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      have := hu.1
      refine ⟨by positivity, ?_⟩
      have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      simp only
      nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨√(q / i3p1Q z), ⟨Real.sqrt_pos.2 (by positivity), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hQ]; exact h2
      · simp only
        rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hQ.ne']
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hu0 := hu.1
  simp only
  rw [← mul_assoc, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- Lower integral of a nonnegative function from its interval integral. -/
theorem i3p1_lintegral_of_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hi)
    (ae_restrict_of_forall_mem measurableSet_Ioo h0)).symm

private theorem lintegral_W {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ a in Ioo 0 ((1 - z) / z), ENNReal.ofReal (i3p1W (i3p1Q z) a) =
      ENNReal.ofReal (2 * z / (1 + z) * (-log z)) := by
  obtain ⟨h1, h2⟩ := i3p1_integral_W hz
  have hb : 0 < (1 - z) / z := div_pos (sub_pos.2 hz.2) hz.1
  rw [i3p1_lintegral_of_integral hb.le h1 (fun a ha => ?_), h2]
  have : 0 < i3p1M (i3p1Q z) a := ha.1.trans_le (le_max_left _ _)
  have := ha.1
  unfold i3p1W
  positivity

/-- The nested integral of the bubble weight over the bubble parameter. -/
private theorem lintegral_g {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (i3p1g x (i3p1Q z)) =
      ENNReal.ofReal (-(z / (1 - z ^ 2) * i3p1G z)) := by
  obtain ⟨h1, h2⟩ := i3p1_integral_g hz
  rw [i3p1_lintegral_of_integral zero_le_one h1
    (fun x hx => i3p1g_nonneg hx (i3p1Q_pos hz).le), h2]

theorem i3p1G_nonpos {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : i3p1G z ≤ 0 := by
  have h : 0 ≤ ∫ x in (0 : ℝ)..1, i3p1g x (i3p1Q z) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx => i3p1g_nonneg hx (i3p1Q_pos hz).le
  rw [(i3p1_integral_g hz).2] at h
  have : 0 < z / (1 - z ^ 2) := div_pos hz.1 (by nlinarith [hz.1, hz.2])
  nlinarith

/-- The tail integral `2 P`. -/
private theorem lintegral_P {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 ≤ i3p1P y ∧ ∫⁻ z in Ioo 0 y, ENNReal.ofReal (2 * (-log z) / (1 - z)) =
      ENNReal.ofReal (2 * i3p1P y) := by
  have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z => 2 * i3p1P z) (2 * (-log z) / (1 - z)) z := by
    intro z hz
    have h0 := hz.1.ne'
    have h1 : 1 - z ≠ 0 := by linarith [hz.2]
    have d1 := QED.Polylog.hasDerivAt_Li₂ (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩) h0
    have d2 := (hasDerivAt_log h0).mul (((hasDerivAt_id z).const_sub 1).log h1)
    refine ((d1.add d2).const_mul 2).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have h0 : Filter.Tendsto (fun z => 2 * i3p1P z) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have d : HasDerivAt (fun z : ℝ => log (1 - z)) (-1 / (1 - 0)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by simp)
    have t1 := i3p1_tendsto_log_mul d (by simp)
    have t2 := QED.Polylog.hasDerivAt_Li₂_zero.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [i3p1P] using (t2.add t1).const_mul 2
  have hn : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ 2 * (-log z) / (1 - z) := fun z hz =>
    div_nonneg (by linarith [log_nonpos hz.1.le hz.2.le]) (sub_pos.2 hz.2).le
  have h := QED.Polylog.intervalIntegrable_and_integral_eq_of_nonneg' hy.1
    (fun z hz => hd z ⟨hz.1, hz.2.trans hy.2⟩) (fun z hz => hn z ⟨hz.1, hz.2.trans hy.2⟩) h0
    ((hd y hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at h
  constructor
  · have h2 : 0 ≤ ∫ z in (0 : ℝ)..y, 2 * (-log z) / (1 - z) := by
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun z hz => hn z ⟨hz.1, hz.2.trans hy.2⟩
    linarith [h.2]
  · rw [i3p1_lintegral_of_integral hy.1.le h.1 (fun z hz => hn z ⟨hz.1, hz.2.trans hy.2⟩), h.2]

theorem i3p1_A_nonneg {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 ≤ -(2 * i3p1P z * i3p1G z) / z := by
  have h1 := (lintegral_P hz).1
  have h2 := i3p1G_nonpos hz
  exact div_nonneg (by nlinarith) hz.1.le

/-- **The sign-definite part.** -/
theorem i3p1_lintegral_R :
    ∫⁻ z in i3FDom, ENNReal.ofReal (i3p1R z) =
      ENNReal.ofReal (25 / 3 * π ^ 2 * QED.Polylog.zeta3) := by
  have hgm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (i3p1g p.1 p.2) := by
    unfold i3p1g; fun_prop
  have hQm : Measurable i3p1Q := by unfold i3p1Q; fun_prop
  have hGm : Measurable i3p1G := by
    have := measurable_i3p1Li₂
    unfold i3p1G; fun_prop
  calc
    _ = 2 * ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - z ^ 2) / z ^ 2) * ∫⁻ a in Ioo 0 ((1 - z) / z),
          ENNReal.ofReal (i3p1W (i3p1Q z) a) * ∫⁻ _ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal u * ENNReal.ofReal (i3p1g x (u ^ 2 * i3p1Q z)) := by
      refine i3p1_lintegral_dom (f := fun z => ENNReal.ofReal (i3p1R z))
        (K := fun x u p => ENNReal.ofReal u * ENNReal.ofReal (i3p1g x (u ^ 2 * p.1)))
        measurable_i3p1R.ennreal_ofReal (fun x s u v t => ?_) (fun x u => ?_) ?_
      · simp only [i3p1R, i3p1_poly_symm, sub_sub_cancel, mul_comm (1 - s) s]
      · exact (hgm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (x, u ^ 2 * p.1))).const_mul _
      · intro x hx u hu w hw t ht s hs
        have ht : 0 < t := ht
        have hq : 0 < u ^ 2 * i3p1Qs s w t := mul_pos (pow_pos hu.1 2) (i3p1Qs_pos hs hw ht)
        have hs0 := hs.1
        have hs1 : 0 < 1 - s := sub_pos.2 hs.2
        have hx0 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
        have hc : 0 < 1 + x * (1 - x) * (u ^ 2 * i3p1Qs s w t) := by positivity
        have hd : 0 < s * (1 - s) * t * (1 + t) := by positivity
        simp only
        rw [mul_left_comm, i3p1R]
        congr 1
        rw [← ENNReal.ofReal_mul (by unfold i3p1D; positivity)]
        simp only
        rw [i3p1_poly_eq hs ht, log_mul hd.ne' hc.ne', i3p1g, i3p1D]
        congr 1
        generalize log (1 + x * (1 - x) * (u ^ 2 * i3p1Qs s w t)) = l1
        generalize 1 + x * (1 - x) * (u ^ 2 * i3p1Qs s w t) = c at *
        field_simp
        ring
    _ = 2 * ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - z ^ 2) / z ^ 2 * (2 * z / (1 + z) * (-log z))) *
          (ENNReal.ofReal u * ENNReal.ofReal (i3p1g x (u ^ 2 * i3p1Q z))) := by
      congr 1
      refine lintegral_congr fun x => lintegral_congr fun u =>
        setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hj : 0 ≤ (1 - z ^ 2) / z ^ 2 := div_nonneg (by nlinarith [hz.1, hz.2]) (sq_nonneg z)
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
      rw [lintegral_mul_const _ (by unfold i3p1W i3p1M; fun_prop), lintegral_W hz, ← mul_assoc,
        ← ENNReal.ofReal_mul hj]
    _ = 2 * ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - z ^ 2) / z ^ 2 *
        (2 * z / (1 + z) * (-log z))) * ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal u *
          ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (i3p1g x (u ^ 2 * i3p1Q z)) := by
      congr 1
      have hgm' : Measurable fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (i3p1g q.1.1 (q.1.2 ^ 2 * i3p1Q q.2)) :=
        hgm.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
          (q.1.1, q.1.2 ^ 2 * i3p1Q q.2))
      set J : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ((1 - z ^ 2) / z ^ 2 *
        (2 * z / (1 + z) * (-log z))) with hJ
      have hJm : Measurable J := by unfold J; fun_prop
      have hF : Measurable fun q : (ℝ × ℝ) × ℝ => J q.2 * (ENNReal.ofReal q.1.2 *
          ENNReal.ofReal (i3p1g q.1.1 (q.1.2 ^ 2 * i3p1Q q.2))) :=
        (hJm.comp measurable_snd).mul ((by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal q.1.2).mul hgm')
      calc
        _ = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
            J z * (ENNReal.ofReal u * ENNReal.ofReal (i3p1g x (u ^ 2 * i3p1Q z))) :=
          lintegral_congr fun x => i3V_swap (f := fun p : ℝ × ℝ => J p.2 *
            (ENNReal.ofReal p.1 * ENNReal.ofReal (i3p1g x (p.1 ^ 2 * i3p1Q p.2))))
            (hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => ((x, p.1), p.2)))
        _ = ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
            J z * (ENNReal.ofReal u * ENNReal.ofReal (i3p1g x (u ^ 2 * i3p1Q z))) :=
          i3V_swap (f := fun p : ℝ × ℝ => ∫⁻ u in Ioo (0 : ℝ) 1, J p.2 *
            (ENNReal.ofReal u * ENNReal.ofReal (i3p1g p.1 (u ^ 2 * i3p1Q p.2))))
            (i3V_meas_lint (f := fun q : (ℝ × ℝ) × ℝ => J q.1.2 * (ENNReal.ofReal q.2 *
              ENNReal.ofReal (i3p1g q.1.1 (q.2 ^ 2 * i3p1Q q.1.2))))
              (hF.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
                ((q.1.1, q.2), q.1.2))))
        _ = _ := by
          refine lintegral_congr fun z => ?_
          rw [i3V_swap (f := fun p : ℝ × ℝ => J z * (ENNReal.ofReal p.2 *
            ENNReal.ofReal (i3p1g p.1 (p.2 ^ 2 * i3p1Q z))))
            (hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => ((p.1, p.2), z)))]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun u => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = 2 * ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo z 1,
        ENNReal.ofReal ((-log z) / (1 - z)) * ENNReal.ofReal (-i3p1G y / y) := by
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hz0 := hz.1
      have hz1 : 0 < 1 - z := sub_pos.2 hz.2
      have hl : 0 ≤ -log z := neg_nonneg.2 (log_nonpos hz.1.le hz.2.le)
      have hQ := i3p1Q_pos hz
      have hj : 0 ≤ (1 - z ^ 2) / z ^ 2 := div_nonneg (by nlinarith) (sq_nonneg z)
      simp only
      rw [i3p1_lintegral_radial hz
        (fun q => ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (i3p1g x q)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.trans hy.1, hy.2⟩
      have hy0 := hy'.1
      have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.2]
      simp only
      rw [lintegral_g hy', ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, i3p1Q]
      field_simp
    _ = 2 * ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo 0 y,
        ENNReal.ofReal ((-log z) / (1 - z)) * ENNReal.ofReal (-i3p1G y / y) := by
      congr 1
      refine i3p1_swap (f := fun p : ℝ × ℝ => ENNReal.ofReal ((-log p.1) / (1 - p.1)) *
        ENNReal.ofReal (-i3p1G p.2 / p.2)) (by fun_prop) measurableSet_Ioo measurableSet_Ioo
        (by measurability) (fun z y => ?_)
      simp only [mem_Ioo]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨a.trans c, d⟩, a, c⟩
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨c, d.trans b⟩, d, b⟩
    _ = ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (-(2 * i3p1P y * i3p1G y) / y) := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      obtain ⟨hP, hPv⟩ := lintegral_P hy
      simp only
      rw [lintegral_mul_const _ (by fun_prop), ← mul_assoc,
        ← lintegral_const_mul' _ _ (by simp)]
      have e : ∀ z : ℝ, 2 * ENNReal.ofReal (-log z / (1 - z)) =
          ENNReal.ofReal (2 * (-log z) / (1 - z)) := fun z => by
        rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num)]; simp
      simp only [e]
      rw [hPv, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ = _ := by
      obtain ⟨h1, h2⟩ := i3p1_integral_A fun z hz => i3p1_A_nonneg hz
      rw [i3p1_lintegral_of_integral zero_le_one h1 fun z hz => i3p1_A_nonneg hz, h2]

/-- The weight in `z` of the part with the logarithm of `U`. -/
@[expose] noncomputable def i3p1K (z : ℝ) : ℝ := (1 + z) / (z * (1 - z)) * log z ^ 2

theorem i3p1K_nonneg {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 ≤ i3p1K z := by
  have := hz.1
  have := sub_pos.2 hz.2
  unfold i3p1K
  positivity

private theorem lintegral_K {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((1 - z ^ 2) / z ^ 2) * (2 * ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal u *
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + x * (1 - x) * (u ^ 2 * i3p1Q z)))) =
      ENNReal.ofReal (i3p1K z) := by
  have hz0 := hz.1
  have hz1 : 0 < 1 - z := sub_pos.2 hz.2
  have hQ := i3p1Q_pos hz
  have hj : 0 ≤ (1 - z ^ 2) / z ^ 2 := div_nonneg (by nlinarith) (sq_nonneg z)
  have hin : ∀ y ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / (1 + x * (1 - x) * i3p1Q y)) =
        ENNReal.ofReal (y / (1 - y ^ 2) * (-2 * log y)) := by
    intro y hy
    obtain ⟨h1, h2⟩ := i3p1_integral_den hy
    rw [i3p1_lintegral_of_integral zero_le_one h1 (fun x hx => ?_), h2]
    have := mul_nonneg (mul_pos hx.1 (sub_pos.2 hx.2)).le (i3p1Q_pos hy).le
    positivity
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => -(1 / (2 * i3p1Q z)) * log y ^ 2)
      (1 / (2 * i3p1Q z) * (-2 * log y / y)) y := fun y hy =>
    (((hasDerivAt_log hy.ne').pow 2).const_mul _).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hn : ∀ y ∈ Ioo z 1, 0 ≤ 1 / (2 * i3p1Q z) * (-2 * log y / y) := fun y hy => by
    have h0 := hz0.trans hy.1
    have := log_nonpos h0.le hy.2.le
    have : 0 ≤ -2 * log y := by linarith
    positivity
  have h := QED.Polylog.intervalIntegrable_and_integral_eq_of_nonneg' hz.2
    (fun y hy => hd y (hz0.trans hy.1)) hn
    ((hd z hz0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hd 1 one_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [i3p1_lintegral_radial hz (fun q => ∫⁻ x in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (1 / (1 + x * (1 - x) * q)))]
  have e : ∫⁻ y in Ioo z 1, ENNReal.ofReal ((1 - y ^ 2) / y ^ 2) *
      (ENNReal.ofReal (1 / (2 * i3p1Q z)) * ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / (1 + x * (1 - x) * i3p1Q y))) =
      ∫⁻ y in Ioo z 1, ENNReal.ofReal (1 / (2 * i3p1Q z) * (-2 * log y / y)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.trans hy.1, hy.2⟩
    have hy0 := hy'.1
    have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.2]
    simp only
    rw [hin y hy', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [e, i3p1_lintegral_of_integral hz.2.le h.1 hn, h.2,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul hj]
  congr 1
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, i3p1Q, i3p1K, log_one]
  field_simp
  ring

/-- **The part with the logarithm of `U`**, for either sign. -/
theorem i3p1_lintegral_T (σ : ℝ) :
    ∫⁻ z in i3FDom, ENNReal.ofReal (σ * i3p1T z) =
      ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (i3p1K z) * ∫⁻ a in Ioo 0 ((1 - z) / z),
        ENNReal.ofReal (i3p1W (i3p1Q z) a) * ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (σ * log (i3p1V (i3p1Q z) a r)) := by
  have hQm : Measurable i3p1Q := by unfold i3p1Q; fun_prop
  set d : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (1 / (1 + p.1 * (1 - p.1) * (p.2.1 ^ 2 * i3p1Q p.2.2))) with hdd
  have hdm : Measurable d := by unfold d; fun_prop
  set I : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ((1 - z ^ 2) / z ^ 2) *
    ∫⁻ a in Ioo 0 ((1 - z) / z), ENNReal.ofReal (i3p1W (i3p1Q z) a) * ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (σ * log (i3p1V (i3p1Q z) a r)) with hI
  have hIm : Measurable I := by
    have hin : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (i3p1W (i3p1Q p.1) p.2) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (σ * log (i3p1V (i3p1Q p.1) p.2 r)) :=
      Measurable.mul (by unfold i3p1W i3p1M; fun_prop) (i3V_meas_lint
        (f := fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (σ * log (i3p1V (i3p1Q q.1.1) q.1.2 q.2)))
        (by unfold i3p1V i3p1M; fun_prop))
    have hT : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < (1 - p.1) / p.1} := by measurability
    have h := (hin.indicator hT).lintegral_prod_right' (ν := volume)
    refine Measurable.mul (by fun_prop) ?_
    convert h using 2 with z
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  calc
    _ = 2 * ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - z ^ 2) / z ^ 2) * ∫⁻ a in Ioo 0 ((1 - z) / z),
          ENNReal.ofReal (i3p1W (i3p1Q z) a) * ∫⁻ r in Ioo (0 : ℝ) 1,
            ENNReal.ofReal u * ENNReal.ofReal (1 / (1 + x * (1 - x) * (u ^ 2 * i3p1Q z))) *
              ENNReal.ofReal (σ * log (i3p1V (i3p1Q z) a r)) := by
      refine i3p1_lintegral_dom (f := fun z => ENNReal.ofReal (σ * i3p1T z))
        (K := fun x u p => ENNReal.ofReal u *
          ENNReal.ofReal (1 / (1 + x * (1 - x) * (u ^ 2 * p.1))) * ENNReal.ofReal (σ * log p.2))
        (measurable_i3p1T.const_mul σ).ennreal_ofReal (fun x s u v t => ?_)
        (fun x u => by fun_prop) ?_
      · simp only [i3p1T, i3p1_poly_symm, i3p1Us_symm]
      · intro x hx u hu w hw t ht s hs
        have ht : 0 < t := ht
        have hu0 := hu.1
        have hq : 0 < u ^ 2 * i3p1Qs s w t := mul_pos (pow_pos hu.1 2) (i3p1Qs_pos hs hw ht)
        have hs0 := hs.1
        have hs1 : 0 < 1 - s := sub_pos.2 hs.2
        have hx0 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
        have hc : 0 < 1 + x * (1 - x) * (u ^ 2 * i3p1Qs s w t) := by positivity
        have hD : 0 ≤ i3p1D s t := by unfold i3p1D; positivity
        simp only
        rw [← ENNReal.ofReal_mul hu0.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul hu0.le, i3p1T]
        simp only
        rw [i3p1_poly_eq hs ht, i3p1D]
        congr 1
        generalize log (i3p1Us s t) = l1
        generalize 1 + x * (1 - x) * (u ^ 2 * i3p1Qs s w t) = c at *
        field_simp
    _ = 2 * ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (0 : ℝ) 1,
        ENNReal.ofReal u * d (x, u, z) * I z := by
      congr 1
      refine lintegral_congr fun x => lintegral_congr fun u => lintegral_congr fun z => ?_
      have hne : ENNReal.ofReal u * d (x, u, z) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      simp only [hI]
      rw [mul_left_comm, ← lintegral_const_mul' _ _ hne]
      congr 1
      refine lintegral_congr fun a => ?_
      rw [mul_left_comm, ← lintegral_const_mul' _ _ hne]
    _ = 2 * ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal u * d (x, u, z) * I z := by
      congr 1
      have hF : Measurable fun q : ℝ × ℝ × ℝ => ENNReal.ofReal q.2.1 * d q * I q.2.2 := by
        fun_prop
      calc
        _ = ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal u * d (x, u, z) * I z :=
          lintegral_congr fun x => i3V_swap (f := fun p : ℝ × ℝ =>
            ENNReal.ofReal p.1 * d (x, p.1, p.2) * I p.2)
            (hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (x, p.1, p.2)))
        _ = ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal u * d (x, u, z) * I z :=
          i3V_swap (f := fun p : ℝ × ℝ => ∫⁻ u in Ioo (0 : ℝ) 1,
            ENNReal.ofReal u * d (p.1, u, p.2) * I p.2)
            (i3V_meas_lint (f := fun q : (ℝ × ℝ) × ℝ =>
              ENNReal.ofReal q.2 * d (q.1.1, q.2, q.1.2) * I q.1.2)
              (hF.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
                (q.1.1, q.2, q.1.2))))
        _ = _ := lintegral_congr fun z => i3V_swap (f := fun p : ℝ × ℝ =>
            ENNReal.ofReal p.2 * d (p.1, p.2, z) * I z)
            (hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2, z)))
    _ = _ := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hdz : Measurable fun p : ℝ × ℝ => d (p.2, p.1, z) :=
        hdm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, p.1, z))
      have e1 : ∀ u, ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal u * d (x, u, z) * I z =
          (ENNReal.ofReal u * ∫⁻ x in Ioo (0 : ℝ) 1, d (x, u, z)) * I z := fun u => by
        have hm : Measurable fun x => d (x, u, z) :=
          hdm.comp (by fun_prop : Measurable fun x : ℝ => (x, u, z))
        rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm]
      simp only [e1]
      rw [lintegral_mul_const _ (Measurable.mul (by fun_prop) (i3V_meas_lint hdz)),
        ← lintegral_K hz]
      simp only [hI, hdd]
      ring

end QED.ThreeLoopE
