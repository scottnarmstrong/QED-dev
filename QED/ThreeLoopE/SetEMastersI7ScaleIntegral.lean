/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7ScaleCoV
public import QED.ThreeLoopE.SetEMastersI7Scale

/-!
# Integration in the scale variable of the dotted I7

A logarithm of four linear factors gives the difference of two intervals
with the same length. Tonelli and the scale kernel integrate the positive
difference of reciprocal functions. The result is a difference of two
nonnegative parameter integrals.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal Interval

namespace QED.ThreeLoopE

/-- The rescaled ratio used for the last two integrations. -/
@[expose] noncomputable def i7Ratio (t v : ℝ) : ℝ := t * v / (1 - (1 - t) * v)

/-- Positive term after the scale integration. -/
@[expose] noncomputable def i7ScalePlus (t v : ℝ) : ℝ :=
  (∫ z in v * i7Ratio t v..i7Ratio t v, i7ScaleK z) / (t * v * (1 - v))

/-- Subtracted term after the scale integration. -/
@[expose] noncomputable def i7ScaleMinus (t v : ℝ) : ℝ :=
  (∫ z in i7Ratio t v..v, (1 - t)⁻¹ * i7ScaleK (z / (1 - t)) - i7ScaleK z) /
    (t * v * (1 - v))

theorem i7Ratio_mem {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i7Ratio t v ∈ Ioo 0 v := by
  have ht₀ := ht.1
  have hv₀ := hv.1
  have hh : 0 < 1 - (1 - t) * v := by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hv.2)]
  unfold i7Ratio
  refine ⟨by positivity, (div_lt_iff₀ hh).mpr ?_⟩
  nlinarith [mul_pos (mul_pos hv₀ (sub_pos.mpr ht.2)) (sub_pos.mpr hv.2)]

private theorem i7_integrable_scale_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable i7ScaleK volume a b :=
  (continuousOn_i7ScaleK.mono fun _ hx => lt_of_lt_of_le (lt_min ha hb) hx.1).intervalIntegrable

private theorem i7_integral_reciprocal_diff {p D A T : ℝ}
    (hp : 0 < p) (hD : 0 < D) (hA : 0 < A) (hT : 0 < T) :
    (∫ y in Ioo 0 T, (p + D + y)⁻¹ - (p + A + y)⁻¹) =
      log ((p + A) * (p + (D + T)) / ((p + (A + T)) * (p + D))) := by
  let f (y : ℝ) := (p + D + y)⁻¹ - (p + A + y)⁻¹
  let P (y : ℝ) := log (p + D + y) - log (p + A + y)
  have hD' (y : ℝ) (hy : y ∈ uIcc 0 T) : 0 < p + D + y := by
    rw [uIcc_of_le hT.le] at hy
    linarith [hy.1]
  have hA' (y : ℝ) (hy : y ∈ uIcc 0 T) : 0 < p + A + y := by
    rw [uIcc_of_le hT.le] at hy
    linarith [hy.1]
  have hc : ContinuousOn f (uIcc 0 T) :=
    ((by fun_prop : ContinuousOn (fun y : ℝ => p + D + y) _).inv₀
      (fun y hy => (hD' y hy).ne')).sub
      ((by fun_prop : ContinuousOn (fun y : ℝ => p + A + y) _).inv₀
        (fun y hy => (hA' y hy).ne'))
  have hd (y : ℝ) (hy : y ∈ uIcc 0 T) : HasDerivAt P (f y) y := by
    have ha := ((hasDerivAt_id' y).const_add (p + A)).log (hA' y hy).ne'
    have hb := ((hasDerivAt_id' y).const_add (p + D)).log (hD' y hy).ne'
    change HasDerivAt ((fun y => log (p + D + y)) - (fun y => log (p + A + y))) (f y) y
    simpa only [f, div_eq_mul_inv, one_mul] using hb.sub ha
  change (∫ y in Ioo 0 T, f y) = _
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) T =ᵐ[volume] Ioc 0 T),
    ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold P
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [add_zero, ← add_assoc]
  ring

private theorem i7_scale_interval_rescale {R D T : ℝ} (hR : 0 < R) :
    (∫ y in (0 : ℝ)..T, i7ScaleK ((D + y) / R)) =
      R * ∫ z in D / R..(D + T) / R, i7ScaleK z := by
  let g (y : ℝ) := i7ScaleK (y / R)
  change (∫ y in (0 : ℝ)..T, g (D + y)) = _
  rw [intervalIntegral.integral_comp_add_left g D, add_zero]
  dsimp only [g]
  rw [intervalIntegral.integral_comp_div i7ScaleK hR.ne']
  rfl

private theorem i7_scale_local_log {R D A T : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hA : 0 < A) (hT : 0 < T) (hDA : D ≤ A) :
    (∫⁻ p in Ioi 0, ENNReal.ofReal
      (log (1 + R / p) * log ((p + A) * (p + (D + T)) / ((p + (A + T)) * (p + D))))) =
      ENNReal.ofReal (R * ((∫ z in D / R..(D + T) / R, i7ScaleK z) -
        ∫ z in A / R..(A + T) / R, i7ScaleK z)) := by
  let f (p y : ℝ) := log (1 + R / p) * ((p + D + y)⁻¹ - (p + A + y)⁻¹)
  have hn (p y : ℝ) (hp : 0 < p) (hy : 0 ≤ y) : 0 ≤ f p y := by
    apply mul_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
    exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  have hm : Measurable (Function.uncurry (fun p y => ENNReal.ofReal (f p y))) := by
    unfold Function.uncurry f
    fun_prop
  have hfy (p : ℝ) (hp : p ∈ Ioi 0) : IntegrableOn (f p) (Ioo 0 T) := by
    have hp₀ : 0 < p := hp
    have hc : ContinuousOn (f p) (uIcc 0 T) := by
      unfold f
      apply continuousOn_const.mul
      apply ContinuousOn.sub
      all_goals
        apply ContinuousOn.inv₀ (by fun_prop)
        rw [uIcc_of_le hT.le]
        intro y hy
        exact ne_of_gt (by linarith [hy.1])
    exact hc.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  let gD (y : ℝ) := i7ScaleK ((D + y) / R)
  let gA (y : ℝ) := i7ScaleK ((A + y) / R)
  have hgi (G : ℝ) (hG : 0 < G) :
      IntervalIntegrable (fun y => i7ScaleK ((G + y) / R)) volume 0 T := by
    refine (continuousOn_i7ScaleK.comp (by fun_prop) ?_).intervalIntegrable
    rw [uIcc_of_le hT.le]
    intro y hy
    have hy₀ : 0 ≤ y := hy.1
    exact div_pos (by positivity) hR
  have hfp (y : ℝ) (hy : y ∈ Ioo 0 T) :
      IntegrableOn (fun p => f p y) (Ioi 0) ∧ (∫ p in Ioi 0, f p y) = gD y - gA y := by
    have hy₀ := hy.1
    obtain ⟨hI, hV⟩ := integral_i7ScaleK_rescaled hR (show 0 < D + y by positivity)
    obtain ⟨hI', hV'⟩ := integral_i7ScaleK_rescaled hR (show 0 < A + y by positivity)
    have he (p : ℝ) : f p y = log (1 + R / p) / (p + (D + y)) -
        log (1 + R / p) / (p + (A + y)) := by
      unfold f
      simp only [mul_sub, div_eq_mul_inv, add_assoc]
    simp_rw [he]
    exact ⟨hI.sub hI', by rw [integral_sub hI hI', hV, hV']⟩
  calc
    _ = ∫⁻ p in Ioi 0, ∫⁻ y in Ioo 0 T, ENNReal.ofReal (f p y) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hfy p hp)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => hn p y hp hy.1.le)]
      unfold f
      rw [integral_const_mul, i7_integral_reciprocal_diff hp hD hA hT]
    _ = ∫⁻ y in Ioo 0 T, ∫⁻ p in Ioi 0, ENNReal.ofReal (f p y) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y in Ioo 0 T, ENNReal.ofReal (gD y - gA y) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      obtain ⟨hI, hV⟩ := hfp y hy
      rw [← ofReal_integral_eq_lintegral_ofReal hI
          (ae_restrict_of_forall_mem measurableSet_Ioi fun p hp => hn p y hp hy.1.le), hV]
    _ = _ := by
      have hI : IntegrableOn (fun y => gD y - gA y) (Ioo 0 T) :=
        ((hgi D hD).sub (hgi A hA)).1.mono_set Ioo_subset_Ioc_self
      have hpos : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] (fun y => gD y - gA y) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => by
          change 0 ≤ gD y - gA y
          rw [← (hfp y hy).2]
          exact setIntegral_nonneg measurableSet_Ioi fun p hp => hn p y hp hy.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hI hpos,
        setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) T =ᵐ[volume] Ioc 0 T),
        ← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_sub (hgi D hD) (hgi A hA)]
      rw [i7_scale_interval_rescale hR, i7_scale_interval_rescale hR, mul_sub]

/-- At fixed t and v the scale integral is a difference of two positive terms. -/
theorem lintegral_i7ScaleDensity {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ p in Ioi 0, ENNReal.ofReal (i7ScaleDensity t v p)) =
      ENNReal.ofReal (i7ScalePlus t v - i7ScaleMinus t v) := by
  let h := 1 - t
  let T := 1 / h
  let R := 1 / (t * v)
  let D := v / (1 - h * v)
  let A := 1 / t
  let X := i7Ratio t v
  have ht0 := ht.1
  have hv0 := hv.1
  have hv1 := sub_pos.mpr hv.2
  have hh : 0 < h := sub_pos.mpr ht.2
  have hw : 0 < 1 - h * v := by
    dsimp only [h]
    nlinarith [mul_pos hh hv1]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hX := i7Ratio_mem ht hv
  have hDA : D ≤ A := by
    dsimp only [D, A]
    rw [div_le_div_iff₀ hw ht0]
    dsimp only [h]
    linarith [hv.2]
  have hhA : A + T = 1 / (t * h) := by
    dsimp only [A, T]
    field_simp
    dsimp only [h]
    ring
  have hhD : D + T = 1 / (h * (1 - h * v)) := by
    dsimp only [D, T]
    field_simp [hw.ne']
    ring_nf
    have he : 1 - v * h ≠ 0 := by simpa only [mul_comm v h] using hw.ne'
    field_simp [he]
    ring
  have hAr : A / R = v := by dsimp only [A, R]; field_simp
  have hDr : D / R = v * X := by
    dsimp only [D, R, X, i7Ratio, h]
    field_simp
  have hCr : (A + T) / R = v / h := by rw [hhA]; dsimp only [R]; field_simp
  have hBr : (D + T) / R = X / h := by
    rw [hhD]
    dsimp only [R, X, i7Ratio, h]
    field_simp
  let G (p : ℝ) :=
    log (1 + R / p) * log ((p + A) * (p + (D + T)) / ((p + (A + T)) * (p + D)))
  have hG : Measurable (fun p => ENNReal.ofReal (G p)) := by unfold G; fun_prop
  have hpEq (p : ℝ) (hp : p ∈ Ioi 0) : i7ScaleDensity t v p = (1 - v)⁻¹ * G p := by
    have hp₀ : 0 < p := hp
    unfold i7ScaleDensity G
    rw [hhA, hhD, show R / p = 1 / (t * v * p) by dsimp only [R]; field_simp]
    rw [div_eq_mul_inv, mul_comm]
  calc
    _ = (ENNReal.ofReal ((1 - v)⁻¹)) * ∫⁻ p in Ioi 0, ENNReal.ofReal (G p) := by
      rw [← lintegral_const_mul _ hG]
      refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
      rw [hpEq p hp, ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
      rw [show (∫⁻ p in Ioi 0, ENNReal.ofReal (G p)) =
          ENNReal.ofReal (R * ((∫ z in D / R..(D + T) / R, i7ScaleK z) -
            ∫ z in A / R..(A + T) / R, i7ScaleK z)) from
        i7_scale_local_log hR hD hA hT hDA,
        ← ENNReal.ofReal_mul (by positivity), hAr, hDr, hCr, hBr]
      congr 1
      have hX0 : 0 < X := hX.1
      have J := fun a b ha hb => i7_integrable_scale_interval (a := a) (b := b) ha hb
      have he1 := intervalIntegral.integral_add_adjacent_intervals
        (J (v * X) X (by positivity) hX0) (J X (X / h) hX0 (by positivity))
      have he2 := intervalIntegral.integral_add_adjacent_intervals
        (J X (X / h) hX0 (by positivity)) (J (X / h) (v / h) (by positivity) (by positivity))
      have he3 := intervalIntegral.integral_add_adjacent_intervals
        (J X v hX0 hv0) (J v (v / h) hv0 (by positivity))
      have hsi : IntervalIntegrable (fun z => i7ScaleK (z / h)) volume X v := by
        refine (continuousOn_i7ScaleK.comp (by fun_prop) ?_).intervalIntegrable
        rw [uIcc_of_le hX.2.le]
        intro z hz
        have hz0 : 0 < z := hX0.trans_le hz.1
        exact div_pos hz0 hh
      unfold i7ScalePlus i7ScaleMinus
      change _ = (∫ z in v * X..X, i7ScaleK z) / _ -
        (∫ z in X..v, h⁻¹ * i7ScaleK (z / h) - i7ScaleK z) / _
      rw [intervalIntegral.integral_sub (hsi.const_mul _) (J X v hX0 hv0),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div i7ScaleK hh.ne',
        smul_eq_mul, inv_mul_cancel_left₀ hh.ne', ← he1]
      dsimp only [R]
      have he4 : (∫ z in X..X / h, i7ScaleK z) - (∫ z in v..v / h, i7ScaleK z) =
          (∫ z in X..v, i7ScaleK z) - (∫ z in X / h..v / h, i7ScaleK z) := by
        linarith
      rw [show (∫ z in v * X..X, i7ScaleK z) + (∫ z in X..X / h, i7ScaleK z) -
          (∫ z in v..v / h, i7ScaleK z) =
        (∫ z in v * X..X, i7ScaleK z) +
          ((∫ z in X..X / h, i7ScaleK z) - (∫ z in v..v / h, i7ScaleK z)) by ring, he4]
      simp only [div_eq_mul_inv, mul_inv]
      ring

end QED.ThreeLoopE
