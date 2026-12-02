/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7ScaleIntegral
import QED.ThreeLoopE.SetEMastersI7Area
import QED.ThreeLoopE.SetEMastersI7Band

/-!
# The value of the finite dotted I7 at zero

The scale integral splits into two finite lower integrals. The positive
area contributes four times pi^4/45, and the band contributes pi^4/45.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace QED.ThreeLoopE

private theorem i7ScaleDensity_pos {t v p : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) : 0 < i7ScaleDensity t v p := by
  let h := 1 - t
  let A := 1 / t
  let B := 1 / (h * (1 - h * v))
  let C := 1 / (t * h)
  let D := v / (1 - h * v)
  let T := 1 / h
  have ht0 := ht.1
  have hv0 := hv.1
  have hv1 := sub_pos.mpr hv.2
  have hh : 0 < h := sub_pos.mpr ht.2
  have hw : 0 < 1 - h * v := by
    dsimp only [h]
    nlinarith [mul_pos hv0 ht0, hv.2]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hDA : D < A := by
    dsimp only [D, A]
    rw [div_lt_div_iff₀ hw ht0]
    dsimp only [h]
    linarith [hv.2]
  have hCA : C - A = T := by
    dsimp only [A, C, T]
    field_simp
    dsimp only [h]
    ring
  have hBD : B - D = T := by
    dsimp only [B, D, T]
    have he : 1 - v * h ≠ 0 := by simpa only [mul_comm v h] using hw.ne'
    field_simp [hw.ne', he]
  have hr : 1 < (p + A) * (p + B) / ((p + C) * (p + D)) := by
    apply (one_lt_div (by positivity)).2
    have hc : C = A + T := by linarith
    have hb : B = D + T := by linarith
    rw [hc, hb]
    nlinarith [mul_pos (sub_pos.mpr hDA) hT]
  change 0 < log (1 + 1 / (t * v * p)) *
    log ((p + A) * (p + B) / ((p + C) * (p + D))) / (1 - v)
  exact div_pos (mul_pos (log_pos (lt_add_of_pos_right _ (by positivity))) (log_pos hr)) hv1

private noncomputable def i7ScaleLower (t v : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Ioi 0, ENNReal.ofReal (i7ScaleDensity t v p)

private theorem measurable_i7ScaleLower : Measurable (Function.uncurry i7ScaleLower) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (i7ScaleDensity z.1.1 z.1.2 z.2)) := by
    unfold i7ScaleDensity
    fun_prop
  exact hm.lintegral_prod_right'

private theorem i7ScaleLower_pos {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    0 < i7ScaleLower t v := by
  let f (p : ℝ) := ENNReal.ofReal (i7ScaleDensity t v p)
  have hm : Measurable f := by unfold f i7ScaleDensity; fun_prop
  change 0 < ∫⁻ p in Ioi 0, f p
  apply (setLIntegral_pos_iff hm).2
  have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support f ∩ Ioi 0 := by
    intro p hp
    have hp0 : 0 < p := zero_lt_one.trans hp.1
    exact ⟨(ENNReal.ofReal_pos.mpr (i7ScaleDensity_pos ht hv hp0)).ne', hp0⟩
  have ho : 0 < volume (Ioo (1 : ℝ) 2) := by simp
  exact ho.trans_le (measure_mono hsub)

private theorem i7Scale_partition {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i7ScaleLower t v + i7MinusLower t v = i7PlusLower t v := by
  have hpos := i7ScaleLower_pos ht hv
  have hr : i7ScaleLower t v = ENNReal.ofReal (i7ScalePlus t v - i7ScaleMinus t v) :=
    lintegral_i7ScaleDensity ht hv
  rw [hr] at hpos
  have hminus : 0 ≤ i7ScaleMinus t v := by
    have hx := i7Ratio_mem ht hv
    have hh := sub_pos.mpr ht.2
    unfold i7ScaleMinus
    have ht0 := ht.1
    have hv0 := hv.1
    have hv1 := sub_pos.mpr hv.2
    apply div_nonneg _ (by positivity)
    refine intervalIntegral.integral_nonneg hx.2.le ?_
    intro z hz
    exact sub_nonneg.mpr (i7ScaleK_le_scale (hx.1.trans_le hz.1) hh (by linarith [ht.1]))
  rw [hr, i7MinusLower_eq ht hv, i7PlusLower_eq ht hv,
    ← ENNReal.ofReal_add (ENNReal.ofReal_pos.mp hpos).le hminus, sub_add_cancel]

private theorem i7Scale_add_integral :
    (∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, i7ScaleLower t v) +
      (∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, i7MinusLower t v) =
        ENNReal.ofReal (4 * π ^ 4 / 45) := by
  rw [← lintegral_i7PlusLower]
  have hme : Measurable (fun t => ∫⁻ v in Ioo 0 1, i7ScaleLower t v) :=
    measurable_i7ScaleLower.lintegral_prod_right'
  rw [← lintegral_add_left hme]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hfm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (i7ScaleDensity t z.1 z.2)) := by
    unfold i7ScaleDensity
    fun_prop
  have hm : Measurable (i7ScaleLower t) := hfm.lintegral_prod_right'
  rw [← lintegral_add_left hm]
  exact setLIntegral_congr_fun measurableSet_Ioo fun v hv => i7Scale_partition ht hv

/-- The constant Taylor coefficient of the finite dotted master. -/
theorem setEI7F_zero : setEI7F 0 = setEI7F0 := by
  let F := ∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, i7ScaleLower t v
  let N := ∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, i7MinusLower t v
  have he : F + N = ENNReal.ofReal (4 * π ^ 4 / 45) := i7Scale_add_integral
  have hm : N = ENNReal.ofReal (π ^ 4 / 45) := lintegral_i7MinusLower
  have hF : F ≠ ∞ := by
    intro h
    rw [h, top_add] at he
    exact ENNReal.ofReal_ne_top he.symm
  have hN : N ≠ ∞ := hm.trans_ne ENNReal.ofReal_ne_top
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hF hN, hm, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hv : F.toReal = π ^ 4 / 15 := by linarith
  rw [setEI7F_at_zero_eq_scale]
  change (F.toReal : ℂ) = _
  rw [hv, setEI7F0]
  push_cast
  norm_num

end QED.ThreeLoopE
