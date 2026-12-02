/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Bubble
import QED.ThreeLoopD.SetDMastersI3FValCoV
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Scale and ratio coordinates for the zeroth moment of the dotted I7

Invert s, then write u as a coordinate ratio at fixed t and p. The
resulting integral separates into a scale and two unit coordinates.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable def i7InvertedDensity (t p u : ℝ) : ℝ :=
  p / (1 + t * p + p * u) *
    (log (1 + 1 / (t * p)) + log (1 + 1 / (p * u))) *
    log (1 + 1 / ((1 + u) * p * (1 + t * (1 - t) * p)))

/-- The factor left to integrate over the scale p at fixed t and v. -/
@[expose] noncomputable def i7ScaleDensity (t v p : ℝ) : ℝ :=
  let h := 1 - t
  let A := 1 / t
  let B := 1 / (h * (1 - h * v))
  let C := 1 / (t * h)
  let D := v / (1 - h * v)
  log (1 + 1 / (t * v * p)) *
    log ((p + A) * (p + B) / ((p + C) * (p + D))) / (1 - v)

private theorem i7_inverted_density_eq {t p u : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) (hu : 0 < u) :
    (1 / p ^ 2) * i7BubbleMoment t (1 / p) u = i7InvertedDensity t p u := by
  have ht₀ := ht.1
  have hh : 0 < 1 - t := sub_pos.mpr ht.2
  unfold i7BubbleMoment i7InvertedDensity
  rw [show (1 / p) ^ 2 / ((1 / p + t * (1 - t)) * (1 + u)) =
      1 / ((1 + u) * p * (1 + t * (1 - t) * p)) by field_simp,
    div_div, div_div]
  field_simp
  ring

private theorem i7_odds_map_image {k : ℝ} (hk : 0 < k) :
    (fun v => k * v / (1 - v)) '' Ioo 0 1 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact div_pos (mul_pos hk hv.1) (sub_pos.mpr hv.2)
  · intro hu
    have hu₀ : 0 < u := hu
    refine ⟨u / (k + u), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
    dsimp only
    field_simp [hk.ne']
    ring

private theorem i7_odds_map_inj {k : ℝ} (hk : 0 < k) :
    InjOn (fun v => k * v / (1 - v)) (Ioo 0 1) := by
  intro v hv w hw he
  have e := (div_eq_div_iff (sub_pos.mpr hv.2).ne' (sub_pos.mpr hw.2).ne').1 he
  have e' : k * v = k * w := by linear_combination e
  exact mul_left_cancel₀ hk.ne' e'

private theorem i7_odds_map_deriv {k v : ℝ} (hv : v ≠ 1) :
    HasDerivAt (fun v => k * v / (1 - v)) (k / (1 - v) ^ 2) v := by
  have hv' : 1 - v ≠ 0 := sub_ne_zero.mpr hv.symm
  have he : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := by
    simpa using (hasDerivAt_id' v).const_sub 1
  refine (((hasDerivAt_id' v).const_mul k).div he hv').congr_deriv ?_
  ring

/-- Substitution by the odds ratio with a positive scale. -/
theorem i7_lintegral_odds {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi 0, g u) = ∫⁻ v in Ioo 0 1, ENNReal.ofReal (k / (1 - v) ^ 2) *
      g (k * v / (1 - v)) := by
  have hd (v : ℝ) (hv : v ∈ Ioo 0 1) :
      HasDerivWithinAt (fun v => k * v / (1 - v)) (k / (1 - v) ^ 2) (Ioo 0 1) v :=
    (i7_odds_map_deriv hv.2.ne).hasDerivWithinAt
  rw [← i7_odds_map_image hk,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd (i7_odds_map_inj hk)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have h : 0 < 1 - v := sub_pos.mpr hv.2
  rw [abs_of_pos (by positivity)]

private theorem i7_scale_log_eq {t v p : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) :
    let h := 1 - t
    let u := ((1 + t * p) / p) * v / (1 - v)
    1 + 1 / ((1 + u) * p * (1 + t * h * p)) =
      (p + 1 / t) * (p + 1 / (h * (1 - h * v))) /
        ((p + 1 / (t * h)) * (p + v / (1 - h * v))) := by
  dsimp only
  have ht₀ := ht.1
  have hv₀ := hv.1
  have ht₁ := sub_pos.mpr ht.2
  have hv₁ := sub_pos.mpr hv.2
  have hh : 0 < 1 - (1 - t) * v := by nlinarith
  have hd : 0 < p + v / (1 - (1 - t) * v) := by positivity
  apply (eq_div_iff (mul_pos (by positivity) hd).ne').2
  field_simp
  ring_nf
  have he : 1 - v + v * t ≠ 0 := by linarith
  field_simp [he]
  ring

private theorem i7_scale_density_eq {t v p : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hp : 0 < p) :
    let k := (1 + t * p) / p
    k / (1 - v) ^ 2 * i7InvertedDensity t p (k * v / (1 - v)) = i7ScaleDensity t v p := by
  dsimp only
  let k := (1 + t * p) / p
  let u := k * v / (1 - v)
  have ht₀ := ht.1
  have hv₀ := hv.1
  have hv₁ := sub_pos.mpr hv.2
  have hk : 0 < k := by dsimp only [k]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  have hsum : log (1 + 1 / (t * p)) + log (1 + 1 / (p * u)) =
      log (1 + 1 / (t * v * p)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    dsimp only [u, k]
    field_simp
    ring
  change k / (1 - v) ^ 2 * i7InvertedDensity t p u = i7ScaleDensity t v p
  unfold i7InvertedDensity i7ScaleDensity
  rw [hsum, i7_scale_log_eq ht hv hp]
  have hcoef : k / (1 - v) ^ 2 * (p / (1 + t * p + p * u)) = 1 / (1 - v) := by
    dsimp only [k, u]
    field_simp
    ring
  calc
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, hcoef]
      simp only [div_eq_mul_inv]
      ac_rfl

private theorem i7ScaleDensity_measurable (t : ℝ) :
    Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (i7ScaleDensity t z.2 z.1)) := by
  unfold i7ScaleDensity
  fun_prop

private theorem i7_scale_lintegral_at_t {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0, ENNReal.ofReal (i7BubbleMoment t s u)) =
      ∫⁻ v in Ioo 0 1, ∫⁻ p in Ioi 0, ENNReal.ofReal (i7ScaleDensity t v p) := by
  rw [QED.ThreeLoopD.i3V_lintegral_inv one_pos]
  calc
    _ = ∫⁻ p in Ioi 0, ∫⁻ u in Ioi 0, ENNReal.ofReal (i7InvertedDensity t p u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only
      have hp₀ : 0 < p := hp
      have hm : Measurable (fun u => ENNReal.ofReal (i7BubbleMoment t (1 / p) u)) := by
        unfold i7BubbleMoment
        fun_prop
      rw [← lintegral_const_mul _ hm]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity), i7_inverted_density_eq ht hp₀ hu]
    _ = ∫⁻ p in Ioi 0, ∫⁻ v in Ioo 0 1, ENNReal.ofReal (i7ScaleDensity t v p) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro p hp
      dsimp only
      let k := (1 + t * p) / p
      have ht₀ := ht.1
      have hp₀ : 0 < p := hp
      have hk : 0 < k := by dsimp only [k]; positivity
      rw [i7_lintegral_odds hk]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro v hv
      have hv₁ := sub_pos.mpr hv.2
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity), i7_scale_density_eq ht hv hp₀]
    _ = _ := lintegral_lintegral_swap (i7ScaleDensity_measurable t).aemeasurable

/-- The zeroth moment as an integral over scale and two unit ratios. -/
theorem setEI7F_at_zero_eq_scale :
    setEI7F 0 = ((∫⁻ t in Ioo 0 1, ∫⁻ v in Ioo 0 1, ∫⁻ p in Ioi 0,
      ENNReal.ofReal (i7ScaleDensity t v p)).toReal : ℝ) := by
  rw [setEI7F_at_zero_eq_bubble]
  congr 2
  exact setLIntegral_congr_fun measurableSet_Ioo fun _ ht => i7_scale_lintegral_at_t ht

end QED.ThreeLoopE
