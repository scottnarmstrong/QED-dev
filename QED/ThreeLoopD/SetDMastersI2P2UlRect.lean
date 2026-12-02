/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QED.ThreeLoopD.SetDMastersI2P1FRect
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Photon-line rectangle for the mixed moment

The reciprocal photon-line variables have sum `1 / s`. Keeping their
ratio gives the angular range and preserves the factor `a + b` in the
argument of the kernel.
-/

public section

open Set MeasureTheory Filter Real
open scoped ENNReal Pointwise

namespace QED.ThreeLoopD

private theorem i2P2Ul_rect_swap (L₁ L₂ : ℝ) {h : ℝ → ℝ → ℝ≥0∞}
    (hh : Measurable (Function.uncurry h)) :
    ∫⁻ u in Ioo 0 L₁, ∫⁻ S in Ioo u (u + L₂), h u S =
      ∫⁻ S, ∫⁻ u in Ioo (max 0 (S - L₂)) (min L₁ S), h u S := by
  set T : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < L₁ ∧ p.1 < p.2 ∧ p.2 < p.1 + L₂} with hT
  have hTm : MeasurableSet T := by
    refine (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))))
  have e1 : ∀ u, (Ioo 0 L₁).indicator (fun u => ∫⁻ S in Ioo u (u + L₂), h u S) u =
      ∫⁻ S, T.indicator (Function.uncurry h) (u, S) := by
    intro u
    by_cases hu : u ∈ Ioo 0 L₁
    · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioo]
      congr 1
      ext S
      by_cases hS : S ∈ Ioo u (u + L₂)
      · rw [indicator_of_mem hS, indicator_of_mem (show (u, S) ∈ T from
          ⟨hu.1, hu.2, hS.1, hS.2⟩)]
        rfl
      · rw [indicator_of_notMem hS, indicator_of_notMem (show (u, S) ∉ T from
          fun h => hS ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [indicator_of_notMem hu]
      symm
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun S => ?_)
      exact indicator_of_notMem (fun h => hu ⟨h.1, h.2.1⟩) _
  have e2 : ∀ S, ∫⁻ u, T.indicator (Function.uncurry h) (u, S) =
      ∫⁻ u in Ioo (max 0 (S - L₂)) (min L₁ S), h u S := by
    intro S
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext u
    by_cases hu : (u, S) ∈ T
    · have hu' : u ∈ Ioo (max 0 (S - L₂)) (min L₁ S) := by
        obtain ⟨h1, h2, h3, h4⟩ := hu
        exact ⟨max_lt h1 (by linarith), lt_min h2 h3⟩
      rw [indicator_of_mem hu, indicator_of_mem hu']
      rfl
    · have hu' : u ∉ Ioo (max 0 (S - L₂)) (min L₁ S) := by
        rintro ⟨h1, h2⟩
        exact hu ⟨(le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _),
          h2.trans_le (min_le_right _ _), by linarith [(le_max_right 0 (S - L₂)).trans_lt h1]⟩
      rw [indicator_of_notMem hu, indicator_of_notMem hu']
  have hm : Measurable (Function.uncurry fun u S => T.indicator (Function.uncurry h) (u, S)) :=
    hh.indicator hTm
  rw [← lintegral_indicator measurableSet_Ioo, lintegral_congr e1,
    lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr e2

private theorem i2P2Ul_rect_scale {A B s : ℝ} (hs : 0 < s) (F : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (max 0 (s⁻¹ - B⁻¹)) (min A⁻¹ s⁻¹), F u =
      ENNReal.ofReal (1 / s) *
        ∫⁻ θ in Ioo (max 0 (1 - s / B)) (min 1 (s / A)), F (s⁻¹ * θ) := by
  have hp := inv_pos.mpr hs
  have hl : s⁻¹ * max 0 (1 - s / B) = max 0 (s⁻¹ - B⁻¹) := by
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
    congr 1
    rw [mul_sub, mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hr : s⁻¹ * min 1 (s / A) = min A⁻¹ s⁻¹ := by
    rw [mul_min_of_nonneg _ _ hp.le, mul_one, min_comm]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hi := image_mul_left_Ioo hp (max 0 (1 - s / B)) (min 1 (s / A))
  rw [hl, hr] at hi
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => ((hasDerivAt_id' θ).const_mul s⁻¹).hasDerivWithinAt)
    ((mul_right_injective₀ hp.ne').injOn) F]
  simpa only [mul_one, abs_of_pos hp, one_div] using
    (lintegral_const_mul' (ENNReal.ofReal s⁻¹) (fun θ => F (s⁻¹ * θ))
      ENNReal.ofReal_ne_top)

/-- The parallel combination of the photon lines, with the angular dependence retained. -/
theorem i2P2Ul_rect {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ a in Ioi A, ∫⁻ b in Ioi B, ENNReal.ofReal (1 / (a + b) ^ 2) *
        g (a * b / (a + b)) (a + b) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (1 / s) *
        ∫⁻ θ in Ioo (max 0 (1 - s / B)) (min 1 (s / A)),
          g s (s / (θ * (1 - θ))) := by
  let G (u S : ℝ) := g S⁻¹ (u⁻¹ + (S - u)⁻¹)
  have hG : Measurable (Function.uncurry G) :=
    hg.comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  let H (u S : ℝ) := ENNReal.ofReal (1 / S ^ 2) * G u S
  have hH : Measurable (Function.uncurry H) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hG
  let I (S : ℝ) := Ioo (max 0 (S - B⁻¹)) (min A⁻¹ S)
  calc
    _ = ∫⁻ a in Ioi A, ∫⁻ v in Ioo 0 B⁻¹, ENNReal.ofReal (1 / v ^ 2) *
        (ENNReal.ofReal (1 / (a + v⁻¹) ^ 2) * g (a * v⁻¹ / (a + v⁻¹)) (a + v⁻¹)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ _ => i2P1FRect_inv hB _
    _ = ∫⁻ u in Ioo 0 A⁻¹, ENNReal.ofReal (1 / u ^ 2) * ∫⁻ v in Ioo 0 B⁻¹,
        ENNReal.ofReal (1 / v ^ 2) * (ENNReal.ofReal (1 / (u⁻¹ + v⁻¹) ^ 2) *
          g (u⁻¹ * v⁻¹ / (u⁻¹ + v⁻¹)) (u⁻¹ + v⁻¹)) := i2P1FRect_inv hA _
    _ = ∫⁻ u in Ioo 0 A⁻¹, ∫⁻ v in Ioo 0 B⁻¹, H u (u + v) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
      have hu0 : 0 < u := hu.1
      have hv0 : 0 < v := hv.1
      simp only [H, G, add_sub_cancel_left]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      · field_simp; ring
      · field_simp; ring
    _ = ∫⁻ u in Ioo 0 A⁻¹, ∫⁻ S in Ioo u (u + B⁻¹), H u S :=
      setLIntegral_congr_fun measurableSet_Ioo fun u _ => i2P1FRect_add u B⁻¹ (H u)
    _ = ∫⁻ S, ∫⁻ u in I S, H u S := i2P2Ul_rect_swap _ _ hH
    _ = ∫⁻ S in Ioi 0, ∫⁻ u in I S, H u S := by
      rw [← setLIntegral_eq_of_support_subset (s := Ioi 0)]
      intro S hS
      by_contra hS0
      apply hS
      have hSn : S ≤ 0 := not_lt.1 hS0
      have he : ¬ max 0 (S - B⁻¹) < min A⁻¹ S :=
        not_lt.mpr ((min_le_right _ _).trans (hSn.trans (le_max_left _ _)))
      simp only [I, Ioo_eq_empty he,
        Measure.restrict_empty, lintegral_zero_measure]
    _ = ∫⁻ s in Ioi 0, ENNReal.ofReal (1 / s ^ 2) * ∫⁻ u in I s⁻¹, H u s⁻¹ :=
      i2P1FRect_inv₀ _
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
      simp only [H, I]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        show 1 / s ^ 2 * (1 / s⁻¹ ^ 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul,
        i2P2Ul_rect_scale hs]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ ht => ?_
      have ht0 : 0 < θ := (le_max_left _ _).trans_lt ht.1
      have ht1 : 0 < 1 - θ := sub_pos.mpr (ht.2.trans_le (min_le_left _ _))
      have he : s⁻¹ - s⁻¹ * θ = s⁻¹ * (1 - θ) := by ring
      simp only [G, inv_inv, he]
      congr 1
      field_simp
      ring

end QED.ThreeLoopD
