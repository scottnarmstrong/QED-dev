/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleAtOne
public import QED.ThreeLoopE.SetEMastersI4P2ScaleRatioSq
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import QED.Polylog.ParamHPL

/-!
# Set (e), master I₄: normalized log products at the scale pole

Each affine factor starts at one, so the logarithm of its ratio vanishes
at zero. The squared-log primitive uses the one-sided limits at one from
`QED/ThreeLoopE/SetEMastersI4P2ScaleAtOne.lean`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology QED.Polylog
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The lower endpoint of the normalized ratio-square primitive at zero. -/
noncomputable def i4ScaleRatioSquareZero (a b : ℝ) : ℝ :=
  if a = b then 0 else
    -2 * zeta3 - (if b = 0 then 0 else i4LogSqPolePrim (a / b) 1)

private theorem i4_ratio_square_zero_tendsto {a b : ℝ} (hb : b < 1) :
    Tendsto (i4LogSqRatioPolePrim 1 (-a) 1 (-b) 0) (𝓝[>] 0)
      (𝓝 (i4ScaleRatioSquareZero a b)) := by
  by_cases hab : a = b
  · subst b
    have e : i4LogSqRatioPolePrim 1 (-a) 1 (-a) 0 = fun _ => 0 := by
      funext s
      by_cases h : a = 0 <;> simp [i4LogSqRatioPolePrim, h]
    rw [e, i4ScaleRatioSquareZero, ite_eq_left rfl]
    exact tendsto_const_nhds
  let v (s : ℝ) := (1 - a * s) / (1 - b * s)
  have hc : ContinuousAt v 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
  have ht : Tendsto v (𝓝[>] 0) (𝓝 1) := by
    have e : v 0 = 1 := by simp [v]
    rw [← e]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hl : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with s h₀ h₁
    exact ⟨h₀, h₁⟩
  have hprim : Tendsto (fun s => i4LogSqPolePrim 1 (v s)) (𝓝[>] 0) (𝓝 (-2 * zeta3)) := by
    rcases lt_or_gt_of_ne hab with h | h
    · refine i4_tendsto_log_sq_pole_prim_one_right.comp (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)
      filter_upwards [hl] with s hs
      exact (one_lt_div (i4_scale_affine_pos hb (Ioo_subset_Icc_self hs))).2
        (sub_lt_sub_left (mul_lt_mul_of_pos_right h hs.1) 1)
    · refine i4_tendsto_log_sq_pole_prim_one_left.comp (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)
      filter_upwards [hl] with s hs
      exact (div_lt_one (i4_scale_affine_pos hb (Ioo_subset_Icc_self hs))).2
        (sub_lt_sub_left (mul_lt_mul_of_pos_right h hs.1) 1)
  unfold i4ScaleRatioSquareZero
  rw [ite_eq_right hab]
  by_cases hb₀ : b = 0
  · subst b
    rw [ite_eq_left (show (0 : ℝ) = 0 from rfl), sub_zero]
    refine hprim.congr ?_
    intro s
    simp [i4LogSqRatioPolePrim, v, neg_mul, ← sub_eq_add_neg, hab]
  · have hne : 1 ≠ a / b := by
      intro h
      exact hab (by have := (eq_div_iff hb₀).1 h; linarith)
    have hcont := (i4_hasDerivAt_log_sq_pole_prim zero_lt_one hne).continuousAt
    have h := hprim.sub (hcont.tendsto.comp ht)
    rw [ite_eq_right hb₀]
    refine h.congr ?_
    intro s
    have dd : -a + b ≠ 0 := by intro e; exact hab (by linarith)
    simp [i4LogSqRatioPolePrim, dd, hb₀, v, neg_mul, ← sub_eq_add_neg]

private theorem i4_ratio_square_value {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntegrableOn (fun s => log ((1 - a * s) / (1 - b * s)) ^ 2 / s) (Ioo 0 1) ∧
    (∫ s in Ioo (0 : ℝ) 1, log ((1 - a * s) / (1 - b * s)) ^ 2 / s) =
      i4LogSqRatioPolePrim 1 (-a) 1 (-b) 0 1 - i4ScaleRatioSquareZero a b := by
  let v (s : ℝ) := (1 - a * s) / (1 - b * s)
  let L (s : ℝ) := log (v s)
  let G (s : ℝ) := a * dilogKer (a * s) - b * dilogKer (b * s)
  have hc : ContinuousOn L (Icc 0 1) := by
    have e : EqOn L (fun s => log (1 - a * s) - log (1 - b * s)) (Icc 0 1) := fun s hs =>
      log_div (i4_scale_affine_pos ha hs).ne' (i4_scale_affine_pos hb hs).ne'
    exact ((i4_continuousOn_scale_log ha).sub (i4_continuousOn_scale_log hb)).congr e
  have hG (c : ℝ) (hh : c < 1) :
      ContinuousOn (fun s => c * dilogKer (c * s)) (Icc 0 1) :=
    (continuousOn_dilogKer.comp (by fun_prop) (fun s hs =>
      i4_scale_mul_lt_one hh hs)).const_mul c
  have hi := ((hc.mul ((hG a ha).sub (hG b hb))).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hI : IntegrableOn (fun s => L s ^ 2 / s) (Ioo 0 1) := by
    refine hi.congr_fun ?_ measurableSet_Ioo
    intro s hs
    have h (c : ℝ) : c * dilogKer (c * s) = log (1 - c * s) / s := by
      by_cases h0 : c = 0
      · simp [h0]
      unfold dilogKer
      rw [ite_eq_right (mul_ne_zero h0 hs.1.ne')]
      field_simp
    change L s * G s = _
    have e : G s = L s / s := by
      unfold G L v
      rw [h a, h b, log_div (i4_scale_affine_pos ha (Ioo_subset_Icc_self hs)).ne'
        (i4_scale_affine_pos hb (Ioo_subset_Icc_self hs)).ne', sub_div]
    rw [e]
    ring
  have hd (s : ℝ) (hs : s ∈ Icc 0 1) (hs0 : s ≠ 0) :
      HasDerivAt (i4LogSqRatioPolePrim 1 (-a) 1 (-b) 0) (L s ^ 2 / s) s := by
    have h₁ : 0 < 1 + (-a) * s := by
      simpa only [neg_mul, ← sub_eq_add_neg] using i4_scale_affine_pos ha hs
    have h₂ : 0 < 1 + (-b) * s := by
      simpa only [neg_mul, ← sub_eq_add_neg] using i4_scale_affine_pos hb hs
    simpa only [L, v, neg_mul, ← sub_eq_add_neg, sub_zero] using
      i4_hasDerivAt_log_sq_ratio_pole h₁ h₂ hs0
  exact ⟨hI, ParamHPL.setIntegral_Ioo_deriv zero_lt_one
    (fun s hs => hd s (Ioo_subset_Icc_self hs) hs.1.ne') hI
    (i4_ratio_square_zero_tendsto (a := a) hb)
    ((hd 1 (by norm_num) one_ne_zero).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

/-- The log-product primitive difference at the two scale endpoints. -/
noncomputable def i4ScaleLogProductZeroValue (a b : ℝ) : ℝ :=
  i4LogProductPolePrim 1 (-a) 1 (-b) 0 1 -
    (i4ScaleRatioSquareZero a 0 + i4ScaleRatioSquareZero b 0 - i4ScaleRatioSquareZero a b) / 2

theorem i4_scale_log_product_zero_value {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log (1 - a * s) * log (1 - b * s) / s) =
      i4ScaleLogProductZeroValue a b := by
  have ha0 : (0 : ℝ) < 1 := zero_lt_one
  let T (a b s : ℝ) := log ((1 - a * s) / (1 - b * s)) ^ 2 / s
  let f := T a 0
  let g := T b 0
  let h := T a b
  have hf : IntegrableOn f (Ioo 0 1) := (i4_ratio_square_value ha ha0).1
  have hg : IntegrableOn g (Ioo 0 1) := (i4_ratio_square_value hb ha0).1
  have hh : IntegrableOn h (Ioo 0 1) := (i4_ratio_square_value ha hb).1
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, ((f + g) s - h s) / 2 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      simp only [f, g, h, T, Pi.add_apply, zero_mul, sub_zero, div_one,
        log_div (i4_scale_affine_pos ha (Ioo_subset_Icc_self hs)).ne'
          (i4_scale_affine_pos hb (Ioo_subset_Icc_self hs)).ne']
      ring
    _ = _ := by
      rw [integral_div, integral_sub (hf.add hg) hh]
      have he : (∫ s in Ioo (0 : ℝ) 1, (f + g) s) =
          (∫ s in Ioo (0 : ℝ) 1, f s) + ∫ s in Ioo (0 : ℝ) 1, g s := integral_add hf hg
      rw [he]
      dsimp only [f, g, h, T]
      rw [(i4_ratio_square_value ha ha0).2, (i4_ratio_square_value hb ha0).2,
        (i4_ratio_square_value ha hb).2]
      unfold i4ScaleLogProductZeroValue i4LogProductPolePrim
      simp only [neg_zero]
      ring

end QED.ThreeLoopE

end
