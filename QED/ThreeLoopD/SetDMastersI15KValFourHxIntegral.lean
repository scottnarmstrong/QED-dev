/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxKernel
import QED.Polylog.ParamHPL
import QED.Polylog.ParamHPLLog

/-!
# Parameter calculus for the integrated signed words of master I15

The word and its parameter rate have integrable bounds at both slice endpoints,
uniformly for parameters bounded away from zero. The integral representation of the
primitive endpoint therefore supports differentiation in the parameter and passage
to the coalescence limit.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog.HPL

namespace QED.ThreeLoopD

private theorem i15Hx4_integral_dom {d : ℝ} {g : ℝ → ℝ → ℝ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : ∀ u ∈ Icc d 1, ∀ x ∈ Ioc (0 : ℝ) (1 / 2), |g u x| ≤ C * x ^ (-(1 / 2) : ℝ))
    (hR : ∀ u ∈ Icc d 1, ∀ x ∈ Ico (1 / 2 : ℝ) 1, |g u x| ≤ D * (1 - x) ^ (-(1 / 2) : ℝ)) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioo 0 1) ∧
      ∀ u ∈ Icc d 1, ∀ x ∈ Ioo (0 : ℝ) 1, |g u x| ≤ B x := by
  let B := fun x : ℝ => (C + D) * (x ^ (-(1 / 2) : ℝ) + (1 - x) ^ (-(1 / 2) : ℝ))
  refine ⟨B, QED.Polylog.ParamHPL.integrableOn_rpow_add_one_sub_rpow.const_mul _, ?_⟩
  intro u hu x hx
  have hl := rpow_nonneg hx.1.le (-(1 / 2) : ℝ)
  have hr := rpow_nonneg (sub_pos.2 hx.2).le (-(1 / 2) : ℝ)
  dsimp only [B]
  by_cases hm : x ≤ 1 / 2
  · exact (hL u hu x ⟨hx.1, hm⟩).trans
      (mul_le_mul (le_add_of_nonneg_right hD) (le_add_of_nonneg_right hr) hl
        (add_nonneg hC hD))
  · exact (hR u hu x ⟨le_of_not_ge hm, hx.2⟩).trans
      (mul_le_mul (le_add_of_nonneg_left hC) (le_add_of_nonneg_left hl) hr
        (add_nonneg hC hD))

private theorem i15Hx4Word_integral_dom {d : ℝ} (hd : 0 < d) (w : List I15Hx4Letter) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioo 0 1) ∧
      ∀ u ∈ Icc d 1, ∀ x ∈ Ioo (0 : ℝ) 1, |i15Hx4Word u w x| ≤ B x := by
  obtain ⟨D, hD, hR⟩ := i15Hx4Word_right_bound hd (by norm_num : (0 : ℝ) < 1 / 2) w
  by_cases hz : w.all (· == .zero) = true
  · obtain ⟨C, hC, hL⟩ := abs_log_pow_le w.length (δ := 1 / 2) (by norm_num)
    refine i15Hx4_integral_dom hC hD (fun u _ x hx => ?_) hR
    have he : i15Hx4Word u w x = log x ^ w.length / (w.length.factorial : ℝ) := by
      cases w with
      | nil => simp [i15Hx4Word]
      | cons a t => simp only [i15Hx4Word, hz, ↓reduceIte, List.length_cons]
    rw [he, abs_div, abs_pow, Nat.abs_cast]
    exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      (hL x ⟨hx.1, hx.2.trans (by norm_num)⟩)
  · obtain ⟨C, hC, hL⟩ := i15Hx4Word_left_bound hd (by norm_num : (1 / 2 : ℝ) < 1) w hz
    refine i15Hx4_integral_dom hC hD (fun u hu x hx => (hL u hu x hx).trans ?_) hR
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hx.1 (hx.2.trans (by norm_num)) (by norm_num)) hC

/-- Each signed word is integrable over the full slice. -/
theorem integrableOn_i15Hx4Word {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (w : List I15Hx4Letter) :
    IntegrableOn (i15Hx4Word u w) (Ioo 0 1) := by
  obtain ⟨B, hB, hdom⟩ := i15Hx4Word_integral_dom hu.1 w
  refine hB.mono' ((continuousOn_i15Hx4Word hu w).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
  rw [Real.norm_eq_abs]
  exact hdom u ⟨le_rfl, hu.2⟩ x hx

/-- The parameter limit of the primitive endpoint is the integral of the collapsed word. -/
theorem tendsto_i15Hx4PrimOne_param_one (w : List I15Hx4Letter) :
    Tendsto (fun u => i15Hx4PrimOne u w) (𝓝[<] 1)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, i15Hx4Word 1 w x)) := by
  obtain ⟨B, hB, hb⟩ := i15Hx4Word_integral_dom (by norm_num : (0 : ℝ) < 1 / 2) w
  have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (1 / 2) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hlim := QED.Polylog.ParamHPL.tendsto_setIntegral_param measurableSet_Ioo
    (g := fun x u => i15Hx4Word u w x)
    (hev.mono fun u hu => (continuousOn_i15Hx4Word
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2.le⟩ w).aestronglyMeasurable
      measurableSet_Ioo)
    (hev.mono fun u hu => hb u ⟨hu.1.le, hu.2.le⟩) hB
    (fun x hx => tendsto_i15Hx4Word_param_one w ⟨hx.1, hx.2.le⟩ (Or.inl hx.2))
  refine hlim.congr' (hev.mono fun u hu => ?_)
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩
  exact integral_i15Hx4Word hu' w (integrableOn_i15Hx4Word ⟨hu'.1, hu'.2.le⟩ w)

/-- The primitive endpoint differentiates by integrating the parameter rate on the slice. -/
theorem hasDerivAt_i15Hx4PrimOne_param {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : List I15Hx4Letter) :
    HasDerivAt (fun v => i15Hx4PrimOne v w)
      (∫ x in Ioo (0 : ℝ) 1, i15Hx4WordRate u w x) u := by
  have hd : 0 < u / 2 := half_pos hu.1
  obtain ⟨C, hC, hL⟩ :=
    i15Hx4WordRate_left_bound hd (by norm_num : (1 / 2 : ℝ) < 1) w
  obtain ⟨D, hD, hR⟩ :=
    i15Hx4WordRate_right_bound hd (by norm_num : (0 : ℝ) < 1 / 2) w
  obtain ⟨B, hB, hb⟩ := i15Hx4_integral_dom hC hD (fun v hv x hx =>
    (hL v hv x hx).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hx.1 (hx.2.trans (by norm_num)) (by norm_num)) hC)) hR
  have h := (QED.Polylog.ParamHPL.hasDerivAt_setIntegral_param measurableSet_Ioo hu
    (g := fun x v => i15Hx4Word v w x) (g' := fun x v => i15Hx4WordRate v w x)
    (fun v hv => (continuousOn_i15Hx4Word ⟨hv.1, hv.2.le⟩ w).aestronglyMeasurable
      measurableSet_Ioo)
    (integrableOn_i15Hx4Word ⟨hu.1, hu.2.le⟩ w)
    ((continuousOn_i15Hx4WordRate ⟨hu.1, hu.2.le⟩ w).aestronglyMeasurable measurableSet_Ioo)
    hd hB (fun x hx v hv hn => hb v ⟨by linarith [(abs_lt.1 hn).1], hv.2.le⟩ x hx)
    (fun x hx v hv => hasDerivAt_i15Hx4Word_param w hv ⟨hx.1, hx.2.le⟩ (Or.inl hx.2))).2
  have hev : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hu
  exact h.congr_of_eventuallyEq (hev.mono fun v hv =>
    (integral_i15Hx4Word hv w (integrableOn_i15Hx4Word ⟨hv.1, hv.2.le⟩ w)).symm)

end QED.ThreeLoopD
