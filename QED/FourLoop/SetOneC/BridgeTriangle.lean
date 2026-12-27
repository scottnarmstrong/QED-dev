/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeGauge

/-!
# Integrals over the open triangle

The triangle `{(a, d) : 0 < a, 0 < d, a + d < 1}` (`ksUTri`) as an iterated integral
(`integral_tri`), and a criterion for integrability by a weight that depends on `a` only
(`integrableOn_tri`).
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

theorem mem_tri {a d : ℝ} : (a, d) ∈ ksUTri ↔ a ∈ Ioo (0 : ℝ) 1 ∧ d ∈ Ioo (0 : ℝ) (1 - a) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, -⟩, h3, h4⟩
    exact ⟨h1, h3, by simp only; linarith⟩

theorem tri_slice (F : ℝ × ℝ → ℝ) (a : ℝ) :
    (fun d => ksUTri.indicator F (a, d)) =
      if a ∈ Ioo (0 : ℝ) 1 then (Ioo 0 (1 - a)).indicator (fun d => F (a, d)) else 0 := by
  funext d
  split_ifs with h
  · by_cases hd : d ∈ Ioo (0 : ℝ) (1 - a)
    · rw [indicator_of_mem hd, indicator_of_mem (mem_tri.2 ⟨h, hd⟩)]
    · rw [indicator_of_notMem hd, indicator_of_notMem fun h' => hd (mem_tri.1 h').2]
  · rw [indicator_of_notMem fun h' => h (mem_tri.1 h').1]
    rfl

/-- **The integral over the triangle as an iterated integral.** -/
theorem integral_tri {F : ℝ × ℝ → ℝ} (h : IntegrableOn F ksUTri) :
    ∫ p in ksUTri, F p = ∫ a in Ioo (0 : ℝ) 1, ∫ d in Ioo (0 : ℝ) (1 - a), F (a, d) := by
  rw [← integral_indicator measurableSet_tri]
  have h' : Integrable (ksUTri.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_tri).2 h
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ h',
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext a
  rw [tri_slice, indicator_apply]
  split_ifs with ha
  · exact integral_indicator measurableSet_Ioo
  · simp

theorem integrableOn_slice {F : ℝ × ℝ → ℝ} (h : IntegrableOn F ksUTri) :
    IntegrableOn (fun a => ∫ d in Ioo (0 : ℝ) (1 - a), F (a, d)) (Ioo 0 1) := by
  have h' : Integrable (ksUTri.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff measurableSet_tri).2 h
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine h'.integral_prod_left.congr (Filter.Eventually.of_forall fun a => ?_)
  simp only
  rw [tri_slice, indicator_apply]
  split_ifs with ha
  · exact integral_indicator measurableSet_Ioo
  · simp

/-- A bounded measurable function is integrable over the triangle. -/
theorem integrableOn_tri_of_bound {F : ℝ × ℝ → ℝ} {C : ℝ} (hF : Measurable F)
    (h : ∀ p ∈ ksUTri, |F p| ≤ C) : IntegrableOn F ksUTri := by
  have hf : volume ksUTri ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ?_
      (measure_mono fun p hp => ?_)
    · exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    · obtain ⟨h1, h2, h3⟩ := hp
      exact ⟨⟨h1.le, by linarith⟩, h2.le, by linarith⟩
  refine Measure.integrableOn_of_bounded (M := C) hf hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_tri] with p hp using h p hp

/-- **Integrability over the triangle from a weight in the first variable.** -/
theorem integrableOn_tri {F : ℝ × ℝ → ℝ} {w : ℝ → ℝ} (hF : AEStronglyMeasurable F
    (volume.restrict ksUTri)) (hw : IntegrableOn (fun a => (1 - a) * w a) (Ioo 0 1))
    (h : ∀ p ∈ ksUTri, |F p| ≤ w p.1) (hm : Measurable w) : IntegrableOn F ksUTri := by
  have hW : IntegrableOn (fun p : ℝ × ℝ => w p.1) ksUTri := by
    rw [← integrable_indicator_iff measurableSet_tri]
    have hs : AEStronglyMeasurable (ksUTri.indicator fun p : ℝ × ℝ => w p.1)
        (volume.prod volume) :=
      ((hm.comp measurable_fst).indicator measurableSet_tri).aestronglyMeasurable
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integrable_prod_iff hs]
    constructor
    · refine Filter.Eventually.of_forall fun a => ?_
      rw [tri_slice]
      split_ifs
      · rw [integrable_indicator_iff measurableSet_Ioo]
        change IntegrableOn (fun _ => w a) (Ioo 0 (1 - a))
        exact integrableOn_const (by simp) (by simp)
      · exact integrable_zero _ _ _
    · have e : (fun a => ∫ d, ‖ksUTri.indicator (fun p : ℝ × ℝ => w p.1) (a, d)‖) =
          (Ioo 0 1).indicator fun a => |(1 - a) * w a| := by
        funext a
        have h1 := congrFun (tri_slice (fun p => ‖w p.1‖) a)
        have h2 : ∀ d, ‖ksUTri.indicator (fun p : ℝ × ℝ => w p.1) (a, d)‖ =
            ksUTri.indicator (fun p : ℝ × ℝ => ‖w p.1‖) (a, d) := fun d =>
          norm_indicator_eq_indicator_norm _ _
        simp only [h2, h1, indicator_apply]
        split_ifs with ha
        · have h3 : 0 ≤ 1 - a := by linarith [ha.2]
          change ∫ d, (Ioo 0 (1 - a)).indicator (fun _ => ‖w a‖) d = _
          rw [integral_indicator measurableSet_Ioo]
          simp [abs_mul, abs_of_nonneg h3, h3]
        · simp
      rw [e, integrable_indicator_iff measurableSet_Ioo]
      exact hw.abs
  refine hW.mono' hF ?_
  filter_upwards [ae_restrict_mem measurableSet_tri] with p hp using h p hp

/-- The weight of the endpoints. -/
def ends (a : ℝ) : ℝ := (√(a * (1 - a)))⁻¹

theorem integrableOn_ends : IntegrableOn ends (Ioo 0 1) := by
  have i1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have i2 : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h.symm
  refine (i1.add i2).mono' (Measurable.aestronglyMeasurable (by unfold ends; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
  have h0 := ha.1
  have h1 : 0 < 1 - a := by linarith [ha.2]
  have s0 := Real.sqrt_pos.2 h0
  have s1 := Real.sqrt_pos.2 h1
  have e0 := Real.sq_sqrt h0.le
  have e1 := Real.sq_sqrt h1.le
  have l0 : √a ≤ 1 := Real.sqrt_le_one.2 ha.2.le
  have l1 : √(1 - a) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have p0 : a ^ (-(1 / 2) : ℝ) = (√a)⁻¹ := by
    rw [Real.rpow_neg h0.le, Real.sqrt_eq_rpow]
  have p1 : (1 - a) ^ (-(1 / 2) : ℝ) = (√(1 - a))⁻¹ := by
    rw [Real.rpow_neg h1.le, Real.sqrt_eq_rpow]
  have : 0 ≤ ends a := by unfold ends; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg this]
  simp only [Pi.add_apply]
  rw [p0, p1, ends, Real.sqrt_mul h0.le, inv_add_inv s0.ne' s1.ne', inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

end

end QED.FourLoop.DressedLoop.Bridge

end
