/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7DerivativeCoV

/-!
# The derivative of the dotted I7 as an iterated integral

The first bubble moment is absolutely integrable on its three-dimensional domain, because both
signs of its last fiber have finite integrals. The parameter `b` can then be put outside.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace QED.ThreeLoopE

/-- The signed fiber density is measurable along measurable coordinates. -/
theorem i7d1_measurable_fiber {α : Type*} [MeasurableSpace α] {b s u w : α → ℝ}
    (hb : Measurable b) (hs : Measurable s) (hu : Measurable u) (hw : Measurable w) :
    Measurable fun x => i7FirstFiber (b x) (s x) (u x) (w x) :=
  measurable_i7FirstFiber.comp (g := fun x : I7PhotonCoords =>
    i7FirstFiber x.1 x.2.1 x.2.2.1 x.2.2.2) (f := fun x => (b x, s x, u x, w x))
    (hb.prodMk (hs.prodMk (hu.prodMk hw)))

private noncomputable def i7d1Lower (c : ℝ) (x : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ w in Ioo 0 x.2.1, ENNReal.ofReal (c * i7FirstFiber x.1 x.2.1 x.2.2 w)

private theorem i7d1_measurable_lower (c : ℝ) : Measurable (i7d1Lower c) := by
  have hS : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ | 0 < p.2 ∧ p.2 < p.1.2.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  have hf : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (c * i7FirstFiber p.1.1 p.1.2.1 p.1.2.2 p.2)) :=
    ENNReal.measurable_ofReal.comp ((i7d1_measurable_fiber (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).const_mul c)
  convert (hf.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
  funext x
  rw [i7d1Lower, ← lintegral_indicator measurableSet_Ioo]
  rfl

private theorem i7d1_lower_finite (c : ℝ) : (∫⁻ x in i7FirstDom, i7d1Lower c x) ≠ ∞ := by
  have h : (∫⁻ x in i7FirstDom, i7d1Lower c x) =
      ∫⁻ x in i7PhotonDom, ENNReal.ofReal (c * i7PhotonMoment 1 x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    rw [i7FirstFiber_transport]
    unfold i7FirstDom
    rw [Measure.volume_eq_prod, setLIntegral_prod _ (i7d1_measurable_lower c).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
    have hm : Measurable (fun z : ℝ × ℝ => i7d1Lower c (b, z)) :=
      (i7d1_measurable_lower c).comp (by fun_prop)
    rw [Measure.volume_eq_prod]
    exact setLIntegral_prod _ hm.aemeasurable
  rw [h]
  have hi := (integrableOn_i7_moment_photon (by decide : 1 ≤ 1)).const_mul c
  exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.hasFiniteIntegral).ne

/-- At almost every `b` both signs of the four-dimensional density have finite fibers. -/
theorem i7d1_fiber_finite (c : ℝ) : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1),
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioo 0 s,
      ENNReal.ofReal (c * i7FirstFiber b s u w)) ≠ ∞ := by
  have hm : Measurable fun b : ℝ =>
      ∫⁻ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), i7d1Lower c (b, z) :=
    (i7d1_measurable_lower c).lintegral_prod_right'
  have hf := i7d1_lower_finite c
  unfold i7FirstDom at hf
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (i7d1_measurable_lower c).aemeasurable] at hf
  filter_upwards [ae_lt_top hm hf] with b hb
  have hz : Measurable (fun z : ℝ × ℝ => i7d1Lower c (b, z)) :=
    (i7d1_measurable_lower c).comp (by fun_prop)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hz.aemeasurable] at hb
  exact hb.ne

private theorem i7d1_measurable_moment :
    Measurable (fun x : ℝ × ℝ × ℝ => i7BubbleFirstMoment x.1 x.2.1 x.2.2) := by
  have hL : Measurable QED.Polylog.Li₂ := by
    unfold QED.Polylog.Li₂
    exact Measurable.tsum fun _ => by fun_prop
  unfold i7BubbleFirstMoment i7BubbleJ
  fun_prop

private theorem i7d1_enorm_moment_le {x : ℝ × ℝ × ℝ} (hx : x ∈ i7FirstDom) :
    ‖i7BubbleFirstMoment x.1 x.2.1 x.2.2‖ₑ ≤ i7d1Lower 1 x + i7d1Lower (-1) x := by
  rcases hx with ⟨hb, hs, hu⟩
  rw [← (integral_i7BubbleFirstMoment hb.1 hs hu).2]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm : Measurable (fun w => ENNReal.ofReal (1 * i7FirstFiber x.1 x.2.1 x.2.2 w)) :=
    ENNReal.measurable_ofReal.comp ((i7d1_measurable_fiber measurable_const measurable_const
      measurable_const measurable_id).const_mul 1)
  rw [i7d1Lower, i7d1Lower, ← lintegral_add_left hm]
  refine lintegral_mono fun w => ?_
  change ‖i7FirstFiber x.1 x.2.1 x.2.2 w‖ₑ ≤ _
  rw [Real.enorm_eq_ofReal_abs, one_mul, neg_one_mul]
  rcases le_total 0 (i7FirstFiber x.1 x.2.1 x.2.2 w) with h | h
  · rw [abs_of_nonneg h]
    exact le_self_add
  · rw [abs_of_nonpos h]
    exact le_add_self

/-- The first bubble moment is absolutely integrable. -/
theorem i7d1_integrable_moment :
    IntegrableOn (fun x : ℝ × ℝ × ℝ => i7BubbleFirstMoment x.1 x.2.1 x.2.2) i7FirstDom := by
  have hD : MeasurableSet i7FirstDom :=
    measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi)
  refine ⟨i7d1_measurable_moment.aestronglyMeasurable, ?_⟩
  refine (setLIntegral_mono' hD fun x hx => i7d1_enorm_moment_le hx).trans_lt ?_
  rw [lintegral_add_left (i7d1_measurable_lower 1)]
  exact ENNReal.add_lt_top.2 ⟨(i7d1_lower_finite 1).lt_top, (i7d1_lower_finite (-1)).lt_top⟩

/-- The fiber of the derivative integral at fixed `b`. -/
@[expose] noncomputable def i7d1FiberIntegral (b : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), i7BubbleFirstMoment b s u

/-- The derivative is the integral of its fibers over `0 < b < 1`. -/
theorem i7d1_deriv_eq_fiber :
    deriv setEI7F 0 = ((∫ b in Ioo (0 : ℝ) 1, i7d1FiberIntegral b : ℝ) : ℂ) := by
  rw [deriv_setEI7F_at_zero_eq_bubble]
  congr 1
  have hi := i7d1_integrable_moment
  unfold i7FirstDom at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with b hb
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hb
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hb]
  rfl

end QED.ThreeLoopE
