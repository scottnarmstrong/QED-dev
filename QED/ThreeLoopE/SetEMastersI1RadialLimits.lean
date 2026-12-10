/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ShapePeriod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Endpoint limits of radial primitives

The radial density is absolutely integrable for almost every shape.
Primitive differences on the two open intervals may therefore be joined
by limits even when the individual logarithmic summands are singular.
-/

public section

open MeasureTheory Set Filter Topology

namespace QED.ThreeLoopE

private theorem i1RadialPrimitive_on_interval {f P : ℝ → ℝ} {a b l u : ℝ}
    (h : IntegrableOn f (Ioi (0 : ℝ))) (hl : 0 ≤ l) (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hP : ∀ x ∈ Ioo l u, HasDerivAt P (f x) x) :
    (∫ x in a..b, f x) = P b - P a := by
  have H := ordConnected_Ioo.uIcc_subset ha hb
  have hi : IntervalIntegrable f volume a b := by
    refine intervalIntegrable_iff.mpr (h.mono_set fun x hx => ?_)
    exact hl.trans_lt (H (uIoc_subset_uIcc hx)).1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hP x (H hx)) hi

/-- On each integrable radial slice the sum of primitive differences converges to the period. -/
theorem tendsto_i1Radial_splitPrimitive {ι : Type*} {L : Filter ι} [IsCountablyGenerated L]
    {f P Q : ℝ → ℝ} {a b c d : ι → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : IntegrableOn f (Ioi (0 : ℝ))) (hP : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt P (f x) x)
    (hQ : ∀ x ∈ Ioi t, HasDerivAt Q (f x) x)
    (ha : Tendsto a L (𝓝 0)) (hb : Tendsto b L (𝓝 t))
    (hc : Tendsto c L (𝓝 t)) (hd : Tendsto d L atTop)
    (h₁ : ∀ᶠ i in L, a i ∈ Ioo (0 : ℝ) t ∧ b i ∈ Ioo (0 : ℝ) t ∧ a i ≤ b i)
    (h₂ : ∀ᶠ i in L, t < c i ∧ c i ≤ d i) :
    Tendsto (fun i => (P (b i)-P (a i)) + (Q (d i)-Q (c i))) L
      (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have hleft := hf.mono_set (s := Ioc (0 : ℝ) t) Ioc_subset_Ioi_self
  have hright := hf.mono_set (Ioi_subset_Ioi ht.le)
  have heleft : Tendsto (fun i => ∫ x in a i..b i, f x) L
      (𝓝 (∫ x in Ioc (0 : ℝ) t, f x)) := by
    apply ((aecover_Ioc_of_Ioc (μ := volume) ha hb).integral_tendsto_of_countably_generated
      hleft).congr'
    filter_upwards [h₁] with i hi
    have hsub : Ioc (a i) (b i) ⊆ Ioc (0 : ℝ) t := Ioc_subset_Ioc hi.1.1.le hi.2.1.2.le
    rw [intervalIntegral.integral_of_le hi.2.2, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have heright : Tendsto (fun i => ∫ x in c i..d i, f x) L (𝓝 (∫ x in Ioi t, f x)) := by
    have hcover : AECover (volume.restrict (Ioi t)) L (fun i => Ioc (c i) (d i)) :=
      (aecover_Ioi_of_Ioi hc).inter (aecover_Iic hd)
    apply (hcover.integral_tendsto_of_countably_generated hright).congr'
    filter_upwards [h₂] with i hi
    have hsub : Ioc (c i) (d i) ⊆ Ioi t := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hi.1.le)
    rw [intervalIntegral.integral_of_le hi.2, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have hsplit : (∫ x in Ioc (0 : ℝ) t, f x) + (∫ x in Ioi t, f x) =
      ∫ x in Ioi (0 : ℝ), f x := by
    rw [← intervalIntegral.integral_of_le ht.le]
    exact intervalIntegral.integral_interval_add_Ioi hf hright
  rw [← hsplit]
  apply (heleft.add heright).congr'
  filter_upwards [h₁, h₂] with i hi hj
  rw [i1RadialPrimitive_on_interval hf le_rfl hi.1 hi.2.1 hP]
  have hcu : c i ∈ Ioo t (d i + 1) := ⟨hj.1, by linarith [hj.2]⟩
  have hdu : d i ∈ Ioo t (d i + 1) := ⟨hj.1.trans_le hj.2, by linarith⟩
  rw [i1RadialPrimitive_on_interval hf ht.le hcu hdu (fun x hx => hQ x hx.1)]

end QED.ThreeLoopE
