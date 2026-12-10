/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ScaleIntegration
public import QED.ThreeLoopE.SetEMastersI1RadialLimits
import QED.ThreeLoopE.SetEMastersI1RadialAnalytic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Primitive limits for the physical radial integral

The same finite word primitive holds on the entire right ray by analytic
continuation. Absolute slice integrability then identifies the limit of
the paired differences with the physical radial integral.
-/

public section

open MeasureTheory Set Filter Topology

namespace QED.ThreeLoopE

private theorem i1Scale_rightInterval {t b x : ℝ} (hb : b ∈ Ioi t) (hx : x ∈ Ioi t) :
    ∃ u : ℝ, b ∈ Ioo t u ∧ x ∈ Ioo t u := by
  refine ⟨max b x + 1, ⟨hb, ?_⟩, ⟨hx, ?_⟩⟩
  · linarith [le_max_left b x]
  · linarith [le_max_right b x]

/-- A weight-three word primitive exists on a pole-free positive ray. -/
theorem exists_i1ScaleRadialPrimitive_Ioi {w : Fin 3 → ℝ} (hw : w ∈ i1RadialShapeBox)
    {t b : ℝ} (ht : 0 ≤ t) (hb : b ∈ Ioi t)
    (hD : ∀ s ∈ Ioi t, s ∉ i1ScaleRootSet (w 0) (w 1) (w 2)) :
    let S := i1ScaleRootSet (w 0) (w 1) (w 2)
    ∃ B : List I1RadialWord,
      (∀ a ∈ B, a.letters.length ≤ 3 ∧ ∀ r ∈ a.letters, r ∈ S) ∧
        ∀ x ∈ Ioi t, HasDerivAt (i1RadialWordSum S b B)
          (i1SquareRadialDensity (Fin.cons x w)) x := by
  let S := i1ScaleRootSet (w 0) (w 1) (w 2)
  let f (s : ℝ) := i1SquareRadialDensity (Fin.cons s w)
  have hB0 : b ∈ Ioo t (b+1) := ⟨hb, by linarith⟩
  obtain ⟨B,hB,hDer⟩ := exists_i1ScaleRadialPrimitive hw ht hB0
    (fun s hs => hD s hs.1)
  let P := i1RadialWordSum S b B
  have H (W : List I1RadialWord) (hW : ∀ a ∈ W, a.letters.length ≤ 3 ∧
      ∀ r ∈ a.letters, r ∈ S) : AnalyticOnNhd ℝ (i1RadialWordSum S b W) (Ioi t) := by
    intro x hx
    obtain ⟨u,hbu,hxu⟩ := i1Scale_rightInterval hb hx
    exact analyticAt_i1RadialWordSum S hbu hxu
      (fun r hr hru => hD r hru.1 hr) W (fun a ha => (hW a ha).2)
  have hP : AnalyticOnNhd ℝ P (Ioi t) := H B hB
  have hf : AnalyticOnNhd ℝ f (Ioi t) := by
    intro x hx
    obtain ⟨u,hbu,hxu⟩ := i1Scale_rightInterval hb hx
    obtain ⟨W,hW,hDW⟩ := exists_i1ScaleRadialPrimitive hw ht hbu (fun s hs => hD s hs.1)
    apply ((H W hW x hx).deriv).congr
    filter_upwards [isOpen_Ioo.mem_nhds hxu] with y hy
    exact (hDW y hy).deriv
  have he : EqOn (deriv P) f (Ioi t) := by
    have hdP : AnalyticOnNhd ℝ (deriv P) (Ioi t) := fun x hx => (hP x hx).deriv
    apply hdP.eqOn_of_preconnected_of_eventuallyEq hf (convex_Ioi t).isPreconnected hb
    filter_upwards [isOpen_Ioo.mem_nhds hB0] with x hx
    exact (hDer x hx).deriv
  refine ⟨B,hB,fun x hx => ?_⟩
  exact ((hP x hx).differentiableAt.hasDerivAt).congr_deriv (he hx)

/-- At almost every shape the difference of two word primitives gives the radial period. -/
theorem ae_i1RadialSlice_eq_wordLimits :
    ∀ᵐ w ∂volume.restrict i1RadialShapeBox,
      let S := i1ScaleRootSet (w 0) (w 1) (w 2)
      ∃ (t : ℝ) (A B : List I1RadialWord), 0 < t ∧
        (∀ s : ℝ, 0 < s → s ≠ t → s ∉ S) ∧
        (∀ a ∈ A, a.letters.length ≤ 3 ∧ ∀ r ∈ a.letters, r ∈ S) ∧
        (∀ b ∈ B, b.letters.length ≤ 3 ∧ ∀ r ∈ b.letters, r ∈ S) ∧
        let P := i1RadialWordSum S (t/2) A
        let Q := i1RadialWordSum S (t+1) B
        Tendsto (fun ε : ℝ => (P (t-ε)-P ε) + (Q ε⁻¹-Q (t+ε))) (𝓝[>] 0)
          (𝓝 (∫ s in Ioi (0 : ℝ), i1SquareRadialDensity (Fin.cons s w))) := by
  have hm : MeasurableSet i1RadialShapeBox := by
    change MeasurableSet {w : Fin 3 → ℝ | 0 < w 0 ∧ w 1^2 ≠ w 2^2 ∧ 0 < (1 : ℝ) ∧
      (w 0^2-w 2^2)/(w 1^2-w 2^2) ∈ Ioo (0 : ℝ) 1 ∧
      w 1 ∈ Ioo (-1 : ℝ) 1 ∧ w 2 ∈ Ioo (-1 : ℝ) 1}
    simp only [zero_lt_one, true_and]
    have hp (i : Fin 3) : Measurable (fun w : Fin 3 → ℝ => w i^2) :=
      (measurable_pi_apply i).pow_const 2
    have hn : MeasurableSet {w : Fin 3 → ℝ | w 1^2 ≠ w 2^2} :=
      (((hp 1).sub (hp 2)) (measurableSet_singleton (0 : ℝ)).compl).congr
        (by ext w; exact sub_ne_zero)
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (hn.inter
        ((((hp 0).sub (hp 2)).div ((hp 1).sub (hp 2))) measurableSet_Ioo |>.inter
          (((measurable_pi_apply 1) measurableSet_Ioo).inter
            ((measurable_pi_apply 2) measurableSet_Ioo))))
  filter_upwards [ae_integrableOn_i1RadialSlice, ae_restrict_mem hm] with w hw hw'
  obtain ⟨t,ht,ht'⟩ := exists_i1Scale_splitPoint hw'
  obtain ⟨A,hA,hP⟩ := exists_i1ScaleRadialPrimitive hw' (l := 0) (u := t) (b := t/2)
    (le_refl 0) ⟨by linarith, by linarith⟩ (fun s hs => (ht' s hs.1 hs.2.ne).1)
  obtain ⟨B,hB,hQ⟩ := exists_i1ScaleRadialPrimitive_Ioi hw' ht.le (b := t+1)
    (by change t < t+1; linarith) (fun s hs => (ht' s (ht.trans hs) (ne_of_gt hs)).1)
  refine ⟨t,A,B,ht,fun s hs hst => (ht' s hs hst).1,hA,hB,?_⟩
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hl := hε.eventually (gt_mem_nhds (show (0 : ℝ) < t/2 by linarith))
  have hr := tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (t+1))
  have hu := hε.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hc : Tendsto (fun _ : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 t) := tendsto_const_nhds
  apply tendsto_i1Radial_splitPrimitive ht hw hP hQ hε
    (by simpa using hc.sub hε) (by simpa using hc.add hε) tendsto_inv_nhdsGT_zero
  · filter_upwards [hεpos, hl] with ε hε' hl'
    have hε' : 0 < ε := hε'
    exact ⟨⟨hε', by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · filter_upwards [hεpos, hr, hu] with ε hε' hr' hu'
    have hε' : 0 < ε := hε'
    exact ⟨by linarith, by linarith⟩

end QED.ThreeLoopE
