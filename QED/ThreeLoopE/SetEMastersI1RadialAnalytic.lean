/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RadialWord
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Analytic continuation of normalized radial words

A local complex primitive of each word derivative agrees with the real
iterated integral up to its value at the center. This lets a word
primitive proved correct on a bounded subinterval extend along the
whole real ray free of poles.
-/

public section

open Set Metric Polynomial Filter Topology

namespace QED.ThreeLoopE

private theorem i1RadialHyperlog_complex {l u b x : ℝ} (hb : b ∈ Ioo l u)
    (hx : x ∈ Ioo l u) (w : List ℝ) (hw : ∀ a ∈ w, a ∉ Ioo l u) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ Ioo l u ∧ ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball (x : ℂ) r) ∧
        ∀ y ∈ ball x r, F (y : ℂ) = (i1RadialHyperlog b w y : ℂ) := by
  induction w with
  | nil =>
    obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
    exact ⟨r,hr,hR,fun _ => 1,differentiableOn_const _,by simp [i1RadialHyperlog]⟩
  | cons a w ih =>
    obtain ⟨r, hr, hR,F,hF,hFe⟩ := ih (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    have ha := hw a (List.mem_cons_self ..)
    have hc : ∀ z ∈ ball (x : ℂ) r, z - (a : ℂ) ≠ 0 := by
      intro z hz h
      rw [sub_eq_zero.mp h, Metric.mem_ball, Complex.isometry_ofReal.dist_eq] at hz
      exact ha (hR hz)
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z-(a:ℂ))⁻¹ * F z) (ball (x : ℂ) r) :=
      ((differentiableOn_id.sub_const _).inv hc).mul hF
    obtain ⟨G,hG0,hG⟩ := hdiff.isExactOn_ball.with_val_at (x : ℂ)
      (i1RadialHyperlog b (a::w) x : ℂ)
    refine ⟨r,hr,hR,G,fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,?_⟩
    have H₁ (y : ℝ) (hy : y ∈ ball x r) :
        HasDerivAt (fun t : ℝ => G (t : ℂ))
          (↑((y-a)⁻¹*i1RadialHyperlog b w y) : ℂ) y := by
      have hy' : (y : ℂ) ∈ ball (x : ℂ) r := by
        simpa only [Metric.mem_ball, Complex.isometry_ofReal.dist_eq] using hy
      simpa only [hFe y hy, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
        using (hG (y : ℂ) hy').comp_ofReal
    have H₂ (y : ℝ) (hy : y ∈ ball x r) :
        HasDerivAt (fun t : ℝ => (i1RadialHyperlog b (a::w) t : ℂ))
          (↑((y-a)⁻¹*i1RadialHyperlog b w y) : ℂ) y :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
        (hasDerivAt_i1RadialHyperlog hb (hR hy) w hw)
    exact isOpen_ball.eqOn_of_deriv_eq (convex_ball x r).isPreconnected
      (fun y hy => (H₁ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (H₂ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (H₁ y hy).deriv.trans (H₂ y hy).deriv.symm) (mem_ball_self hr) hG0

/-- On a pole-free interval the normalized iterated integral is real analytic. -/
theorem analyticAt_i1RadialHyperlog {l u b x : ℝ} (hb : b ∈ Ioo l u) (hx : x ∈ Ioo l u)
    (w : List ℝ) (hw : ∀ a ∈ w, a ∉ Ioo l u) :
    AnalyticAt ℝ (i1RadialHyperlog b w) x := by
  obtain ⟨r,hr,_,F,hF,hFe⟩ := i1RadialHyperlog_complex hb hx w hw
  have H := hF.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have A : AnalyticAt ℝ (fun y : ℝ => (F (y : ℂ)).re) x :=
    ((Complex.reCLM.analyticAt (F (x : ℂ))).comp (H.restrictScalars (𝕜 := ℝ))).comp
      (Complex.ofRealCLM.analyticAt x)
  refine A.congr ?_
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact congrArg Complex.re (hFe y hy)

/-- A finite rational word sum is analytic away from its letters and poles. -/
theorem analyticAt_i1RadialWordSum (S : Finset ℝ) {l u b x : ℝ} (hb : b ∈ Ioo l u)
    (hx : x ∈ Ioo l u) (hs : ∀ a ∈ S, a ∉ Ioo l u) (W : List I1RadialWord)
    (hW : ∀ w ∈ W, ∀ a ∈ w.letters, a ∈ S) :
    AnalyticAt ℝ (i1RadialWordSum S b W) x := by
  induction W with
  | nil => exact analyticAt_const
  | cons w W ih =>
    have hp : AnalyticAt ℝ (fun t : ℝ => ∏ a ∈ S, (t-a)^w.order a) x := by fun_prop
    have hn : (∏ a ∈ S, (x-a)^w.order a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha =>
        pow_ne_zero _ (sub_ne_zero.mpr (ne_of_mem_of_not_mem hx (hs a ha)))
    have hw := analyticAt_i1RadialHyperlog hb hx w.letters fun a ha =>
      hs a (hW w (List.mem_cons_self ..) a ha)
    have he := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) w.numerator) x (mem_univ x)
    have H := ((he.div hp hn).mul hw).add
      (ih fun v hv => hW v (List.mem_cons_of_mem _ hv))
    exact H.congr (Eventually.of_forall fun t => (i1RadialWordSum_cons S b t w W).symm)

end QED.ThreeLoopE
