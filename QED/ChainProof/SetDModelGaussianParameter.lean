/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelGaussianBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiating a Gaussian with a linear Schwinger parameter

A fixed contour makes the exponent affine in the parameter. The common
quadratic lower bound controls all derivatives required for polynomial
insertions.
-/

public section

open Complex Matrix MeasureTheory Filter
open scoped Topology

namespace QED.ChainProof.SetDModel

/-- Differentiate the Gaussian integral on a fixed contour in one parameter.
The exponent may vary across zero, provided its real part stays coercive. -/
theorem sdModel_hasDerivAt_gaussianParameter {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (C : ℝ)
    (P Q D : (ι → ℝ) → ℂ) (hP : Measurable P) (hQ : Measurable Q) (hD : Measurable D)
    (hpd : ∀ x, ‖P x‖ ≤ M * (max 1 ‖x‖) ^ d)
    (hdd : ∀ x, ‖P x * D x‖ ≤ M * (max 1 ‖x‖) ^ d)
    {t₀ : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t₀)
    (hco : ∀ t ∈ S, ∀ x, x ⬝ᵥ A *ᵥ x - C ≤ (Q x + (t : ℂ) * D x).re) :
    HasDerivAt (fun t : ℝ => ∫ x, P x * exp (-(Q x + (t : ℂ) * D x)))
      (∫ x, (-(P x * D x)) * exp (-(Q x + (t₀ : ℂ) * D x))) t₀ := by
  let F (t : ℝ) (x : ι → ℝ) := P x * exp (-(Q x + (t : ℂ) * D x))
  let G (t : ℝ) (x : ι → ℝ) := (-(P x * D x)) * exp (-(Q x + (t : ℂ) * D x))
  have hqt (t : ℝ) : Measurable (fun x => Q x + (t : ℂ) * D x) :=
    hQ.add (measurable_const.mul hD)
  have he (t : ℝ) : Measurable (fun x => exp (-(Q x + (t : ℂ) * D x))) :=
    continuous_exp.measurable.comp (hqt t).neg
  have hf (t : ℝ) : Measurable (F t) := hP.mul (he t)
  have hg (t : ℝ) : Measurable (G t) := (hP.mul hD).neg.mul (he t)
  obtain ⟨B, hB, hbound⟩ := sdModel_gaussian_growth_majorant hA d hM C
  have h₀ : Integrable (F t₀) := by
    refine hB.mono' (hf t₀).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    exact hbound x _ _ (hpd x) (hco t₀ (mem_of_mem_nhds hS) x)
  have hderiv (x : ι → ℝ) (t : ℝ) : HasDerivAt (fun u => F u x) (G t x) t := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t :=
      (hasDerivAt_id t).ofReal_comp
    have h := hc.mul_const (D x)
    have h' := (h.const_add (Q x)).neg.cexp.const_mul (P x)
    convert h' using 1
    simp [G]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) h₀
    (hg t₀).aestronglyMeasurable
    (Eventually.of_forall fun x t ht =>
      hbound x _ _ (by simpa only [norm_neg] using hdd x) (hco t ht x))
    hB (Eventually.of_forall fun x t _ => hderiv x t)).2

end QED.ChainProof.SetDModel
