/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables for the logarithmic period

The signed integral and its absolute integrability are transported by the
same real change of variables in the four-dimensional projective chart.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

private abbrev i6ChartOrthant := {p : Fin 4 → ℝ | ∀ i, 0 < p i}

private noncomputable def i6OrderedOuterLog (p : Fin 4 → ℝ) : ℝ :=
  i6OuterLog (p 3) (p 0) (p 2) (p 1)

private def i6ChartPermutation : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 3).trans (Equiv.swap 0 2)

private theorem i6_ordered_outer :
    IntegrableOn i6OrderedOuterLog i6ChartOrthant ∧
      deriv setEI6F 0 = ((∫ p in i6ChartOrthant, i6OrderedOuterLog p : ℝ) : ℂ) := by
  let e₀ := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) i6ChartPermutation
  let e := e₀.symm
  have he := (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) i6ChartPermutation).symm e₀
  have happ (p : Fin 4 → ℝ) (i : Fin 4) : e p i = p (i6ChartPermutation i) := rfl
  have hs : e ⁻¹' i6ChartOrthant = i6ChartOrthant := by
    ext p
    change (∀ i, 0 < e p i) ↔ ∀ i, 0 < p i
    simp_rw [happ]
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := i6ChartPermutation.surjective i
      exact h j
    · intro h i
      exact h (i6ChartPermutation i)
  let G (p : Fin 4 → ℝ) := i6OuterLog (p 0) (p 2) (p 3) (p 1)
  have hG : G ∘ e = i6OrderedOuterLog := by
    funext p
    simp only [Function.comp_apply, G, i6OrderedOuterLog, happ]
    rfl
  constructor
  · have H := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (show IntegrableOn G i6ChartOrthant from integrableOn_i6_outer_log)
    rwa [hs, hG] at H
  · rw [deriv_setEI6F_zero_eq_outer]
    congr 1
    change (∫ p in i6ChartOrthant, G p) = _
    rw [← he.setIntegral_preimage_emb e.measurableEmbedding, hs, ← hG]
    rfl

private theorem i6_derivChart_integral_eq_and_integrable :
    IntegrableOn (fun p => i6DerivChartKernel (p 2) (p 0) (p 1) (p 3)) i6DerivDomain ∧
      deriv setEI6F 0 =
        ((∫ p in i6DerivDomain, i6DerivChartKernel (p 2) (p 0) (p 1) (p 3) : ℝ) : ℂ) := by
  classical
  have hd (p : Fin 4 → ℝ) (hp : p ∈ i6DerivDomain) := i6_derivChart_hasJacobian p hp
  let D (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    if hp : p ∈ i6DerivDomain then (hd p hp).choose else 0
  have hD (p : Fin 4 → ℝ) (hp : p ∈ i6DerivDomain) :=
    (hd p hp).choose_spec
  have hDeriv (p : Fin 4 → ℝ) (hp : p ∈ i6DerivDomain) :
      HasFDerivWithinAt i6DerivChart (D p) i6DerivDomain p := by
    simpa only [D, dite_eq_left hp] using (hD p hp).1
  have eq (p : Fin 4 → ℝ) (hp : p ∈ i6DerivDomain) :
      |(D p).toLinearMap.det| • i6OrderedOuterLog (i6DerivChart p) =
        i6DerivChartKernel (p 2) (p 0) (p 1) (p 3) := by
    have hdet : |(D p).toLinearMap.det| = i6DerivJac (p 2) (p 0) (p 1) (p 3) := by
      simpa only [D, dite_eq_left hp] using (hD p hp).2
    rw [hdet, smul_eq_mul]
    obtain ⟨hw, hq, hz⟩ := hp
    exact i6_derivChart_density_eq hw hq hz
  have him : i6DerivChart '' i6DerivDomain = i6ChartOrthant := i6_derivChart_bijOn.image_eq
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    i6_derivDomain_measurable hDeriv i6_derivChart_bijOn.injOn i6OrderedOuterLog).mp
    (by rw [him]; exact i6_ordered_outer.1)
  refine ⟨hi.congr_fun eq i6_derivDomain_measurable, ?_⟩
  rw [i6_ordered_outer.2]
  congr 1
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume
    i6_derivDomain_measurable hDeriv i6_derivChart_bijOn.injOn]
  exact setIntegral_congr_fun i6_derivDomain_measurable eq

/-- The signed kernel is absolutely integrable in the affine chart. -/
theorem integrableOn_i6DerivativeChart :
    IntegrableOn (fun p => i6DerivChartKernel (p 2) (p 0) (p 1) (p 3)) i6DerivDomain :=
  i6_derivChart_integral_eq_and_integrable.1

/-- The derivative as a single signed integral over the affine chart. -/
theorem deriv_setEI6F_zero_eq_chart :
    deriv setEI6F 0 =
      ((∫ p in i6DerivDomain, i6DerivChartKernel (p 2) (p 0) (p 1) (p 3) : ℝ) : ℂ) :=
  i6_derivChart_integral_eq_and_integrable.2

end QED.ThreeLoopE
