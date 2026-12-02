/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration of a directional derivative whose primitive decays on each line. -/

public section

open Filter MeasureTheory Measure Module
open scoped Topology

namespace QED.Integration.LoopWick

/-- An absolutely integrable line derivative has zero integral if its primitive
tends to zero in both directions along every line parallel to the derivative. -/
theorem integral_eq_zero_of_line_decay_loopWick {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {F G : E → ℂ} {v : E}
    (hG : Integrable G μ)
    (hderiv : ∀ (x : E) (t : ℝ), HasDerivAt (fun u : ℝ => F (x + u • v)) (G (x + t • v)) t)
    (hbot : ∀ x : E, Tendsto (fun u : ℝ => F (x + u • v)) atBot (𝓝 0))
    (htop : ∀ x : E, Tendsto (fun u : ℝ => F (x + u • v)) atTop (𝓝 0)) :
    ∫ x, G x ∂μ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hzero (x : E) : G x = 0 := by
      have h := hderiv x 0
      simp only [smul_zero, add_zero] at h
      exact h.unique (hasDerivAt_const 0 (F x))
    simp [hzero]
  have : Nontrivial E := nontrivial_iff.mpr ⟨v, 0, hv⟩
  let E' := Fin (finrank ℝ E - 1) → ℝ
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] (E' × ℝ), L v = (0, 1) := by
    have hdim : finrank ℝ (E' × ℝ) = finrank ℝ E := by
      simpa [E'] using Nat.sub_add_cancel (finrank_pos (R := ℝ) (M := E))
    let L₀ : E ≃L[ℝ] (E' × ℝ) := ContinuousLinearEquiv.ofFinrankEq hdim.symm
    obtain ⟨M, hM⟩ : ∃ M : (E' × ℝ) ≃L[ℝ] (E' × ℝ), M (L₀ v) = (0, 1) := by
      apply SeparatingDual.exists_continuousLinearEquiv_apply_eq
      · simpa using hv
      · simp
    exact ⟨L₀.trans M, by simp [hM]⟩
  let ρ : Measure (E' × ℝ) := (volume : Measure E').prod volume
  let ν := Measure.map L μ
  have : IsAddHaarMeasure ν := L.isAddHaarMeasure_map μ
  have hν : ν = addHaarScalarFactor ν ρ • ρ := isAddLeftInvariant_eq_smul _ _
  have hρ : ρ = addHaarScalarFactor ρ ν • ν := isAddLeftInvariant_eq_smul _ _
  have hmap : Integrable (G ∘ L.symm) ν := by
    apply (L.toHomeomorph.measurableEmbedding.integrable_map_iff).2
    change Integrable (fun x => G (L.symm (L x))) μ
    simpa only [L.symm_apply_apply] using hG
  have hprod : Integrable (G ∘ L.symm) ρ := by
    rw [hρ]
    exact hmap.smul_measure_nnreal
  have hzero : ∫ z, (G ∘ L.symm) z ∂ρ = 0 := by
    rw [integral_prod _ hprod]
    apply integral_eq_zero_of_ae
    filter_upwards [hprod.prod_right_ae] with y hy
    have hline (t : ℝ) : L.symm (y, t) = L.symm (y, 0) + t • v := by
      have haux : (y, t) = ((y, 0) : E' × ℝ) + t • ((0, 1) : E' × ℝ) := by
        ext <;> simp
      nth_rw 1 [haux]
      rw [map_add, map_smul, ← hL, L.symm_apply_apply]
    have hs : (fun t : ℝ => (G ∘ L.symm) (y, t)) =
        (fun t : ℝ => G (L.symm (y, 0) + t • v)) :=
      funext fun t => congrArg G (hline t)
    change (∫ t, (G ∘ L.symm) (y, t)) = 0
    rw [hs] at hy ⊢
    simpa using integral_of_hasDerivAt_of_tendsto (hderiv (L.symm (y, 0))) hy
      (hbot (L.symm (y, 0))) (htop (L.symm (y, 0)))
  have h := L.toHomeomorph.measurableEmbedding.integral_map (μ := μ) (G ∘ L.symm)
  change (∫ z, (G ∘ L.symm) z ∂ν) = ∫ x, (G ∘ L.symm) (L x) ∂μ at h
  rw [hν, integral_smul_nnreal_measure, hzero, smul_zero] at h
  simpa only [Function.comp_apply, L.symm_apply_apply] using h.symm

end QED.Integration.LoopWick
