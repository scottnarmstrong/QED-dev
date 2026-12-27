/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopValueB

/-!
# The order of integration for group IV(c)

An integral over all loop momenta of a graph, in units of a mass `m`, as an iterated integral: the
momentum `L` of the electron loop innermost, then the momentum `l` of the additional photon, then
the outer momenta `k₁`, `k₃`. The integrand is an arbitrary integrable function.

* `iterated_four`: graphs with an additional photon;
* `iterated_three`: graphs without it.
-/

@[expose] public section

open MeasureTheory
open QED.FourLoop.LoopB (fourOf threeOf preserving_fourOf preserving_threeOf integral_units)

namespace QED.FourLoop.OpenPhoton

/-- **The iterated integral with an additional photon.** -/
theorem iterated_four {m : ℝ} (hm : 0 < m) {F : (Fin 4 → Fin 4 → ℝ) → ℂ} (hF : Integrable F) :
    Integrable (fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        ∫ l : Fin 4 → ℝ, ∫ L : Fin 4 → ℝ, F (m • ![k.1, k.2 - k.1, L, l])) ∧
      ∫ ℓ, F ℓ = (m : ℂ) ^ 16 *
        ∫ k : (Fin 4 → ℝ) × (Fin 4 → ℝ), ∫ l : Fin 4 → ℝ, ∫ L : Fin 4 → ℝ,
          F (m • ![k.1, k.2 - k.1, L, l]) := by
  obtain ⟨h1, h2⟩ := integral_units preserving_fourOf hm hF
  have h3 : Integrable fun ℓ => F (m • ℓ) := hF.comp_smul hm.ne'
  have h4 : Integrable fun p => F (m • fourOf p) := (preserving_fourOf.integrable_comp h3.1).2 h3
  have e : (fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      ∫ x : (Fin 4 → ℝ) × (Fin 4 → ℝ), F (m • fourOf (k, x))) =ᵐ[volume]
      fun k => ∫ l : Fin 4 → ℝ, ∫ L : Fin 4 → ℝ,
          F (m • ![k.1, k.2 - k.1, L, l]) := by
    filter_upwards [h4.prod_right_ae] with k hk
    exact integral_prod_symm _ hk
  refine ⟨h1.congr e, h2.trans ?_⟩
  rw [integral_congr_ae e]

/-- **The iterated integral without an additional photon.** -/
theorem iterated_three {m : ℝ} (hm : 0 < m) {F : (Fin 3 → Fin 4 → ℝ) → ℂ} (hF : Integrable F) :
    Integrable (fun k : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        ∫ L : Fin 4 → ℝ, F (m • ![k.1, k.2 - k.1, L])) ∧
      ∫ ℓ, F ℓ = (m : ℂ) ^ 12 *
        ∫ k : (Fin 4 → ℝ) × (Fin 4 → ℝ), ∫ L : Fin 4 → ℝ, F (m • ![k.1, k.2 - k.1, L]) :=
  integral_units preserving_threeOf hm hF

end QED.FourLoop.OpenPhoton

end
