/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.HCNestedFubini
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Integration of the total derivative in the energy-first prescription -/

public section

open MeasureTheory Filter

namespace QED.ChainProof.SetDNest

open QED.TwoLoop

/-- An integrable coordinate derivative of an integrable function has zero integral. -/
theorem sd_integral_coordinate_deriv_zero {n : ℕ} (i : Fin (n + 1))
    (F G : (Fin (n + 1) → ℝ) → ℂ) (hF : Integrable F) (hG : Integrable G)
    (hD : ∀ (v : Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun t => F (i.insertNth t v)) (G (i.insertNth x v)) x) :
    ∫ w, G w = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ i
  have hpF := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hpG := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
  rw [← he.symm.integral_comp' (g := G)]
  refine (integral_prod_symm (G ∘ e.symm) hpG).trans ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpF.prod_left_ae, hpG.prod_left_ae] with v hvF hvG
  exact integral_eq_zero_of_hasDerivAt_of_integrable (hD v) hvG hvF

/-- Integrating the closed-loop energy derivative kills it in the first stage. -/
theorem sd_joint_energy_deriv_zero (F G : (Fin 3 → Fin 4 → ℝ) → ℂ)
    (hF : jointEnergyFirstIntegrable 3 F) (hG : jointEnergyFirstIntegrable 3 G)
    (hD : ∀ (s : Fin 3 → Fin 3 → ℝ) (v : Fin 2 → ℝ) (x : ℝ),
      HasDerivAt (fun t => F (fun j =>
        Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) t v j) (s j)))
        (G (fun j => Fin.cons (Fin.insertNth (α := fun _ => ℝ) (2 : Fin 3) x v j) (s j))) x) :
    jointEnergyFirstIntegral 3 G = 0 := by
  unfold jointEnergyFirstIntegral
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
  exact sd_integral_coordinate_deriv_zero 2 _ _ (hF.1 s) (hG.1 s) (hD s)

private theorem sd_integral_loop_spatial_deriv_zero (i : Fin 3)
    (F G : (Fin 3 → Fin 3 → ℝ) → ℂ) (hF : Integrable F) (hG : Integrable G)
    (hD : ∀ (s₀ s₁ : Fin 3 → ℝ) (v : Fin 2 → ℝ) (x : ℝ),
      HasDerivAt (fun t => F ![s₀, s₁, i.insertNth t v]) (G ![s₀, s₁, i.insertNth x v]) x) :
    ∫ s, G s = 0 := by
  have hpF := (QED.ChainProof.integrable_finThree_iff F).mp hF
  have hpG := (QED.ChainProof.integrable_finThree_iff G).mp hG
  rw [QED.ChainProof.integral_finThree]
  refine (integral_prod_symm _ hpG).trans ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpF.prod_left_ae, hpG.prod_left_ae] with p hpF' hpG'
  exact sd_integral_coordinate_deriv_zero i _ _ hpF' hpG' (hD p.1 p.2)

/-- After commuting a closed-loop spatial derivative with the first integration, its second
integration vanishes. -/
theorem sd_joint_spatial_deriv_zero (i : Fin 3) (F G : (Fin 3 → Fin 4 → ℝ) → ℂ)
    (hF : jointEnergyFirstIntegrable 3 F) (hG : jointEnergyFirstIntegrable 3 G)
    (hD : ∀ (s₀ s₁ : Fin 3 → ℝ) (v : Fin 2 → ℝ) (x : ℝ), HasDerivAt
      (fun t => ∫ u : Fin 3 → ℝ, F (fun j => Fin.cons (u j) (![s₀, s₁, i.insertNth t v] j)))
      (∫ u : Fin 3 → ℝ, G (fun j => Fin.cons (u j) (![s₀, s₁, i.insertNth x v] j))) x) :
    jointEnergyFirstIntegral 3 G = 0 := by
  exact sd_integral_loop_spatial_deriv_zero i _ _ hF.2 hG.2 hD

end QED.ChainProof.SetDNest

end
