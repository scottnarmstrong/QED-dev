/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Power counting in photon coordinates

Each Pauli–Villars photon contributes four powers of decay in its own coordinate.
A single additional power in the norm of the whole loop configuration can be shared evenly
among the photon coordinates to make the spatial majorant integrable.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace QED.ChainProof.SetELink

/-- Sharing a single extra power among the photon coordinates makes their critical
four-dimensional factors jointly integrable. -/
theorem integrable_setE_photonPowerCount {L d : ℕ} (hL : 0 < L) (hd : d ≤ 4) :
    Integrable (fun x : Fin L → Fin d → ℝ =>
      (∏ i, ((1 + ‖x i‖) ^ (4 : ℕ))⁻¹) * (1 + ‖x‖)⁻¹) := by
  let δ : ℝ := (L : ℝ)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by exact_mod_cast hL)
  have he : (d : ℝ) < 4 + δ := by
    have hd' : (d : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  have hbase : Integrable (fun y : Fin d → ℝ => (1 + ‖y‖) ^ (-(4 + δ))) := by
    apply integrable_one_add_norm
    simpa [Module.finrank_pi_fintype] using he
  have hprod : Integrable (fun x : Fin L → Fin d → ℝ =>
      ∏ i, (1 + ‖x i‖) ^ (-(4 + δ))) :=
    Integrable.fintype_prod (fun _ => hbase)
  refine hprod.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hp (i : Fin L) : 0 < 1 + ‖x i‖ := by positivity
  have hscale : (∏ i, (1 + ‖x i‖) ^ δ) ≤ 1 + ‖x‖ := by
    calc
      _ ≤ ∏ _i : Fin L, (1 + ‖x‖) ^ δ := by
        exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hp i).le _) (fun i _ =>
          Real.rpow_le_rpow (hp i).le (add_le_add_right (norm_le_pi_norm x i) 1) hδ.le)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_mul_natCast (by positivity)]
        rw [show δ * (L : ℝ) = 1 from inv_mul_cancel₀ (by exact_mod_cast hL.ne'), Real.rpow_one]
  rw [Real.norm_of_nonneg (by positivity)]
  have heq (i : Fin L) : (1 + ‖x i‖) ^ (-(4 + δ)) =
      ((1 + ‖x i‖) ^ (4 : ℕ))⁻¹ * ((1 + ‖x i‖) ^ δ)⁻¹ := by
    rw [Real.rpow_neg (hp i).le, Real.rpow_add (hp i), Real.rpow_ofNat, mul_inv]
  simp only [heq, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hscale) (by positivity)

/-- Integrability is preserved by an invertible linear change of loop coordinates. -/
theorem setE_integrable_linear_comp {L d : ℕ} (e : (Fin L → Fin d → ℝ) ≃ₗ[ℝ]
    (Fin L → Fin d → ℝ)) {f : (Fin L → Fin d → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (fun x => f (e x)) := by
  let ν : Measure (Fin L → Fin d → ℝ) := volume
  have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hmap : Measure.map e ν = ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| • ν :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar ν hdet
  have hg : Integrable f (Measure.map e ν) := hmap ▸ hf.smul_measure ENNReal.ofReal_ne_top
  exact hg.comp_measurable hm

end QED.ChainProof.SetELink

end
