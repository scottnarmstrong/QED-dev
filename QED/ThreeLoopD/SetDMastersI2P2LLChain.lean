/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2Red
public import QED.ThreeLoopD.SetDMastersI2P2LChain
public import QED.ThreeLoopD.SetDMastersI2P2LXi

/-!
# The squared log-ratio moment after integration in ξ

Specializing the change of variables from `QED/ThreeLoopD/SetDMastersI2P2LChain.lean`
and integrating in ξ gives a pair of lower integrals with a common explicit
trilogarithmic weight on the unit square.
-/

public section

open Real Set MeasureTheory
open scoped ENNReal

namespace QED.ThreeLoopD

/-- The lower ξ-integral for the squared logarithm is the explicit trilogarithmic weight. -/
theorem i2P2Dg_log_sq {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    i2P2Dg (fun x => log x ^ 2) ((1 - t) ^ 2 / t) = ENNReal.ofReal (i2P2X t) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (i2P2Xi_lint ht)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] i2P2XiF ((1 - t) ^ 2 / t) :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun ξ hξ => by
      have := hξ.1
      have : 0 < 1 - ξ := sub_pos.mpr hξ.2
      unfold i2P2XiF
      positivity)
  have hv := i2P2Xi_value ht
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hv
  change (∫⁻ ξ in Ioo (0 : ℝ) 1, ENNReal.ofReal (i2P2XiF ((1 - t) ^ 2 / t) ξ)) =
    ENNReal.ofReal (i2P2X t)
  rw [← hv, ofReal_integral_eq_lintegral_ofReal hi hn]

/-- The square-domain lower integral after integrating out ξ. -/
@[expose] noncomputable def i2P2llLower (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (1 + s ^ 2) / (s * (1 - s ^ 2))) *
    (ENNReal.ofReal (i2P2X (s ^ 2)) * ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) *
      ENNReal.ofReal (f (((1 - s ^ 2) * z / (s * (1 - z ^ 2))) ^ 2)))

private theorem i2P2llLower_eq (f : ℝ → ℝ) :
    (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * (1 + s ^ 2) / (s * (1 - s ^ 2))) *
      (i2P2Dg (fun x => log x ^ 2) ((1 - s ^ 2) ^ 2 / s ^ 2) *
        ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * z) *
          ENNReal.ofReal (f (((1 - s ^ 2) * z / (s * (1 - z ^ 2))) ^ 2)))) =
      i2P2llLower f := by
  unfold i2P2llLower
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h : s ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨pow_pos hs.1 2, by nlinarith [hs.1, hs.2]⟩
  rw [i2P2Dg_log_sq h]

/-- Lower-integral reduction of the squared log-ratio moment with the ξ integral evaluated. -/
theorem i2P2ll_chain :
    (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2ll z)) + i2P2llLower i2P1Fhr =
      i2P2llLower i2P1Fgr := by
  have h := i2P2L_main (g := fun x => log x ^ 2) (by fun_prop)
  change (∫⁻ z in i2Dom, ENNReal.ofReal (i2P2ll z)) + _ = _ at h
  rw [i2P2llLower_eq, i2P2llLower_eq] at h
  exact h

end QED.ThreeLoopD
