/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Signed tails after subtracting their common endpoint
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

theorem tail_meas (h : Ready T R) : Measurable (photonTail R) := by
  have hf : StronglyMeasurable (fun u : ℝ × ℝ => R (u.1 + u.2)) :=
    (h.meas.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem zero_int (h : Ready T R) : IntegrableOn R (Ioi 0) := by
  simpa only [zero_add] using shift h (show 0 ≤ (0:ℝ) by norm_num)

theorem tail_abs (h : Ready T R) (ha : 0 ≤ a) :
    |photonTail R a| ≤ ∫ x in Ioi (0:ℝ), ‖R x‖ := by
  rw [photonTail_eq_Ioi,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set (zero_int h).norm (ae_of_all _ fun _ => norm_nonneg _)
      (Ioi_subset_Ioi ha).eventuallyLE)

theorem centered (h : Ready T R) (ha : 0 ≤ a) :
    |photonTail R a - photonTail R 0| ≤ √a/√T := by
  have ht := h.pos
  rw [abs_sub_comm, photonTail_eq_Ioi, photonTail_eq_Ioi,
    intervalIntegral.integral_Ioi_sub_Ioi (zero_int h) ha,
    intervalIntegral.integral_of_le ha, ← Real.norm_eq_abs]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1/2:ℝ)) (by norm_num))
  refine (norm_integral_le_of_norm_le (hi.const_mul (1/(2*√T))) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs,Real.rpow_neg hz.1.le, ← Real.sqrt_eq_rpow]
    exact (geom h hz.1).trans_eq (by ring)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le ha,
    integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ))),
    show -(1/2:ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_zero]
  ring

theorem tail_weight (h : Ready T R) (ha : 0 ≤ a) {w : ℝ} :
    |w * (photonTail R a - photonTail R 0)| ≤ 2 * (|w| * √a) / √T := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (centered h ha) (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)) (sqrt_nonneg _)
end
end QED.ChainPilot.Centered
end
