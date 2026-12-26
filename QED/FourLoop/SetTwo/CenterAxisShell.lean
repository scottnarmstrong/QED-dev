/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegDispShellKer.lean,
SetCRegBndShell.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisTail
public import QED.FourLoop.SetOne.CubicShell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicShell
import Mathlib.Tactic.FinCases

/-!
# Center both on-shell subtractions for the signed propagator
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

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open Cubic (intervalIntegrable_shellMajorant integral_shellMajorant)

private theorem centeredTail_shell_le (h : Ready T ψ) (hx : x ∈ Icc 0 1) :
    ‖photonTail ψ 0 - photonTail ψ (shellArg 1 x)‖ ≤
      (2 / Real.sqrt T) * (1 - x) ^ (-(1 / 2) : ℝ) := by
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (centered h (shellArg_nonneg 1 hx)).trans ?_
  simp only [shellArg,photonVar,one_pow,one_mul]
  have hn := sub_nonneg.mpr hx.2
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx.1, Real.rpow_neg hn, ← Real.sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (show x ≤ 2 by linarith only [hx.2]) (sqrt_nonneg _)) (sqrt_nonneg _)).trans_eq ?_
  ring

private theorem intervalIntegrable_tail_shell (h : Ready T ψ) :
    IntervalIntegrable (fun x => photonTail ψ (shellArg 1 x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := ∫ x in Ioi (0:ℝ), ‖ψ x‖)
    (by simp) ((tail_meas h).comp (measurable_shellArg 1)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact tail_abs h (shellArg_nonneg 1 (Ioc_subset_Icc_self hx))

/-- The centered shell value obeys the dispersion majorant uniformly in both regulators. -/
theorem norm_seShellVal_sub_tail_le (hrd : Ready T ψ) :
    ‖seShellVal ψ 1 -
      (3 / 2) * photonTail ψ 0‖ ≤ 8 / Real.sqrt T := by
  let R := ψ
  let q := photonTail R 0
  let f : ℝ → ℝ := fun x => photonTail R (shellArg 1 x)
  have hf : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_tail_shell hrd
  have hw : Continuous fun x : ℝ => 1 + x := continuous_const.add continuous_id
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hq : (∫ x in (0 : ℝ)..1, (1 + x) * q) = (3 / 2) * q := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
      intervalIntegrable_const hi, intervalIntegral.integral_const,
      integral_id]
    norm_num
  change ‖(∫ x in (0 : ℝ)..1, (1 + x) * f x) - (3 / 2) * q‖ ≤ _
  have hfw : IntervalIntegrable (fun x => (1 + x) * f x) volume 0 1 :=
    hf.continuousOn_mul hw.continuousOn
  have hqw : IntervalIntegrable (fun x => (1 + x) * q) volume 0 1 :=
    (hw.mul continuous_const).intervalIntegrable 0 1
  rw [← hq, ← intervalIntegral.integral_sub hfw hqw]
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (4 / Real.sqrt T) * (1 - x) ^ (-(1 / 2) : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun x hx => ?_) (intervalIntegrable_shellMajorant.const_mul _)
      have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
      rw [← mul_sub, norm_mul, norm_sub_rev, Real.norm_of_nonneg (by linarith only [hx'.1])]
      refine (mul_le_mul (show 1 + x ≤ 2 by linarith only [hx'.2])
        (centeredTail_shell_le hrd hx') (norm_nonneg _) zero_le_two).trans ?_
      exact le_of_eq (by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_shellMajorant]; ring

/-- The centered shell slope obeys the dispersion majorant uniformly in both regulators. -/
theorem norm_seShellSlope_add_tail_le (hrd : Ready T ψ) (hT : 1 ≤ T) :
    ‖seShellSlope ψ 1 +
      (1 / 2) * photonTail ψ 0‖ ≤ 8 / Real.sqrt T := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  let R := ψ
  let q := photonTail R 0
  let f : ℝ → ℝ := fun x => photonTail R (shellArg 1 x)
  let g : ℝ → ℝ := fun x => 2 * 1 ^ 2 * x * (1 + x) * R (shellArg 1 x)
  have pointwise {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖g x‖ ≤ 4 / T := by
    have hr := flat hrd (shellArg_nonneg 1 hx)
    have hx2 : x * (1 + x) ≤ 1 * 2 :=
      mul_le_mul hx.2 (by linarith only [hx.2]) (by linarith only [hx.1]) zero_le_one
    have hx0 := hx.1
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1:ℝ)^2 * x * (1+x))]
    exact (mul_le_mul (show 2 * (1:ℝ)^2 * x * (1+x) ≤ 4 by nlinarith only [hx2]) hr (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)
  have hg : IntervalIntegrable g volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := 4 / T) (by simp) ?_ ?_
    · have hR : Measurable fun x => R (shellArg 1 x) :=
        hrd.meas.comp (measurable_shellArg 1)
      have hg₁ : Measurable fun x : ℝ => 2 * 1 ^ 2 * x * (1 + x) := by fun_prop
      exact (hg₁.mul hR).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
      exact pointwise (Ioc_subset_Icc_self hx)
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_tail_shell hrd
  have hw : Continuous fun x : ℝ => 1 - x := continuous_const.sub continuous_id
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hq : (∫ x in (0 : ℝ)..1, (1 - x) * q) = (1 / 2) * q := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const hi, intervalIntegral.integral_const,
      integral_id]
    norm_num
  change ‖(∫ x in (0 : ℝ)..1, g x - (1 - x) * f x) + (1 / 2) * q‖ ≤ _
  have hfw : IntervalIntegrable (fun x => (1 - x) * f x) volume 0 1 :=
    hf.continuousOn_mul hw.continuousOn
  have hqw : IntervalIntegrable (fun x => (1 - x) * q) volume 0 1 :=
    (hw.mul continuous_const).intervalIntegrable 0 1
  rw [← hq, ← intervalIntegral.integral_add (hg.sub hfw) hqw]
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, 4 / T + (2 / Real.sqrt T) * (1 - x) ^ (-(1 / 2) : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun x hx => ?_)
        (intervalIntegrable_const.add (intervalIntegrable_shellMajorant.const_mul _))
      have hx' : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
      have he : g x - (1 - x) * f x + (1 - x) * q = g x + (1 - x) * (q - f x) := by ring
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact pointwise hx'
      · rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hx'.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hx'.1]) |>.trans
          (centeredTail_shell_le hrd hx')
    _ = 4 / T + 4 / Real.sqrt T := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (intervalIntegrable_shellMajorant.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_shellMajorant]
      simp only [sub_zero, one_smul]
      ring
    _ ≤ _ := by
      have hs := Real.sqrt_pos.2 ht
      have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
      have hsT : Real.sqrt T ≤ T := by nlinarith only [Real.sq_sqrt ht.le, hs1]
      calc
        _ ≤ 4 / Real.sqrt T + 4 / Real.sqrt T :=
          add_le_add (div_le_div_of_nonneg_left (by norm_num) hs hsT) le_rfl
        _ = _ := by ring
end
end QED.ChainPilot.Centered
end
