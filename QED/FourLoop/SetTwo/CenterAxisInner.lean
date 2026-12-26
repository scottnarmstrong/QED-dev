/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndLadderCenter.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisLeading
public import QED.FourLoop.SetTwo.CenterAxisRestore
public import QED.FourLoop.SetTwo.CenterAxisLocal
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicCenter
import Mathlib.Tactic.FinCases

/-!
# A uniform centered bound for the inner ladder and on-shell charge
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

open Cubic (integrableOn_of_abs_le_on_unit log_unit_integrals rpow_unit_integrals)

noncomputable def ladderInnerCenteredRemainder (ψ : ℝ → ℝ) (la Y x : ℝ) : ℝ :=
  (∫ z in Ioi (0 : ℝ), ladderInnerRadialRemainder ψ la Y x z) +
    Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
      ψ (shellArg 1 Y)

private theorem measurable_ladderInnerCenteredRemainder (hrd : Ready T ψ) (la : ℝ) :
    Measurable (Function.uncurry (ladderInnerCenteredRemainder ψ la)) := by
  have hR := hrd.meas
  have hD := measurable_deriv ψ
  have hRad : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ladderInnerRadialRemainder ψ la p.1.1 p.1.2 p.2) := by
    unfold ladderInnerRadialRemainder ladderInnerMass
    dsimp only
    fun_prop
  have hInt := hRad.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
  unfold Function.uncurry ladderInnerCenteredRemainder shellArg
    QED.TwoLoop.UnitVPLink.photonVar ladderInnerMass
  exact hInt.measurable.add (by fun_prop)

theorem abs_integral_ladderInnerCenteredRemainder_le {T : ℝ} (la : ℝ)
    (hrd : Ready T ψ) (hT : 1 ≤ T) :
    let f := ladderInnerCenteredRemainder ψ la
    IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) ∧
      |∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ (59 / 2) / √T := by
  intro f
  have hT₀ := zero_lt_one.trans_le hT
  have hS := Real.sqrt_pos.2 hT₀
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right hS.le h
         _ = T := Real.mul_self_sqrt hT₀.le
  let G := fun Y : ℝ => (17 / 2 + 6 * (1 - Y) ^ (-(1 / 2) : ℝ) +
    3 * (2 + -Real.log (1 - Y))) / √T
  have hF := measurable_ladderInnerCenteredRemainder hrd la
  have ⟨hlog, hlog', elog, elog'⟩ := log_unit_integrals
  have ⟨hpow, epow⟩ := rpow_unit_integrals
  have hinner (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      |∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ G Y := by
    let C := 17 / 2 + 6 * (1 - Y) ^ (-(1 / 2) : ℝ) + 3 * (1 + -Real.log (1 - Y))
    let B := fun x : ℝ => (C + 3 * (-Real.log x)) / √T
    have hC : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) := integrableOn_const (by simp)
    have hB : IntegrableOn B (Ioo 0 1) := (hC.add (hlog.const_mul 3)).div_const _
    have eB : (∫ x in Ioo (0 : ℝ) 1, B x) = G Y := by
      dsimp only [B, G, C]
      rw [integral_div, integral_add hC (hlog.const_mul 3), integral_const_mul, elog]
      simp
      dsimp only [C]
      ring_nf
    rw [← eB]
    refine (integrableOn_of_abs_le_on_unit hB (hF.comp measurable_prodMk_left) ?_).2
    intro x hx
    have h := (abs_integral_ladderInnerRadialRemainder_add_shell_le la hrd hY hx).2
    have hd : 0 < 1 - Y := sub_pos.mpr hY.2
    have hc : Y * (1 - Y) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hY.2.le hd.le).trans (by linarith only [hY.1])
    have hlogx : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    have hlogd : 0 ≤ -Real.log (1 - Y) :=
      neg_nonneg.mpr (Real.log_nonpos hd.le (by linarith only [hY.1]))
    let L := -Real.log x - Real.log (1 - Y)
    have hL : 0 ≤ L := add_nonneg hlogx hlogd
    have hCL : 1 + Y * (1 - Y) * L ≤ 1 + L := by
      linarith only [mul_le_mul_of_nonneg_right hc hL]
    refine h.trans ?_
    dsimp only [B, C]
    rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
    rw [show 6 / (√(1 - Y) * √T) = 6 * (√(1 - Y))⁻¹ / √T by ring]
    have hterm : 3 / T * (1 + Y * (1 - Y) * L) ≤ 3 / √T * (1 + L) :=
      (mul_le_mul_of_nonneg_left hCL (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hS hST)
          (by linarith only [hL]))
    dsimp only [L] at hterm
    calc
      _ ≤ 17 / (2 * √T) + 6 * (√(1 - Y))⁻¹ / √T + 3 / √T * (1 + L) :=
        add_le_add le_rfl hterm
      _ = _ := by dsimp only [L]; ring
  have hG₁ : IntegrableOn (fun Y : ℝ => 6 * (1 - Y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    hpow.const_mul 6
  have hG₂ : IntegrableOn (fun Y : ℝ => 2 + -Real.log (1 - Y)) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add hlog'
  have hG₃ : IntegrableOn (fun Y : ℝ => 17 / 2 + 6 * (1 - Y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add hG₁
  have hG : IntegrableOn G (Ioo 0 1) :=
    (hG₃.add (hG₂.const_mul 3)).div_const _
  have eG : (∫ Y in Ioo (0 : ℝ) 1, G Y) = (59 / 2) / √T := by
    dsimp only [G]
    rw [integral_div, integral_add hG₃ (hG₂.const_mul 3),
      integral_add (integrableOn_const (by simp)) hG₁,
      integral_const_mul, epow, integral_const_mul,
      integral_add (integrableOn_const (by simp)) hlog', elog']
    norm_num
  have hMeas := (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).measurable
  obtain ⟨hJ, hJ'⟩ := integrableOn_of_abs_le_on_unit hG hMeas hinner
  exact ⟨hJ, hJ'.trans_eq eG⟩

/-- The inner radial shell endpoint factors into the ordinary soft integral
and the dressed one-loop Pauli integral. -/
theorem integral_integral_ladderInnerShell (ψ : ℝ → ℝ) (la : ℝ) :
    (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
        ψ (shellArg 1 Y)) =
      outerSoftJ la * val ψ := by
  have e (Y x : ℝ) :
      Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
          ψ (shellArg 1 Y) =
        (Y ^ 2 * ψ (shellArg 1 Y)) *
          (x * (1 - x) ^ 3 / ladderInnerMass 1 la x) := by
    rw [div_div_eq_mul_div]
    ring
  simp_rw [e, intervalIntegral.integral_const_mul]
  rw [← outerSoftJ, intervalIntegral.integral_mul_const, mul_comm]
  rfl

theorem abs_ladderInner_centered_onShell_le {p q T : ℝ} (hrd : Ready T ψ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : 1 ≤ q) (hT : 1 ≤ T) :
    let R := ψ
    let E := fun la =>
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderInnerCenteredRemainder ψ la Y x
    let F := val ψ
    |ladderInnerLeading R p - ladderInnerLeading R q -
        (oneLoopF2 1 p - oneLoopF2 1 q) / 4 * photonTail R 0 +
      (E p - E q) +
      (ladderDeltaOne 1 p q - (outerSoftJ p - outerSoftJ q) + Real.log q / 2) * F| ≤
      67 / √T := by
  intro R E F
  have hT₀ := zero_lt_one.trans_le hT
  have hLead := abs_ladderInnerLeading_pv_sub_tail_le (mγ := p) (Λ := q) hrd
  have hRem : |E p - E q| ≤ 59 / √T := by
    calc
      _ ≤ |E p| + |E q| := abs_sub _ _
      _ ≤ (59 / 2) / √T + (59 / 2) / √T :=
        add_le_add (abs_integral_ladderInnerCenteredRemainder_le p hrd hT).2
          (abs_integral_ladderInnerCenteredRemainder_le q hrd hT).2
      _ = _ := by ring
  have hF₁ := val_bound hrd
  have hSq := Real.sqrt_pos.2 hT₀
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right hSq.le h
         _ = T := Real.mul_self_sqrt hT₀.le
  have hSoft : |(ladderDeltaOne 1 p q - (outerSoftJ p - outerSoftJ q) + Real.log q / 2) * F| ≤
      2 / √T := by
    rw [abs_mul]
    refine (mul_le_mul (abs_ladderDeltaOne_sub_outerSoftJ_add_log_le hp hp1 hq1)
      hF₁ (abs_nonneg F) (by norm_num)).trans ?_
    calc
      (7 / 2 : ℝ) * (1 / (3 * T)) = (7 / 6) / T := by ring
      _ ≤ (7 / 6) / √T := div_le_div_of_nonneg_left (by norm_num) hSq hST
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hSq.le
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hLead hRem)) hSoft).trans_eq ?_
  ring
end
end QED.ChainPilot.Centered
end
