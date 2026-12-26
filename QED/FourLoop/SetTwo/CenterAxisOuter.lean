/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndLadderFrame.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicLadOuter
import Mathlib.Tactic.FinCases

/-!
# Signed outer ladder remainder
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

open Cubic (ladderOuter_polynomial_le)

private theorem ladderOuterRemainder_pointwise {T Y x a : ℝ} (la : ℝ)
    (hrd : Ready T ψ)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (ha : Y * (1 - Y) < a) :
    |ladderOuterRemainder ψ la Y x a| ≤
      (17 * (Y * (1 - Y))) / (T * a ^ 2) + 8 / (T * (a * √a)) := by
  let R := ψ
  let c := Y * (1 - Y)
  let r := c / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) - 2 * c * (1 - x) ^ 2 / x
  let s := shellArg 1 x + ladderOuterShift la Y x / a
  let u := Y * x ^ 2 / (2 * a)
  let v := Y * x ^ 3 / (2 * (1 - x) * a ^ 2)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have ha' : 0 < a := hc.trans ha
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  have hr : 0 ≤ r := div_nonneg hc.le ha'.le
  have hr1 : r ≤ 1 := (div_le_one ha').2 ha.le
  have es : s = x * (a * x + Y ^ 2 + (1 - Y) * la ^ 2) / ((1 - x) * a) := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul,
      ladderOuterShift]
    field_simp [hx'.ne', ha'.ne']
    ring
  have hs : 0 < s := by
    rw [es]
    positivity [hY.1, hx.1, hx', sub_nonneg.mpr hY.2.le]
  have hT := hrd.pos
  have hR' : |R s| ≤ 1 / T := flat hrd hs.le
  have hu0 : 0 ≤ u := by unfold u; positivity [hY.1]
  have hu : u ≤ 1 / a := by
    have h := mul_le_mul hY.2.le (pow_le_one₀ hx.1.le hx.2.le (n := 2))
      (sq_nonneg x) zero_le_one
    unfold u
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [show Y * x ^ 2 ≤ 1 by simpa using h])
      ha'.le
  have hrB : |8 * r - 9 * r ^ 2| ≤ 17 * r := by
    have hr2 := mul_le_mul_of_nonneg_left hr1 hr
    exact abs_le.mpr ⟨by nlinarith only [hr, hr2], by nlinarith only [hr, sq_nonneg r]⟩
  have h₀ : |u * (8 * r - 9 * r ^ 2) * R s| ≤ 17 * c / (T * a ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu0]
    refine (mul_le_mul (mul_le_mul hu hrB (abs_nonneg _) (by positivity))
      hR' (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [r]
    ring
  have hD : s * |deriv R s| ≤ 3 / T := (hrd.flat s hs).2
  have hQ : x * |Q| ≤ 5 := ladderOuter_polynomial_le hY hx
  have hv0 : 0 ≤ v := by unfold v; positivity [hY.1, hx.1, hx']
  have hSqrt := Real.sqrt_pos.2 ha'
  have hSQ : √a * x * Y ≤ a * x + Y ^ 2 := by
    have hsq : 0 ≤ (√a * x - Y) ^ 2 := sq_nonneg _
    have e : (√a * x) ^ 2 = a * x ^ 2 := by rw [mul_pow, Real.sq_sqrt ha'.le]
    have hl := mul_le_mul_of_nonneg_left
      (show x ^ 2 ≤ x by rw [pow_two]; exact mul_le_of_le_one_right hx.1.le hx.2.le) ha'.le
    have hn : 0 ≤ √a * x * Y := by positivity [hY.1, hx.1]
    nlinarith only [hsq, e, hl, hn]
  have hv : v / s ≤ x / (2 * (a * √a)) := by
    let b := a * x + Y ^ 2 + (1 - Y) * la ^ 2
    have hb : 0 < b := by unfold b; positivity [hx.1, sub_nonneg.mpr hY.2.le]
    have hlow : √a * x * Y ≤ b := hSQ.trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hY.2.le) (sq_nonneg _)))
    rw [es]
    change v / (x * b / ((1 - x) * a)) ≤ _
    calc
      _ = (Y * x ^ 2) / (2 * a * b) := by
        unfold v
        field_simp [hx.1.ne', ha'.ne', hx'.ne', hb.ne']
      _ ≤ (Y * x ^ 2) / (2 * a * (√a * x * Y)) := by
        exact div_le_div_of_nonneg_left (by positivity [hY.1])
          (by positivity [hx.1, hY.1]) (mul_le_mul_of_nonneg_left hlow (by positivity))
      _ = _ := by field_simp [hSqrt.ne', hY.1.ne', hx.1.ne', ha'.ne']
  have h₁ : |v * (Q * (1 - r)) * deriv R s| ≤ 8 / (T * (a * √a)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_nonneg (sub_nonneg.mpr hr1)]
    calc
      _ ≤ v * |Q| * |deriv R s| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hr)) hv0) (abs_nonneg _)
      _ = (v / s) * (s * |deriv R s|) * |Q| := by field_simp [hs.ne']
      _ ≤ (x / (2 * (a * √a))) * (3 / T) * |Q| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hv hD (mul_nonneg hs.le (abs_nonneg _)) (by positivity [hx.1]))
          (abs_nonneg _)
      _ = (3 / (2 * T * (a * √a))) * (x * |Q|) := by ring
      _ ≤ (3 / (2 * T * (a * √a))) * 5 :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ _ := by
        rw [show 3 / (2 * T * (a * √a)) * 5 = (15 / 2) / (T * (a * √a)) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (abs_sub _ _).trans (add_le_add h₀ h₁)

/-- The regular outer radial correction is integrable at fixed parameters;
its bound has only the integrable endpoint weight `1 / sqrt (Y * (1-Y))`. -/
theorem abs_integral_ladderOuterRemainder_le {T Y x : ℝ} (la : ℝ)
    (hrd : Ready T ψ)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let c := Y * (1 - Y)
    let f := ladderOuterRemainder ψ la Y x
    IntegrableOn f (Ioi c) ∧ |∫ a in Ioi c, f a| ≤ (17 + 16 / √c) / T := by
  intro c f
  have hT := hrd.pos
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  let g := fun a : ℝ => (17 * c / T) * a ^ (-2 : ℝ) + (8 / T) * a ^ (-(3 / 2) : ℝ)
  have hI := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul
    (17 * c / T)
  have hJ := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc).const_mul (8 / T)
  have hg : IntegrableOn g (Ioi c) := hI.add hJ
  have hR : Measurable ψ :=
    hrd.meas
  have hD := measurable_deriv ψ
  have hf : Measurable f := by
    unfold f ladderOuterRemainder
    dsimp only
    fun_prop
  have hB : ∀ᵐ a ∂volume.restrict (Ioi c), ‖f a‖ ≤ g a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' := hc.trans ha
    have e : a ^ (-(3 / 2) : ℝ) = (a * √a)⁻¹ := by
      rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg ha'.le,
        Real.rpow_add ha', Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs]
    refine (ladderOuterRemainder_pointwise la hrd hY hx ha).trans_eq ?_
    dsimp only [g]
    rw [Real.rpow_neg ha'.le, Real.rpow_two, e]
    ring
  refine ⟨hg.mono' hf.aestronglyMeasurable hB, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg hB).trans_eq ?_
  change ∫ a in Ioi c, (17 * c / T) * a ^ (-2 : ℝ) + (8 / T) * a ^ (-(3 / 2) : ℝ) = _
  rw [integral_add hI hJ, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc,
    integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc]
  norm_num only [show (-2 : ℝ) + 1 = -1 by norm_num,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
  rw [Real.rpow_neg_one, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  field_simp [hc.ne', hT.ne', (Real.sqrt_pos.2 hc).ne']
  ring

/-- The integrated regular outer correction at either ordinary mass. -/
theorem abs_integral_integral_ladderOuterRemainder_le {T : ℝ} (la : ℝ)
    (hrd : Ready T ψ) :
    let f := fun Y x =>
      ∫ a in Ioi (Y * (1 - Y)), ladderOuterRemainder ψ la Y x a
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (f Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) ∧
      |∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ 81 / T := by
  intro f
  have hT := hrd.pos
  let G := fun y : ℝ => (17 + 16 * (y ^ (-(1 / 2) : ℝ) + (1 - y) ^ (-(1 / 2) : ℝ))) / T
  have h₀ := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1 / 2)) (by norm_num)
  have h₁ : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using h₀.symm.comp_sub_left 1
  have hG : IntegrableOn G (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_const.add ((h₀.add h₁).const_mul 16)).div_const T)
  have eG : (∫ y in Ioo (0 : ℝ) 1, G y) = 81 / T := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add intervalIntegrable_const ((h₀.add h₁).const_mul 16),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add h₀ h₁,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-(1 / 2) : ℝ)),
      sub_self, sub_zero, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    norm_num
  have hR : Measurable ψ :=
    hrd.meas
  have hD := measurable_deriv ψ
  have hRad : Measurable (fun u : (ℝ × ℝ) × ℝ =>
      ladderOuterRemainder ψ la u.1.1 u.1.2
        (u.1.1 * (1 - u.1.1) + u.2)) := by
    unfold ladderOuterRemainder ladderOuterShift shellArg QED.TwoLoop.UnitVPLink.photonVar
    dsimp only
    fun_prop
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (fun u : ℝ × ℝ => ∫ a in Ioi (u.1 * (1 - u.1)),
      ladderOuterRemainder ψ la u.1 u.2 a)
    simp_rw [← photonTail_eq_Ioi]
    exact (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable
  have hBound (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f Y x‖ ≤ G Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_integral_ladderOuterRemainder_le la hrd hY hx).2.trans ?_
    have hd := sub_pos.mpr hY.2
    have hY' := Real.sqrt_pos.2 hY.1
    have hd' := Real.sqrt_pos.2 hd
    have hS : 1 ≤ √Y + √(1 - Y) := by
      have he₀ := Real.sq_sqrt hY.1.le
      have he₁ := Real.sq_sqrt hd.le
      have hM := mul_nonneg hY'.le hd'.le
      apply (le_of_sq_le_sq _ (by positivity))
      nlinarith only [he₀, he₁, hM]
    unfold G
    rw [Real.rpow_neg hY.1.le, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hY.1.le]
    suffices h : 1 / (√Y * √(1 - Y)) ≤ (√Y)⁻¹ + (√(1 - Y))⁻¹ by
      rw [show 16 / (√Y * √(1 - Y)) = 16 * (1 / (√Y * √(1 - Y))) by ring]
      exact div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 16)) 17) hT.le
    have h : 1 / (√Y * √(1 - Y)) ≤ (√Y + √(1 - Y)) / (√Y * √(1 - Y)) :=
      div_le_div_of_nonneg_right hS (mul_pos hY' hd').le
    refine h.trans_eq ?_
    field_simp [hY'.ne', hd'.ne']
    ring
  have hX (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) : IntegrableOn (f Y) (Ioo 0 1) :=
    Measure.integrableOn_of_bounded (by simp)
      (hf.comp measurable_prodMk_left).aestronglyMeasurable (hBound Y hY)
  have hY : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖∫ x in Ioo (0 : ℝ) 1, f y x‖ ≤ G y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    refine (norm_integral_le_of_norm_le
      (g := fun _ : ℝ => G Y) (integrableOn_const (by simp)) (hBound Y hY)).trans_eq ?_
    simp
  refine ⟨hX, hG.mono' (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable hY, ?_⟩
  rw [← Real.norm_eq_abs, ← eG]
  exact norm_integral_le_of_norm_le hG hY
end
end QED.ChainPilot.Centered
end
