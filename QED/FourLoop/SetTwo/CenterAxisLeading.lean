/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndTail.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicTail
import Mathlib.Tactic.FinCases

/-!
# The common tail of the inner ladder for a signed radial insertion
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

open Cubic (ladderLeadingShift_nonneg ladderLeadingWeight_bounds ladderLeading_sqrt_le
  measurable_ladderLeadingWeight integral_ladderLeadingWeight)

theorem ladderTail_pointwise (hr : Ready T ψ) (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖ladderLeadingWeight la Y x * (photonTail ψ (ladderLeadingShift la Y x) -
      photonTail ψ 0)‖ ≤ (1 / √T) * ((1-Y)^(-(1/2:ℝ)) + 1) := by
  rw [Real.norm_eq_abs]
  refine (tail_weight hr (ladderLeadingShift_nonneg la hY hx)).trans ?_
  rw [abs_of_nonneg (ladderLeadingWeight_bounds la hY hx).1]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ladderLeading_sqrt_le la hY hx) zero_le_two) (sqrt_nonneg _)).trans_eq (by ring)

theorem measurable_ladderLeadingTail (hr : Ready T ψ) (la : ℝ) :
    Measurable fun p : ℝ × ℝ => photonTail ψ (ladderLeadingShift la p.1 p.2) := by
  have ha := measurable_shellArg 1
  have hs : Measurable fun p : ℝ × ℝ => ladderLeadingShift la p.1 p.2 := by
    unfold ladderLeadingShift ladderInnerMass
    fun_prop
  exact (tail_meas hr).comp hs

theorem abs_ladderInnerLeading_sub_tail_le {T la : ℝ}
    (hr : Ready T ψ) :
    |ladderInnerLeading ψ la -
      oneLoopF2 1 la / 4 * photonTail ψ 0| ≤ 3 / √T := by
  let R := ψ
  have hT := hr.pos
  let q := photonTail R 0
  let w : ℝ → ℝ → ℝ := ladderLeadingWeight la
  let f : ℝ → ℝ → ℝ := fun Y x => w Y x * photonTail R (ladderLeadingShift la Y x)
  let g : ℝ → ℝ → ℝ := fun Y x => w Y x * q
  let B := ∫ u in Ioi (0:ℝ), ‖R u‖
  have hqB : |q| ≤ B := tail_abs hr le_rfl
  have hw := measurable_ladderLeadingWeight la
  have hf : Measurable fun p : ℝ × ℝ => f p.1 p.2 := hw.mul (measurable_ladderLeadingTail hr la)
  have hg : Measurable fun p : ℝ × ℝ => g p.1 p.2 := hw.mul measurable_const
  have hfB {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖f Y x‖ ≤ B / 2 := by
    have ⟨hw0, hw1⟩ := ladderLeadingWeight_bounds la hY hx
    have hA := ladderLeadingShift_nonneg la hY hx
    change ‖ladderLeadingWeight la Y x * photonTail R (ladderLeadingShift la Y x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw0]
    exact (mul_le_mul hw1 (tail_abs hr hA) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hgB {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖g Y x‖ ≤ B / 2 := by
    have ⟨hw0, hw1⟩ := ladderLeadingWeight_bounds la hY hx
    change ‖ladderLeadingWeight la Y x * q‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw0]
    exact (mul_le_mul hw1 hqB (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hi (F : ℝ → ℝ → ℝ) (hF : Measurable fun p : ℝ × ℝ => F p.1 p.2)
      (hFB : ∀ Y ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, ‖F Y x‖ ≤ B / 2) :
      (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (F Y) (Ioo 0 1)) ∧
        IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, F Y x) (Ioo 0 1) := by
    have hI : ∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (F Y) (Ioo 0 1) := by
      intro Y hY
      refine Measure.integrableOn_of_bounded (M := B / 2) (by simp)
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hFB Y hY x hx
    refine ⟨hI, Measure.integrableOn_of_bounded (M := B / 2) (by simp)
      (hF.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo (0 : ℝ) 1))).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (f := F Y) (a := 0) (b := 1) (C := B / 2) ?_
    · simpa using h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with x hx hx'
    rw [uIoc_of_le zero_le_one] at hx'
    exact hFB Y hY x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  obtain ⟨hif, hIf⟩ := hi f hf fun _ hY _ hx => hfB hY hx
  obtain ⟨hig, hIg⟩ := hi g hg fun _ hY _ hx => hgB hY hx
  have eqI (F : ℝ → ℝ → ℝ) :
      (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F Y x) =
        ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, F Y x := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have heqg : (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g Y x) =
      oneLoopF2 1 la / 4 * q := by
    simp only [g, w, intervalIntegral.integral_mul_const, integral_ladderLeadingWeight]
    simp_rw [div_mul_eq_mul_div, mul_div_assoc]
    rw [intervalIntegral.integral_div, integral_id]
    ring
  change |(∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f Y x) -
    oneLoopF2 1 la / 4 * q| ≤ _
  rw [← heqg, eqI, eqI, ← integral_sub hIf hIg]
  let D := fun Y : ℝ => (1 / √T) * ((1 - Y) ^ (-(1 / 2) : ℝ) + 1)
  have hD₀ : IntegrableOn (fun Y : ℝ => (1 - Y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
    rw [sub_self, sub_zero] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h
  have hD : IntegrableOn D (Ioo 0 1) :=
    (hD₀.add (integrableOn_const (by simp))).const_mul _
  have hInt : (∫ Y in Ioo (0 : ℝ) 1, D Y) = 3 / √T := by
    have e : (∫ Y in Ioo (0 : ℝ) 1, (1 - Y) ^ (-(1 / 2) : ℝ)) = 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2) : ℝ))]
      norm_num [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
    rw [show D = fun Y => (1 / √T) * ((1 - Y) ^ (-(1 / 2) : ℝ) + 1) from rfl,
      integral_const_mul, integral_add hD₀ (integrableOn_const (by simp)), e]
    simp
    ring
  rw [← hInt, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hD
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
  rw [← integral_sub (hif Y hY) (hig Y hY), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := fun x => f Y x - g Y x) (a := 0) (b := 1) (C := D Y) ?_
  · simpa using h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with x hx hx'
  rw [uIoc_of_le zero_le_one] at hx'
  simpa only [f, g, w, R, q, ← mul_sub, D] using
    ladderTail_pointwise hr la hY ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩

/-- The ordinary PV difference of the leading ladder terms has tail coefficient
`(F₂(mγ) - F₂(Λ)) / 4`. -/
theorem abs_ladderInnerLeading_pv_sub_tail_le {mγ Λ T : ℝ}
    (hr : Ready T ψ) :
    |ladderInnerLeading ψ mγ -
      ladderInnerLeading ψ Λ -
      (oneLoopF2 1 mγ - oneLoopF2 1 Λ) / 4 * photonTail ψ 0| ≤ 6 / √T := by
  have h₁ := abs_ladderInnerLeading_sub_tail_le (la := mγ) hr
  have h₂ := abs_ladderInnerLeading_sub_tail_le (la := Λ) hr
  generalize ladderInnerLeading ψ mγ = l at *
  generalize ladderInnerLeading ψ Λ = L at *
  generalize photonTail ψ 0 = q at *
  rw [show l - L - (oneLoopF2 1 mγ - oneLoopF2 1 Λ) / 4 * q =
    (l - oneLoopF2 1 mγ / 4 * q) - (L - oneLoopF2 1 Λ / 4 * q) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end
end QED.ChainPilot.Centered
end
