/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndRadial.lean,
SetCRegBndSoft.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicRadial
import Mathlib.Tactic.FinCases

/-!
# Three radial bounds for the signed inner ladder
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

open Cubic (ladderInnerMass_div_ge affine_rpow_radial abs_ladder_pv_ratio_le
  rpow_neg_three_halves integral_Ioi_rpow_neg_three_halves)

theorem abs_integral_ladderInner_radial_ratio_le {T Y x : ℝ} (la : ℝ)
    (hrd : Ready T ψ) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let d := 1 - Y
    let c := Y * d
    let h := ladderInnerMass 1 la x / x
    let P := Y * x * (1 - x) / 2
    |∫ z in Ioi c, P / d * (8 * (c / z) - 9 * (c / z) ^ 2) *
      ψ ((Y ^ 2 + z * h) / d)| ≤ 17 / (2 * √T) := by
  have hT := hrd.pos
  intro d c h P
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hhx : x ≤ h := ladderInnerMass_div_ge la hx
  have hh := hx.1.trans_le hhx
  have hp : 0 < P := div_pos (mul_pos (mul_pos hY.1 hx.1) (sub_pos.mpr hx.2)) two_pos
  have hT' := Real.sqrt_pos.2 hT
  have hh' := Real.sqrt_pos.2 hh
  have hd' := Real.sqrt_pos.2 hd
  have hc' := Real.sqrt_pos.2 hc
  let C := 17 * P * c / (2 * √d * √h * √T)
  have hI : IntegrableOn (fun z => C * z ^ (-(3 / 2) : ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul C
  have hB : |∫ z in Ioi c, P / d * (8 * (c / z) - 9 * (c / z) ^ 2) *
      ψ ((Y ^ 2 + z * h) / d)| ≤ C * (2 / √c) := by
    rw [← integral_Ioi_rpow_neg_three_halves hc, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hI
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' := hc.trans hz
    have hzs := Real.sqrt_pos.2 hz'
    let s := (Y ^ 2 + z * h) / d
    have hs : 0 < s := by dsimp [s]; positivity
    have hlow : z * h / d ≤ s := by
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hd.le
    have hroot : √z * √h / √d ≤ √s := by
      simpa only [Real.sqrt_div (by positivity : 0 ≤ z * h), Real.sqrt_mul hz'.le] using
        Real.sqrt_le_sqrt hlow
    have hR := geom hrd hs
    change ‖P / d * (8 * (c / z) - 9 * (c / z) ^ 2) * ψ s‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos hp hd)]
    calc
      P / d * |8 * (c / z) - 9 * (c / z) ^ 2| * |ψ s| ≤
          P / d * (17 * (c / z)) * (1 / (2 * √s * √T)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (abs_ladder_pv_ratio_le (div_nonneg hc.le hz'.le) ((div_le_one hz').2 hz.le))
          (by positivity)) hR (abs_nonneg _) (by positivity)
      _ ≤ P / d * (17 * (c / z)) * (1 / (2 * (√z * √h / √d) * √T)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by norm_num)) hT'.le))
          (by positivity)
      _ = _ := by
        rw [rpow_neg_three_halves hz']
        dsimp only [C]
        field_simp [hd.ne', hz'.ne', hd'.ne', hh'.ne', hzs.ne', hT'.ne']
        linear_combination Real.sq_sqrt hd.le
  refine hB.trans ?_
  have hPc : P * √c ≤ √d * √h / 2 := by
    rw [show √c = √Y * √d by exact Real.sqrt_mul hY.1.le d]
    have hYsqrt : √Y ≤ 1 := by simpa using Real.sqrt_le_sqrt hY.2.le
    have hxsqrt : x ≤ √h := calc
      x ≤ √x := Real.le_sqrt_of_sq_le
        (by nlinarith only [mul_le_mul_of_nonneg_left hx.2.le hx.1.le])
      _ ≤ √h := Real.sqrt_le_sqrt hhx
    have hp₁ : P ≤ x / 2 := by
      dsimp only [P]
      have h₁ : Y * x ≤ x := mul_le_of_le_one_left hx.1.le hY.2.le
      have h₂ : Y * x * (1 - x) ≤ Y * x :=
        mul_le_of_le_one_right (mul_nonneg hY.1.le hx.1.le) (by linarith only [hx.1])
      linarith only [h₁, h₂]
    calc
      P * (√Y * √d) ≤ (√h / 2) * (1 * √d) :=
        mul_le_mul (hp₁.trans (div_le_div_of_nonneg_right hxsqrt two_pos.le))
          (mul_le_mul_of_nonneg_right hYsqrt hd'.le) (by positivity) (by positivity)
      _ = _ := by ring
  have he : C * (2 / √c) = 17 * (P * √c) / (√d * √h * √T) := by
    dsimp only [C]
    field_simp [hc'.ne', hd'.ne', hh'.ne', hT'.ne']
    exact (Real.sq_sqrt hc.le).symm
  rw [he]
  calc
    _ ≤ 17 * (√d * √h / 2) / (√d * √h * √T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPc (by norm_num)) (by positivity)
    _ = _ := by field_simp

theorem abs_integral_ladderInner_radial_regular_le {T Y x q : ℝ} (la : ℝ)
    (hrd : Ready T ψ) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hq : |q| ≤ 4) :
    let D := deriv ψ
    let d := 1 - Y
    let c := Y * d
    let h := ladderInnerMass 1 la x / x
    let P := Y * x * (1 - x) / 2
    |∫ z in Ioi c, P / d ^ 2 * (q * (1 - c / z)) *
      D ((Y ^ 2 + z * h) / d)| ≤ 6 / (√d * √T) := by
  have hT := hrd.pos
  intro D d c h P
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hhx : x ≤ h := ladderInnerMass_div_ge la hx
  have hh := hx.1.trans_le hhx
  have hp : 0 < P := div_pos (mul_pos (mul_pos hY.1 hx.1) (sub_pos.mpr hx.2)) two_pos
  have hA : 0 < Y ^ 2 + c * h := by positivity
  let C := 6 * P / (√d * √T)
  obtain ⟨hI, hInt⟩ := affine_rpow_radial hh hA
  calc
    _ ≤ ∫ z in Ioi c, C * (Y ^ 2 + z * h) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hI.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' := hc.trans hz
      let A := Y ^ 2 + z * h
      let s := A / d
      have hA' : 0 < A := by dsimp [A]; positivity
      have hs : 0 < s := div_pos hA' hd
      have hzq : |1 - c / z| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hz').2 hz.le))]
        exact sub_le_self _ (div_nonneg hc.le hz'.le)
      have hDb : |D s| ≤ (3 * (1 / (2 * √s * √T))) / s :=
        (le_div_iff₀ hs).2 (by
          rw [mul_comm]
          exact (geom_slope hrd hs).trans_eq (by ring))
      change ‖P / d ^ 2 * (q * (1 - c / z)) * D s‖ ≤ C * A ^ (-(3 / 2) : ℝ)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < P / d ^ 2)]
      calc
        _ ≤ P / d ^ 2 * (4 * 1) * ((3 * (1 / (2 * √s * √T))) / s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hq hzq (abs_nonneg _) (by norm_num)) (by positivity))
            hDb (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [rpow_neg_three_halves hA']
          dsimp only [s, C]
          rw [Real.sqrt_div hA'.le]
          have hd' := Real.sqrt_pos.2 hd
          have hA'' := Real.sqrt_pos.2 hA'
          have hT' := Real.sqrt_pos.2 hT
          field_simp [hd.ne', hd'.ne', hA'.ne', hA''.ne', hT'.ne']
          rw [Real.sq_sqrt hd.le]
          ring
    _ = C * (2 / (h * √(Y ^ 2 + c * h))) := by rw [integral_const_mul, hInt]
    _ ≤ 6 / (√d * √T) := by
      have hPY : 2 * P ≤ h * Y := by
        dsimp only [P]
        have h₁ : Y * x * (1 - x) ≤ Y * x :=
          mul_le_of_le_one_right (mul_nonneg hY.1.le hx.1.le) (by linarith only [hx.1])
        have h₂ := mul_le_mul_of_nonneg_left hhx hY.1.le
        linarith only [h₁, h₂]
      have hYr : Y ≤ √(Y ^ 2 + c * h) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (mul_nonneg hc.le hh.le))
      have hP : 2 * P ≤ h * √(Y ^ 2 + c * h) :=
        hPY.trans (mul_le_mul_of_nonneg_left hYr hh.le)
      calc
        C * (2 / (h * √(Y ^ 2 + c * h))) =
            (6 / (√d * √T)) * ((2 * P) / (h * √(Y ^ 2 + c * h))) := by
          dsimp only [C]
          ring
        _ ≤ (6 / (√d * √T)) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hP) (by positivity)
        _ = _ := mul_one _

open QED.TwoLoop.UnitLLink

/-- Bound the inverse-radial soft correction after the radial integration. -/
theorem abs_integral_ladderInner_radial_singular_le {T Y x : ℝ} (la : ℝ)
    (hrd : Ready T ψ)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let d := 1 - Y
    let c := Y * d
    let h := ladderInnerMass 1 la x / x
    |∫ z in Ioi (0 : ℝ),
      (Y * c ^ 2 * (1 - x) ^ 3 / (d ^ 2 * (z + c))) *
        deriv ψ ((Y ^ 2 + (z + c) * h) / d)| ≤
      3 * c / T * (-Real.log x - Real.log d) := by
  have hT := hrd.pos
  intro d c h
  have hYpos := hY.1
  have hxpos := hx.1
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hhx : x ≤ h := by
    apply (le_div_iff₀ hx.1).2
    unfold ladderInnerMass
    rw [one_pow, mul_one, ← sq]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg _))
  have hh := hx.1.trans_le hhx
  have hx' := sub_pos.mpr hx.2
  let C := 3 * Y ^ 2 * c / T
  obtain ⟨hI, hInt⟩ := hasIoiInt_master2 (pow_pos hY.1 2) hh hc
  calc
    _ ≤ ∫ z in Ioi (0 : ℝ), C * masterK2 (Y ^ 2) h (z + c) := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hI.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' : 0 < z + c := add_pos hz hc
      let A := Y ^ 2 + (z + c) * h
      let s := A / d
      have hA : 0 < A := by dsimp only [A]; positivity
      have hs : 0 < s := div_pos hA hd
      have hD := (hrd.flat s hs).2
      have hB : |deriv ψ s| ≤ (3 / T) / s := by
        apply (le_div_iff₀ hs).2
        rw [mul_comm]
        exact hD
      have hcoef : 0 ≤ Y * c ^ 2 * (1 - x) ^ 3 / (d ^ 2 * (z + c)) :=
        div_nonneg (mul_nonneg (mul_nonneg hY.1.le (sq_nonneg _)) (pow_nonneg hx'.le _))
          (by positivity)
      change ‖(Y * c ^ 2 * (1 - x) ^ 3 / (d ^ 2 * (z + c))) *
        deriv ψ s‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoef]
      have hpow : (1 - x) ^ 3 ≤ 1 :=
        pow_le_one₀ hx'.le (sub_le_self _ hx.1.le)
      calc
        _ ≤ (Y * c ^ 2 / (d ^ 2 * (z + c))) * ((3 / T) / s) :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_of_le_one_right (by positivity) hpow) (by positivity)) hB
            (abs_nonneg _) (by positivity)
        _ = _ := by
          dsimp only [C, s, masterK2]
          rw [show Y ^ 2 + (z + c) * h = A from rfl]
          field_simp [hd.ne', hz'.ne', hA.ne', hT.ne']
          dsimp only [c]
    _ = 3 * c / T * Real.log (1 + Y ^ 2 / (c * h)) := by
      rw [integral_const_mul, hInt]
      dsimp only [C]
      field_simp [hY.1.ne', hT.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlogarg : 1 + Y ^ 2 / (c * h) ≤ 1 / (d * x) := by
        have hfrac : Y ^ 2 / (c * h) ≤ Y / (d * x) := calc
          _ = Y / (d * h) := by
            dsimp only [c]
            field_simp [hY.1.ne', hd.ne', hh.ne']
          _ ≤ _ := div_le_div_of_nonneg_left hY.1.le (mul_pos hd hx.1)
            (mul_le_mul_of_nonneg_left hhx hd.le)
        apply (le_div_iff₀ (mul_pos hd hx.1)).2
        have hdx : d * x ≤ d := mul_le_of_le_one_right hd.le hx.2.le
        have e : d + Y = 1 := by dsimp only [d]; ring
        calc
          _ ≤ (1 + Y / (d * x)) * (d * x) :=
            mul_le_mul_of_nonneg_right (add_le_add_right hfrac 1) (by positivity)
          _ = d * x + Y := by field_simp [hxpos.ne', hd.ne']
          _ ≤ 1 := (add_le_add_left hdx Y).trans_eq (by linarith only [e])
      have hlog := Real.log_le_log (by positivity) hlogarg
      rwa [Real.log_div one_ne_zero (mul_ne_zero hd.ne' hx.1.ne'), Real.log_one,
        Real.log_mul hd.ne' hx.1.ne', show 0 - (Real.log d + Real.log x) =
          -Real.log x - Real.log d by ring] at hlog
end
end QED.ChainPilot.Centered
end
