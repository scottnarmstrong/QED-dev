/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndSelfRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisLocal
public import QED.FourLoop.SetOne.CubicSelfRadial
import all QED.ChainProof.SetCRegBndSelfRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Control the self-energy slice and identify its logarithm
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

open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose

theorem slice_scale {Y x s M : ℝ}
    (hm : 0 ≤ M) (hR : |ψ s| ≤ 1/M) (hD₀ : s * |deriv ψ s| ≤ 3 / M)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hs : shellArg 1 x ≤ s) :
    |selfOuterPhotonSlice ψ Y x s| ≤ (4 * x ^ 2) / M := by
  let d := 1 - Y
  let e := 1 - x
  let u := shellArg 1 x
  have hd : 0 < d := sub_pos.mpr hY.2
  have he : 0 < e := sub_pos.mpr hx.2
  have he₁ : e ≤ 1 := sub_le_self _ hx.1.le
  have hed : e * d ≤ d := mul_le_of_le_one_left hd.le he₁
  have hed₁ : e * d ≤ 1 := hed.trans (sub_le_self _ hY.1.le)
  have hY₀ := hY.1.le
  have hx₀ := hx.1.le
  have eu : u = x ^ 2 / e := by simp [u, shellArg, photonVar, e]
  have hu : 0 < u := eu ▸ div_pos (sq_pos_of_pos hx.1) he
  have hD : u * |deriv ψ s| ≤ 3 / M :=
    (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hD₀
  let A := x ^ 2 * (3 * Y + 2 * (e * d)) / 2
  let B := x ^ 4 * (2 + e * d) / (4 * e)
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hA : A ≤ 3 / 2 * x ^ 2 := by
    have H : 3 * Y + 2 * (e * d) ≤ 3 := by dsimp only [d] at hed; linarith only [hed, hY.2]
    have := mul_le_mul_of_nonneg_left H (sq_nonneg x)
    dsimp only [A]
    nlinarith only [this]
  have hB : B ≤ (3 / 4 * x ^ 2) * u := by
    rw [eu]
    dsimp only [B]
    apply (div_le_iff₀ (by positivity : 0 < 4 * e)).2
    have h := mul_le_mul_of_nonneg_left (show 2 + e * d ≤ 3 by linarith only [hed₁])
      (pow_nonneg hx₀ 4)
    convert h using 1
    field_simp [he.ne']
  change |A * ψ s + B * deriv ψ s| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA₀, abs_of_nonneg hB₀]
  calc
    _ ≤ (3 / 2 * x ^ 2) * (1 / M) + (3 / 4 * x ^ 2) * (3 / M) := by
      refine add_le_add (mul_le_mul hA hR (abs_nonneg _) (by positivity)) ?_
      calc
        _ ≤ ((3 / 4 * x ^ 2) * u) * |deriv ψ s| :=
          mul_le_mul_of_nonneg_right hB (abs_nonneg _)
        _ = (3 / 4 * x ^ 2) * (u * |deriv ψ s|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (15 / 4 * x ^ 2) / M := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) hm


theorem slice_flat {Y : ℝ} (h : Ready T ψ)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |selfOuterPhotonSlice ψ Y x (shellArg 1 x)| ≤ 4 * x ^ 2 / T :=
  slice_scale h.pos.le (h.flat _ (shell_pos hx)).1 (h.flat _ (shell_pos hx)).2 hY hx le_rfl

theorem slice_geom {Y : ℝ} (h : Ready T ψ)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hs : shellArg 1 x ≤ s) :
    |selfOuterPhotonSlice ψ Y x s| ≤ 4 * x ^ 2 / (2 * √s * √T) :=
  slice_scale (by positivity) (geom h ((shell_pos hx).trans_le hs))
    (geom_slope h ((shell_pos hx).trans_le hs)) hY hx hs

/-- The heavy-log coefficient of the outer radial form for one mirror. -/
theorem integral_selfOuterPhotonSlice_coefficient {T : ℝ}
    (hrd : Ready T ψ) :
    let R := ψ
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    let L := fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (shellArg 1 u.2)
    Integrable L (ν.prod ν) ∧ (∫ u, L u ∂ν.prod ν) =
      (3 * massVal R - val R) / 4 := by
  intro R ν L
  have hT := hrd.pos
  obtain ⟨_,hdR⟩ := hrd.decay
  let s := shellArg 1
  let Q := fun x => R (s x)
  let D := fun x => deriv R (s x)
  let W := fun x => x * (Q x + s x * D x)
  let F := fun x => x ^ 2 * Q x
  let U := fun x => x ^ 2 * (5 - 2 * x) / 4 * Q x + x ^ 4 * (5 - x) / (8 * (1 - x)) * D x
  let g := fun x : ℝ => x ^ 2 * ((1 - x) * (3 - x)) / 2
  have hs {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < s x := by
    simpa only [s, shellArg, photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hR : Measurable R := hrd.meas
  have hD := measurable_deriv R
  have hS : Measurable s := by unfold s shellArg photonVar; fun_prop
  have hL : Measurable L := by
    change Measurable (fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (s u.2))
    unfold selfOuterPhotonSlice
    fun_prop
  have hQ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ‖Q x‖ ≤ 1 / T := by
    rw [Real.norm_eq_abs]
    exact flat (s := s x) hrd (hs hx).le
  have hLI : Integrable L (ν.prod ν) := by
    rw [← Measure.restrict_univ (μ := ν.prod ν)]
    refine Measure.integrableOn_of_bounded (s := univ) (M := 4 / T) (by simp [ν])
      hL.aestronglyMeasurable ?_
    simp only [Measure.restrict_univ, ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with u hu
    rw [Real.norm_eq_abs]
    refine (slice_flat hrd hu.1 hu.2).trans (div_le_div_of_nonneg_right ?_ hT.le)
    nlinarith only [pow_le_one₀ hu.2.1.le hu.2.2.le (n := 2)]
  have hFI : IntervalIntegrable F volume 0 1 := val_int hrd
  have hWI : IntervalIntegrable W volume 0 1 := mass_int hrd
  have eU (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : (∫ Y, L (Y, x) ∂ν) = U x := by
    let A := x ^ 2 * (1 + 2 * x) / 2 * Q x - x ^ 4 / 4 * D x
    let B := x ^ 2 * (1 - x) * Q x + x ^ 4 * (3 - x) / (4 * (1 - x)) * D x
    have hx' := (sub_pos.mpr hx.2).ne'
    have e (Y : ℝ) : L (Y, x) = A * Y + B := by
      unfold L selfOuterPhotonSlice
      change x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2 * Q x +
        x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x)) * D x = _
      dsimp only [A, B]
      field_simp [hx']
      ring
    simp_rw [e]
    change (∫ Y in Ioo (0 : ℝ) 1, A * Y + B) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (f := fun Y : ℝ => A * Y)
        ((continuous_id.const_mul A).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const]
    norm_num only [one_pow, zero_pow, sub_zero, sub_self, smul_eq_mul, one_mul]
    dsimp only [A, B, U]
    have hn : 4 - x * 4 ≠ 0 := by linarith only [hx.2]
    field_simp [hx', hn]
    ring
  have heU : (fun x => ∫ Y, L (Y, x) ∂ν) =ᵐ[ν] U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using eU x hx
  have hUI : IntervalIntegrable U volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hLI.integral_prod_right.congr heU)
  have hg : Continuous g := by unfold g; fun_prop
  have hlim {b : ℝ} {l : Filter ℝ} (hb : Tendsto id l (nhds b))
      (h : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) 1) (hgb : g b = 0) :
      Tendsto (fun x => g x * Q x) l (nhds 0) := by
    apply squeeze_zero_norm' ?_
      (show Tendsto (fun x => ‖g x‖ * (1 / T)) l (nhds 0) by
        simpa only [hgb, norm_zero, zero_mul, Function.comp_def, id_eq] using
          ((hg.continuousAt.tendsto.comp hb).norm.mul_const (1 / T)))
    filter_upwards [h] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hQ hx) (norm_nonneg _)
  have hdiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => g x * Q x) (3 * W x - F x - 4 * U x) x := by
    have hx' := (sub_pos.mpr hx.2).ne'
    have hId := hasDerivAt_id' x
    have h₀ : HasDerivAt s (x * (2 - x) / (1 - x) ^ 2) x := by
      rw [show s = fun v => v ^ 2 / (1 - v) by funext v; simp [s, shellArg, photonVar]]
      have H := (hId.pow 2).div (hId.const_sub 1) hx'
      convert H using 1
      simp only [Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have h₁ : HasDerivAt g (3 * x - 6 * x ^ 2 + 2 * x ^ 3) x := by
      have H := ((hId.pow 2).mul ((hId.const_sub 1).mul (hId.const_sub 3))).div_const 2
      convert H using 1
      simp only [Pi.mul_apply, Pi.pow_apply, pow_one, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hDR : HasDerivAt R (D x) (s x) := (hdR.smooth _ (hs hx)).hasDerivAt
    have H := h₁.mul (hDR.comp x h₀)
    change HasDerivAt (fun x => g x * Q x)
      ((3 * x - 6 * x ^ 2 + 2 * x ^ 3) * Q x + g x * (D x * (x * (2 - x) / (1 - x) ^ 2))) x at H
    convert H using 1
    dsimp only [W, F, U, g]
    have es : s x = x ^ 2 / (1 - x) := by simp [s, shellArg, photonVar]
    rw [es]
    field_simp [hx']
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (0 : ℝ) < 1) hdiff
    (((hWI.const_mul 3).sub hFI).sub (hUI.const_mul 4))
    (hlim (tendsto_id.mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsGT zero_lt_one) (by norm_num [g]))
    (hlim (tendsto_id.mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsLT zero_lt_one) (by norm_num [g]))
  rw [intervalIntegral.integral_sub ((hWI.const_mul 3).sub hFI) (hUI.const_mul 4),
    intervalIntegral.integral_sub (hWI.const_mul 3) hFI,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e
  refine ⟨hLI, ?_⟩
  rw [← integral_prod_swap L, integral_prod (fun u => L u.swap) hLI.swap]
  simp only [Prod.swap_prod_mk]
  rw [integral_congr_ae heU]
  change (∫ x in Ioo (0 : ℝ) 1, U x) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  change _ = (3 * (∫ x in (0 : ℝ)..1, W x) - ∫ x in (0 : ℝ)..1, F x) / 4
  linarith only [e]
end
end QED.ChainPilot.Centered
end
