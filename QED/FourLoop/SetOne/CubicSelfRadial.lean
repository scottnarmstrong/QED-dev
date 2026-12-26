/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSelfRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicMass
public import QED.FourLoop.SetOne.CubicLadStages
public import QED.ChainProof.SetCRegBndSelfRadial
import all QED.ChainProof.SetCRegBndSelfRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer self-energy photon slices
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCClose
open QED.TwoLoop.UnitVPLink (photonVar)

theorem abs_selfOuterPhotonSlice_le {p q T Y x s : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hs : shellArg 1 x ≤ s) :
    |selfOuterPhotonSlice (line3 1 p q T) Y x s| ≤ (4 * x ^ 2) / (s + T) := by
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
  have hs₀ := hu.trans_le hs
  have hR₀ := line3_nonneg hp (hp.trans_le hpq) hT one_pos hs₀.le
  have hR : line3 1 p q T s ≤ 1 / (s + T) := by
    simpa only [one_pow, mul_one] using line3_le_single one_pos hp hpq hT hs₀.le
  have hD : u * |deriv (line3 1 p q T) s| ≤ 3 / (s + T) := by
    refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
    simpa only [one_pow, mul_one] using mul_abs_deriv_line3_le one_pos hp hpq hT hs₀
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
  change |A * line3 1 p q T s + B * deriv (line3 1 p q T) s| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hA₀, abs_of_nonneg hB₀, abs_of_nonneg hR₀]
  calc
    _ ≤ (3 / 2 * x ^ 2) * (1 / (s + T)) + (3 / 4 * x ^ 2) * (3 / (s + T)) := by
      refine add_le_add (mul_le_mul hA hR hR₀ (by positivity)) ?_
      calc
        _ ≤ ((3 / 4 * x ^ 2) * u) * |deriv (line3 1 p q T) s| :=
          mul_le_mul_of_nonneg_right hB (abs_nonneg _)
        _ = (3 / 4 * x ^ 2) * (u * |deriv (line3 1 p q T) s|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = (15 / 4 * x ^ 2) / (s + T) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) (add_pos hs₀ hT).le


/-- The heavy-log coefficient of the outer radial form for one mirror. -/
theorem integral_selfOuterPhotonSlice_coefficient {p q T : ℝ}
    (hp : 0 < p) (hreg : p ≤ q) (hT : 0 < T) :
    let R := line3 1 p q T
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    let L := fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (shellArg 1 u.2)
    Integrable L (ν.prod ν) ∧ (∫ u, L u ∂ν.prod ν) =
      (3 * (∫ x in (0 : ℝ)..1, x * deriv (fun s => s * R s) (shellArg 1 x)) -
        ∫ x in (0 : ℝ)..1, x ^ 2 * R (shellArg 1 x)) / 4 := by
  intro R ν L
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
  have hR : Measurable R := (measurable_line3 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hS : Measurable s := by unfold s shellArg photonVar; fun_prop
  have hL : Measurable L := by
    change Measurable (fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (s u.2))
    unfold selfOuterPhotonSlice
    fun_prop
  have hQ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ‖Q x‖ ≤ 1 / T := by
    rw [show Q x = R (s x) by rfl, Real.norm_of_nonneg
      (line3_nonneg hp (hp.trans_le hreg) hT one_pos (hs hx).le)]
    refine (show R (s x) ≤ 1 / (s x + T) by
      simpa only [one_pow, mul_one] using line3_le_single one_pos hp hreg hT (hs hx).le
      ).trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left (hs hx).le))
  have hLI : Integrable L (ν.prod ν) := by
    rw [← Measure.restrict_univ (μ := ν.prod ν)]
    refine Measure.integrableOn_of_bounded (s := univ) (M := 4 / T) (by simp [ν])
      hL.aestronglyMeasurable ?_
    simp only [Measure.restrict_univ, ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with u hu
    rw [Real.norm_eq_abs]
    have h := abs_selfOuterPhotonSlice_le hp hreg hT hu.1 hu.2 le_rfl
    refine h.trans ((div_le_div_of_nonneg_right ?_ (add_pos (hs hu.2) hT).le).trans
      (div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left (hs hu.2).le)))
    nlinarith only [pow_le_one₀ hu.2.1.le hu.2.2.le (n := 2)]
  have hw {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      x * deriv (fun u => u * R u) (s x) = W x := by
    have hd := (hasDerivAt_line3 one_pos hp (hp.trans_le hreg) hT (hs hx))
    have hDR : HasDerivAt R (D x) (s x) := hd.differentiableAt.hasDerivAt
    have H := (hasDerivAt_id' (s x)).mul hDR
    change HasDerivAt (fun u => u * R u) (1 * Q x + s x * D x) (s x) at H
    simpa only [W, one_mul] using congrArg (x * ·) H.deriv
  have hFI : IntervalIntegrable F volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine Measure.integrableOn_of_bounded (M := 1 / T) (by simp)
      (show Measurable F from by unfold F Q; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [show F x = x ^ 2 * Q x by rfl, norm_mul, Real.norm_of_nonneg (sq_nonneg x)]
    exact (mul_le_of_le_one_left (norm_nonneg (Q x)) (pow_le_one₀ hx.1.le hx.2.le)).trans (hQ hx)
  have hWI : IntervalIntegrable W volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    refine Measure.integrableOn_of_bounded (M := 4 / T) (by simp)
      (show Measurable W from by unfold W Q D; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h := mul_abs_deriv_line3_le one_pos hp hreg hT (hs hx)
    have h' : s x * ‖D x‖ ≤ 3 / T := by
      rw [Real.norm_eq_abs]
      exact (by simpa only [one_pow, mul_one] using h : _ ≤ 3 / (s x + T)).trans
        (div_le_div_of_nonneg_left (by norm_num) hT (le_add_of_nonneg_left (hs hx).le))
    have hs₀ := (hs hx).le
    rw [show W x = x * (Q x + s x * D x) by rfl, norm_mul, Real.norm_of_nonneg hx.1.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hx.2.le).trans (norm_add_le _ _ |>.trans ?_)
    rw [norm_mul, Real.norm_of_nonneg hs₀]
    exact (add_le_add (hQ hx) h').trans_eq (by ring)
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
    have hd := hasDerivAt_line3 one_pos hp (hp.trans_le hreg) hT (hs hx)
    have hDR : HasDerivAt R (D x) (s x) := hd.differentiableAt.hasDerivAt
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
  rw [intervalIntegral.integral_congr_ae (f := fun x => x * deriv (fun u => u * R u) (s x))
    (g := W) (by
      filter_upwards [QED.TwoLoop.UnitVPLink.ae_ne_one] with x hx₁ hx
      rw [uIoc_of_le zero_le_one] at hx
      exact hw ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩)]
  linarith only [e]

end
end QED.ChainPilot.Cubic
end
