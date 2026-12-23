/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3P1Hpl
public import QED.ThreeLoopE.SetEMastersI3P1Push
public import QED.TwoLoop.UnitXCloseDilog
import QED.TwoLoop.UnitXXiDeriv
import QED.TwoLoop.UnitXXiLimits
import QED.ThreeLoopD.SetDMastersI3FValXInt
import QED.Polylog.Reflection
import QED.Polylog.LiCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The bubble-parameter integrals of the dotted I₃ period

For `Q = (1 - z)² / z` the bubble denominator factors,
`1 + x (1 - x) Q = (z + (1 - z) x)(1 - (1 - z) x) / z`. The integrals over `x ∈ (0, 1)` of
`1 / (1 + x (1 - x) Q)`, without and with its logarithmic weight, are `z / (1 - z²)` times
`-2 log z` and `G z` (`QED.ThreeLoopE.i3p1G`).
-/

public section

open Real Set MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXClose
open QED.TwoLoop.UnitXXi
open QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- Minus the logarithmic weight of the bubble denominator. -/
@[expose] noncomputable def i3p1g (x q : ℝ) : ℝ :=
  (3 * log (1 + x * (1 - x) * q) - 2 * log (x * (1 - x))) / (1 + x * (1 - x) * q)

theorem i3p1g_nonneg {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) : 0 ≤ i3p1g x q := by
  have h0 := hx.1
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have hc : 0 < x * (1 - x) := mul_pos h0 h1
  have h2 : 0 ≤ log (1 + x * (1 - x) * q) := log_nonneg (by nlinarith [mul_nonneg hc.le hq])
  have h3 : log (x * (1 - x)) ≤ 0 := log_nonpos hc.le (by nlinarith)
  exact div_nonneg (by linarith) (by positivity)

/-- `log x · f x → 0` at `0⁺` when `f` is differentiable at `0` with `f 0 = 0`. -/
theorem i3p1_tendsto_log_mul {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0) :
    Tendsto (fun x => log x * f x) (𝓝[>] 0) (𝓝 0) := by
  have h1 := hf.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h1
  have h2 : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_mul_log.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h := h2.mul h1
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  field_simp

section Fixed

variable {z : ℝ}

private theorem den_eq (hz : z ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    1 + x * (1 - x) * i3p1Q z = (z + (1 - z) * x) * (1 - (1 - z) * x) / z := by
  have := hz.1.ne'
  unfold i3p1Q
  field_simp
  ring

private theorem fac_pos (hz : z ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < z + (1 - z) * x ∧ 0 < 1 - (1 - z) * x := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  exact ⟨by nlinarith [hz.1, mul_nonneg h1.le hx.1],
    by nlinarith [hz.1, mul_nonneg h1.le (sub_nonneg.2 hx.2)]⟩

/-- The denominator integral. -/
theorem i3p1_integral_den (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun x => 1 / (1 + x * (1 - x) * i3p1Q z)) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, 1 / (1 + x * (1 - x) * i3p1Q z) =
        (z / (1 - z ^ 2)) * (-2 * log z) := by
  have hz0 := hz.1.ne'
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith [hz.1]
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun x => z / (1 - z ^ 2) * (log (z + (1 - z) * x) - log (1 - (1 - z) * x)))
      (1 / (1 + x * (1 - x) * i3p1Q z)) x := by
    intro x hx
    obtain ⟨ha, hb⟩ := fac_pos hz hx
    have da := (((hasDerivAt_id x).const_mul (1 - z)).const_add z).log ha.ne'
    have db := (((hasDerivAt_id x).const_mul (1 - z)).const_sub 1).log hb.ne'
    refine ((da.sub db).const_mul (z / (1 - z ^ 2))).congr_deriv ?_
    rw [den_eq hz, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    have ha' := ha.ne'
    have hb' := hb.ne'
    simp only [id_eq, mul_one]
    field_simp
    ring
  have h := intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩) (fun x hx => ?_)
    ((hd 0 (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hd 1 (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · refine ⟨h.1, h.2.trans ?_⟩
    simp only [mul_one, mul_zero, add_zero, sub_zero, log_one, sub_sub_cancel, add_sub_cancel]
    ring
  · obtain ⟨ha, hb⟩ := fac_pos hz ⟨hx.1.le, hx.2.le⟩
    rw [den_eq hz]
    have := hz.1
    positivity

private noncomputable def fX (z x : ℝ) : ℝ :=
  2 * (log x * (log (z + (1 - z) * x) - log z) + dilogI (-((1 - z) / z * x))) +
    2 * (log (1 - x) * log (z + (1 - z) * x) + dilogI ((1 - z) * (1 - x))) -
    3 / 2 * log (z + (1 - z) * x) ^ 2 -
    3 * (log (1 + z) * log (z + (1 - z) * x) - dilogI ((z + (1 - z) * x) / (1 + z))) +
    3 * log z * log (z + (1 - z) * x)

private theorem hasDerivAt_fX (hz : z ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fX z) ((1 - z) * (2 * log x + 2 * log (1 - x) - 3 * log (z + (1 - z) * x) -
      3 * log (1 - (1 - z) * x) + 3 * log z) / (z + (1 - z) * x)) x := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  obtain ⟨ha, hb⟩ := fac_pos hz ⟨hx.1.le, hx.2.le⟩
  have dl := ((hasDerivAt_id x).const_mul (1 - z)).const_add z
  have da := dl.log ha.ne'
  have lx := hasDerivAt_log hx0.ne'
  have ly := ((hasDerivAt_id x).const_sub 1).log hx1.ne'
  have hp : 0 < (1 - z) / z * x := by positivity
  have dn : HasDerivAt (fun y => -((1 - z) / z * y)) (-((1 - z) / z)) x :=
    ((hasDerivAt_id x).const_mul ((1 - z) / z)).neg.congr_deriv (by ring)
  have d1 := hasDerivAt_dilogI_comp dn (by linarith) (by linarith)
  have d2 := hasDerivAt_dilogI_comp (((hasDerivAt_id x).const_sub 1).const_mul (1 - z))
    (by simp only [id_eq]; nlinarith) (by simp only [id_eq]; positivity)
  have d3 := hasDerivAt_dilogI_comp (dl.div_const (1 + z))
    (by simp only [id_eq]; rw [div_lt_one h2]; nlinarith) (by simp only [id_eq]; positivity)
  have e1 : log (1 - -((1 - z) / z * x)) = log (z + (1 - z) * x) - log z := by
    rw [← log_div ha.ne' hz0.ne']
    congr 1
    field_simp
    ring
  have e2 : log (1 - (1 - z) * (1 - x)) = log (z + (1 - z) * x) := by
    congr 1; ring
  have e3 : log (1 - (z + (1 - z) * x) / (1 + z)) = log (1 - (1 - z) * x) - log (1 + z) := by
    rw [← log_div hb.ne' h2.ne']
    congr 1
    field_simp
    ring
  have h := ((((((lx.mul (da.sub_const (log z))).add d1).const_mul 2).add
    (((ly.mul da).add d2).const_mul 2)).sub ((da.pow 2).const_mul (3 / 2))).sub
    (((da.const_mul (log (1 + z))).sub d3).const_mul 3)).add (da.const_mul (3 * log z))
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one, e1, e2, e3]
  have ha' := ha.ne'
  field_simp
  ring

private theorem fX_zero (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fX z) (𝓝[>] 0) (𝓝 (2 * Li₂ (1 - z) - 3 / 2 * log z ^ 2 -
      3 * (log (1 + z) * log z - Li₂ (z / (1 + z))) + 3 * log z * log z)) := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  have dl : HasDerivAt (fun x => log (z + (1 - z) * x) - log z) ((1 - z) * 1 / (z + (1 - z) * 0))
      0 := ((((hasDerivAt_id (0 : ℝ)).const_mul (1 - z)).const_add z).log
        (by simp [hz0.ne'])).sub_const _
  have t1 := i3p1_tendsto_log_mul dl (by simp)
  have q1 : z / (1 + z) < 1 := (div_lt_one h2).2 (by linarith)
  have cI : ∀ y < (1 : ℝ), ContinuousAt dilogI y := fun y hy => (hasDerivAt_dilogI hy).continuousAt
  have t2 : Tendsto (fun x => 2 * dilogI (-((1 - z) / z * x)) +
      2 * (log (1 - x) * log (z + (1 - z) * x) + dilogI ((1 - z) * (1 - x))) -
      3 / 2 * log (z + (1 - z) * x) ^ 2 -
      3 * (log (1 + z) * log (z + (1 - z) * x) - dilogI ((z + (1 - z) * x) / (1 + z))) +
      3 * log z * log (z + (1 - z) * x)) (𝓝 0) (𝓝 (2 * dilogI (-((1 - z) / z * 0)) +
      2 * (log (1 - 0) * log (z + (1 - z) * 0) + dilogI ((1 - z) * (1 - 0))) -
      3 / 2 * log (z + (1 - z) * 0) ^ 2 -
      3 * (log (1 + z) * log (z + (1 - z) * 0) - dilogI ((z + (1 - z) * 0) / (1 + z))) +
      3 * log z * log (z + (1 - z) * 0))) := by
    have c1 : ContinuousAt (fun x => dilogI (-((1 - z) / z * x))) 0 :=
      ContinuousAt.comp (g := dilogI) (cI _ (by simp)) (by fun_prop)
    have c2 : ContinuousAt (fun x => dilogI ((1 - z) * (1 - x))) 0 :=
      ContinuousAt.comp (g := dilogI) (cI _ (by simp; exact hz0)) (by fun_prop)
    have c3 : ContinuousAt (fun x => dilogI ((z + (1 - z) * x) / (1 + z))) 0 :=
      ContinuousAt.comp (g := dilogI) (cI _ (by simpa using q1)) (by fun_prop)
    have c4 : ContinuousAt (fun x => log (z + (1 - z) * x)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp [hz0.ne'])
    have c5 : ContinuousAt (fun x : ℝ => log (1 - x)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    exact ((((c1.const_mul 2).add (((c5.mul c4).add c2).const_mul 2)).sub
      ((c4.pow 2).const_mul (3 / 2))).sub (((c4.const_mul (log (1 + z))).sub c3).const_mul 3)).add
      (c4.const_mul (3 * log z))
  have h := (t1.const_mul 2).add (t2.mono_left nhdsWithin_le_nhds)
  have q0 : 0 < z / (1 + z) := by positivity
  rw [← dilogI_eq_Li₂ (x := 1 - z) ⟨by linarith, by linarith⟩,
    ← dilogI_eq_Li₂ (x := z / (1 + z)) ⟨by linarith, q1⟩]
  convert h using 2
  · unfold fX; ring
  · simp

private theorem fX_one (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fX z) (𝓝[<] 1) (𝓝 (2 * dilogI (-((1 - z) / z)) + 3 * Li₂ (1 / (1 + z)))) := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  have dl : HasDerivAt (fun y => log (1 - (1 - z) * y)) (-((1 - z) * 1) / (1 - (1 - z) * 0))
      0 := (((hasDerivAt_id (0 : ℝ)).const_mul (1 - z)).const_sub 1).log (by simp)
  have t1 := (i3p1_tendsto_log_mul dl (by simp)).comp
    (show Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) := by
          exact (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 hx)
  have q1 : 1 / (1 + z) < 1 := (div_lt_one h2).2 (by linarith)
  have q0 : 0 < 1 / (1 + z) := by positivity
  have cI : ∀ y < (1 : ℝ), ContinuousAt dilogI y := fun y hy => (hasDerivAt_dilogI hy).continuousAt
  have t2 : Tendsto (fun x => 2 * (log x * (log (z + (1 - z) * x) - log z) +
      dilogI (-((1 - z) / z * x))) + 2 * dilogI ((1 - z) * (1 - x)) -
      3 / 2 * log (z + (1 - z) * x) ^ 2 -
      3 * (log (1 + z) * log (z + (1 - z) * x) - dilogI ((z + (1 - z) * x) / (1 + z))) +
      3 * log z * log (z + (1 - z) * x)) (𝓝 1) (𝓝 (2 * (log 1 * (log (z + (1 - z) * 1) - log z) +
      dilogI (-((1 - z) / z * 1))) + 2 * dilogI ((1 - z) * (1 - 1)) -
      3 / 2 * log (z + (1 - z) * 1) ^ 2 -
      3 * (log (1 + z) * log (z + (1 - z) * 1) - dilogI ((z + (1 - z) * 1) / (1 + z))) +
      3 * log z * log (z + (1 - z) * 1))) := by
    have p : 0 < (1 - z) / z := by positivity
    have c1 : ContinuousAt (fun x => dilogI (-((1 - z) / z * x))) 1 :=
      ContinuousAt.comp (g := dilogI) (cI _ (by linarith)) (by fun_prop)
    have c2 : ContinuousAt (fun x => dilogI ((1 - z) * (1 - x))) 1 :=
      ContinuousAt.comp (g := dilogI) (cI _ (by simp)) (by fun_prop)
    have c3 : ContinuousAt (fun x => dilogI ((z + (1 - z) * x) / (1 + z))) 1 :=
      ContinuousAt.comp (g := dilogI) (cI _ (by simpa using q1)) (by fun_prop)
    have c4 : ContinuousAt (fun x => log (z + (1 - z) * x)) 1 :=
      ContinuousAt.log (by fun_prop) (by simp)
    have c5 : ContinuousAt (fun x : ℝ => log x) 1 := continuousAt_log one_ne_zero
    exact (((((c5.mul (c4.sub_const (log z))).add c1).const_mul 2).add (c2.const_mul 2)).sub
      ((c4.pow 2).const_mul (3 / 2))).sub (((c4.const_mul (log (1 + z))).sub c3).const_mul 3) |>.add
      (c4.const_mul (3 * log z))
  have h := (t1.const_mul 2).add (t2.mono_left nhdsWithin_le_nhds)
  rw [← dilogI_eq_Li₂ (x := 1 / (1 + z)) ⟨by linarith, q1⟩]
  convert h using 2 with x
  · simp only [Function.comp_apply, fX]
    rw [show 1 - (1 - z) * (1 - x) = z + (1 - z) * x by ring]
    ring
  · simp

/-- Two dilogarithm identities at `1 / (1 + z)` and `z / (1 + z)`. -/
theorem i3p1_Li₂_one_add (hz : z ∈ Ioo (0 : ℝ) 1) :
    Li₂ (z / (1 + z)) = -Li₂ (-z) - log (1 + z) ^ 2 / 2 ∧
      Li₂ (1 / (1 + z)) = π ^ 2 / 6 + log z * log (1 + z) + Li₂ (-z) - log (1 + z) ^ 2 / 2 := by
  have hz0 := hz.1
  have h2 : 0 < 1 + z := by linarith
  have q1 : z / (1 + z) < 1 := (div_lt_one h2).2 (by linarith)
  have q0 : 0 < z / (1 + z) := by positivity
  have e : 1 - z / (1 + z) = 1 / (1 + z) := by field_simp; ring
  have hL := i3X_dilogI_landen ⟨q0, q1⟩
  have hR := Li₂_add_Li₂_one_sub q0.le q1.le
  rw [e] at hL hR
  rw [show -(z / (1 + z) / (1 / (1 + z))) = -z by field_simp,
    dilogI_eq_Li₂ (x := -z) ⟨by linarith [hz.2], by linarith⟩,
    dilogI_eq_Li₂ (x := z / (1 + z)) ⟨by linarith, q1⟩, one_div, log_inv] at hL
  rw [one_div, log_inv, log_div hz0.ne' h2.ne'] at hR
  constructor
  · linear_combination hL
  · rw [one_div]
    linear_combination hR - hL

/-- The logarithmically weighted denominator integral. -/
theorem i3p1_integral_g (hz : z ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun x => i3p1g x (i3p1Q z)) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, i3p1g x (i3p1Q z) = -(z / (1 - z ^ 2) * i3p1G z) := by
  have hz0 := hz.1
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have h2 : 0 < 1 + z := by linarith
  -- one half of the integrand; the other is its reflection
  set f : ℝ → ℝ := fun x => -(z / (1 - z ^ 2)) * ((1 - z) * (2 * log x + 2 * log (1 - x) -
    3 * log (z + (1 - z) * x) - 3 * log (1 - (1 - z) * x) + 3 * log z) / (z + (1 - z) * x))
    with hf
  have hlog : ∀ x ∈ Ioo (0 : ℝ) 1, 3 * log (1 + x * (1 - x) * i3p1Q z) - 2 * log (x * (1 - x)) =
      -(2 * log x + 2 * log (1 - x) - 3 * log (z + (1 - z) * x) - 3 * log (1 - (1 - z) * x) +
        3 * log z) := by
    intro x hx
    obtain ⟨ha, hb⟩ := fac_pos hz ⟨hx.1.le, hx.2.le⟩
    rw [den_eq hz, log_div (mul_pos ha hb).ne' hz0.ne', log_mul ha.ne' hb.ne',
      log_mul hx.1.ne' (sub_pos.2 hx.2).ne']
    ring
  have hfe : ∀ x ∈ Ioo (0 : ℝ) 1, f x = z / (1 + z) * (3 * log (1 + x * (1 - x) * i3p1Q z) -
      2 * log (x * (1 - x))) / (z + (1 - z) * x) := by
    intro x hx
    obtain ⟨ha, hb⟩ := fac_pos hz ⟨hx.1.le, hx.2.le⟩
    have ha' := ha.ne'
    rw [hlog x hx, hf, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
    field_simp
  have hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x := by
    intro x hx
    obtain ⟨ha, hb⟩ := fac_pos hz ⟨hx.1.le, hx.2.le⟩
    have hg := i3p1g_nonneg hx (i3p1Q_pos hz).le
    have hc : 0 < 1 + x * (1 - x) * i3p1Q z := by
      rw [den_eq hz]; positivity
    unfold i3p1g at hg
    have hn : 0 ≤ 3 * log (1 + x * (1 - x) * i3p1Q z) - 2 * log (x * (1 - x)) := by
      have := mul_nonneg hg hc.le
      rwa [div_mul_cancel₀ _ hc.ne'] at this
    rw [hfe x hx]
    positivity
  have h := intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one
    (fun x hx => (hasDerivAt_fX hz hx).const_mul (-(z / (1 - z ^ 2)))) hf0
    ((fX_zero hz).const_mul _) ((fX_one hz).const_mul _)
  have hv : ∫ x in (0 : ℝ)..1, f x = -(z / (1 - z ^ 2)) * (i3p1G z / 2) := by
    refine h.2.trans ?_
    obtain ⟨e1, e2⟩ := i3p1_Li₂_one_add hz
    have e3 := i3X_dilogI_landen (x := 1 - z) ⟨h1, by linarith⟩
    rw [sub_sub_cancel, dilogI_eq_Li₂ (x := 1 - z) ⟨by linarith, by linarith⟩] at e3
    have e4 := Li₂_add_Li₂_one_sub hz0.le hz.2.le
    rw [e1, e2, e3, i3p1G]
    linear_combination (-(z / (1 - z ^ 2))) * (-4) * e4
  have hr := h.1.comp_sub_left 1
  simp only [sub_zero, sub_self] at hr
  have hs : ∀ x ∈ Ioo (0 : ℝ) 1, f x + f (1 - x) = i3p1g x (i3p1Q z) := by
    intro x hx
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hx.2, by linarith [hx.1]⟩
    obtain ⟨ha, hb⟩ := fac_pos hz ⟨hx.1.le, hx.2.le⟩
    have ha' := ha.ne'
    have hb' := hb.ne'
    rw [hfe x hx, hfe _ hx', i3p1g, show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring,
      show z + (1 - z) * (1 - x) = 1 - (1 - z) * x by ring]
    generalize 3 * log (1 + x * (1 - x) * i3p1Q z) - 2 * log (x * (1 - x)) = N
    rw [den_eq hz]
    field_simp
    ring
  have hae : (fun x => f x + f (1 - x)) =ᵐ[volume.restrict (Ioo 0 1)]
      fun x => i3p1g x (i3p1Q z) := ae_restrict_of_forall_mem measurableSet_Ioo hs
  have hsum := h.1.add hr.symm
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hsum ⊢
    exact hsum.congr hae
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add h.1 hr.symm,
      intervalIntegral.integral_comp_sub_left (fun x => f x) 1, sub_self, sub_zero, hv]
    ring

end Fixed

end QED.ThreeLoopE
