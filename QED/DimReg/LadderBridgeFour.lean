/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeAnalytic
public import QED.TwoLoop.UnitLLinkOuter
import QED.TwoLoop.UnitLCloseMasters
import Mathlib.Tactic.Ring

/-!
# The ladder remainder at four dimensions

At \(d=4\), the radial integrals in
\`QED/DimReg/LadderBridgeSubtractions.lean\` reduce to the elementary
masters of \`QED/TwoLoop/UnitLCloseMasters.lean\`. The finite logarithm
assigned to the explicit term aligns the result with
\`QED/TwoLoop/UnitLLinkOuter.lean\`.
-/

public section

open MeasureTheory Set Complex Filter Topology

namespace QED.DimReg.LadderBridge

open QED.TwoLoop.UnitLLink

private theorem ioi_translate_ladder (r : ℝ) :
    (fun u : ℝ => u + r) '' Ioi (0 : ℝ) = Ioi r := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact lt_add_of_pos_left _ hv
  · intro hu
    exact ⟨u - r, sub_pos.mpr hu, sub_add_cancel _ _⟩

private theorem ladderMaster_indicator {f : ℝ → ℝ} {a r : ℝ} (hr : 0 ≤ r)
    (h : HasIoiInt (fun u => f (u + r)) a) :
    HasIoiInt ((Ioi r).indicator f) a := by
  have he := ioi_translate_ladder r
  have hf : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ => v + r) 1 (Ioi 0) u :=
    fun u _ => ((hasDerivAt_id u).add_const r).hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => u + r) (Ioi 0) := fun _ _ _ _ h => add_right_cancel h
  have h1 : IntegrableOn f (Ioi r) := by
    rw [← he, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf hi]
    simpa only [abs_one, one_smul] using h.1
  have h2 : ∫ u in Ioi r, f u = a := by
    rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf hi]
    simpa only [abs_one, one_smul] using h.2
  have hs : Ioi r ∩ Ioi (0 : ℝ) = Ioi r := inter_eq_left.mpr (Ioi_subset_Ioi hr)
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, hs]
    exact h1
  · rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hs]
    exact h2

private theorem ladderMaster_zero :
    HasIoiInt (fun u => masterK4 1 1 u) 1 := by
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun z : ℝ => -(1 + z)⁻¹) (masterK4 1 1 u) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have hn : (1 + u : ℝ) ≠ 0 := by positivity
    convert (((hasDerivAt_id u).const_add 1).inv hn).neg using 1
    · rfl
    · simp only [masterK4, id_eq, mul_one]
      ring
  have hlim : Tendsto (fun u : ℝ => -(1 + u)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_add_atTop (M := 1) (h := 1) one_pos).neg
  have hpos : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ masterK4 1 1 u := by
    intro u hu
    unfold masterK4
    positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim⟩

private theorem ladderMaster_lower {r : ℝ} (hr : 0 < r) :
    HasIoiInt ((Ioc 0 r).indicator (fun u : ℝ => (1 + u)⁻¹)) (Real.log (1 + r)) := by
  have hd : ∀ u ∈ Icc (0 : ℝ) r, HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 + u)⁻¹ u :=
    fun u hu => by
      have h : 0 ≤ u := hu.1
      have hp : (1 + u : ℝ) ≠ 0 := by positivity
      simpa [id_eq, one_div] using (((hasDerivAt_id u).const_add 1).log hp)
  have hcc : ContinuousOn (fun u : ℝ => 1 + u) (uIcc 0 r) := by fun_prop
  have hi : IntervalIntegrable (fun u : ℝ => (1 + u)⁻¹) volume 0 r :=
    hcc.inv₀ (fun u hu => by
      rw [uIcc_of_le hr.le] at hu
      have : 0 ≤ u := hu.1
      exact ne_of_gt (by linarith)) |>.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (by rwa [uIcc_of_le hr.le] at hu)) hi
  rw [intervalIntegral.integral_of_le hr.le] at h
  have hs : Ioc (0 : ℝ) r ∩ Ioi 0 = Ioc 0 r := inter_eq_left.mpr (fun _ hz => hz.1)
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, hs]
    exact hi.1
  · rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hs]
    simpa using h

/-- At four dimensions the radial integral with the finite UV adjustment equals the model
remainder. -/
theorem ladderRemainder_four {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    ladderRemainder 4 Y x = (ladderR0 Y x : ℂ) := by
  have hy := hY.1
  have hx0 := hx.1
  have hy1 := sub_pos.mpr hY.2
  have hx1 := sub_pos.mpr hx.2
  let r := x * (1 - Y) / Y
  have hr : 0 < r := by dsimp [r]; positivity
  let L := Real.log (1 + 1 / r)
  let c := Y * (1 - Y)
  let n := (1 - x) / 2 * (3 * x ^ 2 * Y ^ 2 - 3 * x ^ 2 * Y -
    5 * x * Y ^ 2 + 8 * x * Y - 2 * x + 2 * Y ^ 2 - 2 * Y)
  let t := -c * (1 - x) ^ 3
  let p := 1 - x
  let q := 9 * Y * (1 - x) * (1 - Y)
  let k2 := (Ioi r).indicator (masterK2 1 1)
  let k3 := (Ioi r).indicator (masterK3 1 1)
  let k4 := (Ioi r).indicator (masterK4 1 1)
  let k5 := (Ioi r).indicator (masterK5 1 1)
  let k1 := (Ioc 0 r).indicator (fun u : ℝ => (1 + u)⁻¹)
  have ha2 : HasIoiInt k2 L := by
    simpa only [L, mul_one, div_one] using ladderMaster_indicator hr.le
      (hasIoiInt_master2 (M := 1) (h := 1) one_pos one_pos hr)
  have ha3 : HasIoiInt k3 (1 / r - L) := by
    simpa only [L, one_mul, mul_one, one_pow, div_one] using ladderMaster_indicator hr.le
      (hasIoiInt_master3 (M := 1) (h := 1) one_pos one_pos hr)
  have ha4 : HasIoiInt k4 (1 / (1 + r)) := by
    simpa only [one_mul, mul_one] using ladderMaster_indicator hr.le
      (hasIoiInt_master4 (M := 1) (h := 1) one_pos one_pos hr)
  have ha5 : HasIoiInt k5 (L - 1 / (1 + r)) := by
    simpa only [L, one_mul, mul_one, one_pow, div_one] using ladderMaster_indicator hr.le
      (hasIoiInt_master5 (M := 1) (h := 1) one_pos one_pos hr)
  have ha1 : HasIoiInt k1 (Real.log (1 + r)) := ladderMaster_lower hr
  let g : ℝ → ℝ := fun u =>
    (n / (x * Y)) * (k4 u - r * k5 u) - (t / (x * Y)) * masterK4 1 1 u +
      (Y / 2) * (p * (-k1 u - r * k2 u) + (x * q / Y ^ 2) * (k2 u - r * k3 u))
  have hg1 := ((ha4.sub (ha5.const_mul r)).const_mul (n / (x * Y))).sub
    (ladderMaster_zero.const_mul (t / (x * Y)))
  have hg2 := ((ha1.const_mul (-1)).sub (ha2.const_mul r)).const_mul p
  have hg3 := (ha2.sub (ha3.const_mul r)).const_mul (x * q / Y ^ 2)
  have hg := hg1.add ((hg2.add hg3).const_mul (Y / 2))
  have hg' := hg.congr (g := g) (fun u _ => by simp only [g]; ring) rfl
  have hε : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]
  have hn : ladderNumeratorNoPair 4 (Y + (1 - Y) * x) x = (n : ℂ) := by
    simp only [ladderNumeratorNoPair, hε, zero_mul, n]
    push_cast
    ring
  have ht : ladderOuterSoftCoeff 4 Y x = (t : ℂ) := by
    simp only [ladderOuterSoftCoeff, hε, zero_mul, add_zero, t, c]
    push_cast
    ring
  have hp : ladderUVPoly 4 x = (p : ℂ) := by
    simp [ladderUVPoly, hε, p]
  have hq : ladderInverseRadialPoly 4 Y x = (q : ℂ) := by
    simp [ladderInverseRadialPoly, hε, q]
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, one_mul]
  have hpoint : ∀ u ∈ Ioi (0 : ℝ), ladderRadialRemainder 4 0 Y x u = (g u : ℂ) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hu1 : (1 + u : ℝ) ≠ 0 := by positivity
    have hpow (j : ℕ) : (1 + (u : ℂ)) ^ (-(j : ℂ)) = ((1 + u : ℝ) ^ j : ℝ)⁻¹ := by
      rw [cpow_neg, cpow_natCast]
      push_cast
      rfl
    have hP1 := hpow 1
    have hP2 := hpow 2
    simp only [Nat.cast_one] at hP1
    simp only [Nat.cast_ofNat] at hP2
    simp only [ladderRadialRemainder, hε, mul_zero, sub_zero, add_zero, cpow_zero,
      one_mul, hG2, Gamma_one, hn, ht, hp, hq, hP1, hP2, g, k1, k2, k3, k4, k5]
    have hcut : x * (1 - Y) / Y = r := rfl
    rw [hcut]
    by_cases h : r < u
    · have hnot : u ∉ Ioc (0 : ℝ) r := fun hu => (not_le.mpr h) hu.2
      have hm : u ∈ Ioi r := h
      simp [ladderRadialGate, h, hm, hnot, masterK2, masterK3, masterK4, masterK5]
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
      have hy' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
      have hv : (1 + (u : ℂ)) ≠ 0 := by exact_mod_cast hu1
      field_simp
      ring
    · have hinc : u ∈ Ioc (0 : ℝ) r := ⟨hu0, le_of_not_gt h⟩
      have hm : u ∉ Ioi r := h
      simp [ladderRadialGate, h, hm, hinc, masterK4]
      ring
  unfold ladderRemainder
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_complex_ofReal, hg'.2]
  simp only [ladderFiniteUV, hε, sub_self, sub_zero, add_zero, mul_zero, cpow_zero, cpow_one,
    Gamma_one, one_pow, one_mul]
  have hW : 0 < ladderW Y x := by unfold ladderW; positivity
  have hXW : 1 + r = ladderW Y x / Y := by unfold r ladderW; field_simp
  have hLW : 1 + 1 / r = ladderW Y x / (x * (1 - Y)) := by
    unfold r ladderW
    field_simp
    ring
  have hlog1 : Real.log (1 + r) = Real.log (ladderW Y x) - Real.log Y := by
    rw [hXW, Real.log_div hW.ne' hy.ne']
  have hlog2 : L = Real.log (ladderW Y x) - Real.log x - Real.log (1 - Y) := by
    unfold L
    rw [hLW, Real.log_div hW.ne' (by positivity), Real.log_mul hx0.ne' hy1.ne']
    ring
  have H1 : 1 / (1 + r) - r * (L - 1 / (1 + r)) = 1 - r * L := by
    have h : 1 + r ≠ 0 := by positivity
    field_simp
    ring
  have H2 : L - r * (1 / r - L) = (1 + r) * L - 1 := by field_simp; ring
  rw [H1, H2, hlog1, hlog2]
  simp only [ladderR0, ladderP, n, t, p, q, c, r]
  push_cast
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hy' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  field_simp
  ring

end QED.DimReg.LadderBridge
