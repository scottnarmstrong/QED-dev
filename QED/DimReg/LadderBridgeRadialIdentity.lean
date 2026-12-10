/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeChange
public import QED.DimReg.LadderBridgeFactorized
public import QED.DimReg.LadderBridgeFaces
import Mathlib.Tactic.Ring

/-!
# The scalar ladder sum after the hierarchical substitution

The substitution of \`QED/DimReg/LadderBridgeChange.lean\` puts the
projective numerator in the variables used by the power bounds.
The two beta densities then give its exact difference from the
subtracted remainder.
-/

public section

open MeasureTheory Set Complex Filter Topology

namespace QED.DimReg.LadderBridge

open QED.DimReg.LPChange QED.DimReg.TwoLoopRainbow

private noncomputable def ladderCommonRadial (d l : ℂ) (Y x u : ℝ) : ℂ :=
  let e := ladderEpsilon d
  (x : ℂ) ^ (-2 * e + 8 * l) * (Y : ℂ) ^ (-2 * e - l) *
    ((1 - Y : ℝ) : ℂ) ^ (6 * l) * ((1 - x : ℝ) : ℂ) ^ (3 * l) * (u : ℂ) ^ e

private noncomputable def ladderPowerRadial (d l : ℂ) (u : ℝ) (j : ℕ) : ℂ :=
  (1 + (u : ℂ)) ^ (-(j : ℂ) - 2 * ladderEpsilon d - 6 * l)

private noncomputable def ladderBulkRadial (d l : ℂ) (Y x u : ℝ) : ℂ :=
  let e := ladderEpsilon d
  let k := ladderRadialGate l (x * (1 - Y) / Y) u
  ladderCommonRadial d l Y x u *
    (Gamma (2 + 2 * e + 6 * l) * ladderPowerRadial d l u 2 *
        (k * ladderNumeratorNoPair d (Y + (1 - Y) * x) x) / ((x : ℂ) * Y) +
      Gamma (1 + 2 * e + 6 * l) * ladderPowerRadial d l u 1 * (Y : ℂ) / 2 *
        (k * (ladderUVPoly d x + (x : ℂ) * ladderInverseRadialPoly d Y x / ((Y : ℂ)^2 * u))))

private theorem ladderBetaKernel_shifted (a b : ℂ) (i j : ℤ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ladderBetaKernel (a + i + 1) (b + j + 1) x =
      (x : ℂ) ^ a * ((1 - x : ℝ) : ℂ) ^ b * ((x : ℂ) ^ i * ((1 - x : ℝ) : ℂ) ^ j) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
  have hx1 : ((1 - x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  simp only [ladderBetaKernel, add_sub_cancel_right]
  rw [← ofReal_one, ← ofReal_sub, cpow_add _ _ hx0, cpow_add _ _ hx1, cpow_intCast, cpow_intCast]
  ring

private theorem ladderUVFace_split (d l : ℂ) {Y x u : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) :
    ladderUVFace d l Y x u = ladderCommonRadial d l Y x u *
      (Gamma (1 + 2 * ladderEpsilon d + 6 * l) * ladderPowerRadial d l u 1 * (Y : ℂ) / 2 *
        ladderUVPoly d x) := by
  let e := ladderEpsilon d
  have hy := ladderBetaKernel_shifted (-2 * e - l) (6 * l) 1 0 hY
  have hx₀ := ladderBetaKernel_shifted (-2 * e + 8 * l) (3 * l) 0 1 hx
  have hx₁ := ladderBetaKernel_shifted (-2 * e + 8 * l) (3 * l) 1 0 hx
  have yA : -2 * e - l + (1 : ℤ) + 1 = 2 - 2 * e - l := by push_cast; ring
  have xA : -2 * e + 8 * l + (0 : ℤ) + 1 = 1 - 2 * e + 8 * l := by push_cast; ring
  have xA' : -2 * e + 8 * l + (1 : ℤ) + 1 = 2 - 2 * e + 8 * l := by push_cast; ring
  have yB : 6 * l + (0 : ℤ) + 1 = 1 + 6 * l := by push_cast; ring
  have xB : 3 * l + (1 : ℤ) + 1 = 2 + 3 * l := by push_cast; ring
  have xB' : 3 * l + (0 : ℤ) + 1 = 1 + 3 * l := by push_cast; ring
  rw [yA, yB] at hy
  rw [xA, xB] at hx₀
  rw [xA', xB'] at hx₁
  simp only [zpow_zero, zpow_one, mul_one, one_mul] at hy hx₀ hx₁
  unfold ladderUVFace ladderCommonRadial ladderPowerRadial betaPrimeIntegrand ladderUVPoly
  dsimp only
  rw [hy, hx₀, hx₁]
  simp only [one_mul, ofReal_add, ofReal_one, ofReal_sub, Nat.cast_one]
  rw [show 1 + ladderEpsilon d - 1 = ladderEpsilon d by ring,
    show -(1 + ladderEpsilon d + (ladderEpsilon d + 6 * l)) =
      -1 - 2 * ladderEpsilon d - 6 * l by ring]
  ring

private theorem ladderOuterFace_split (d l : ℂ) {Y x u : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) :
    ladderOuterFace d l Y x u = ladderCommonRadial d l Y x u *
      (Gamma (2 + 2 * ladderEpsilon d + 6 * l) * ladderPowerRadial d l u 2 *
        ladderOuterSoftCoeff d Y x / ((x : ℂ) * Y)) := by
  let e := ladderEpsilon d
  have hy₀ := ladderBetaKernel_shifted (-2 * e - l) (6 * l) 0 1 hY
  have hy₁ := ladderBetaKernel_shifted (-2 * e - l) (6 * l) 1 0 hY
  have hx₀ := ladderBetaKernel_shifted (-2 * e + 8 * l) (3 * l) (-1) 3 hx
  have yA : -2 * e - l + (0 : ℤ) + 1 = 1 - 2 * e - l := by push_cast; ring
  have yA' : -2 * e - l + (1 : ℤ) + 1 = 2 - 2 * e - l := by push_cast; ring
  have xA : -2 * e + 8 * l + (-1 : ℤ) + 1 = -2 * e + 8 * l := by push_cast; ring
  have yB : 6 * l + (1 : ℤ) + 1 = 2 + 6 * l := by push_cast; ring
  have yB' : 6 * l + (0 : ℤ) + 1 = 1 + 6 * l := by push_cast; ring
  have xB : 3 * l + (3 : ℤ) + 1 = 4 + 3 * l := by push_cast; ring
  rw [yA, yB] at hy₀
  rw [yA', yB'] at hy₁
  rw [xA, xB] at hx₀
  simp only [zpow_neg_one, zpow_ofNat] at hy₀ hy₁ hx₀
  unfold ladderOuterFace ladderCommonRadial ladderPowerRadial betaPrimeIntegrand
    ladderOuterSoftCoeff
  dsimp only
  rw [hy₀, hy₁, hx₀]
  simp only [one_mul, ofReal_add, ofReal_one, ofReal_sub, Nat.cast_ofNat]
  rw [show 1 + ladderEpsilon d - 1 = ladderEpsilon d by ring,
    show -(1 + ladderEpsilon d + (1 + ladderEpsilon d + 6 * l)) =
      -2 - 2 * ladderEpsilon d - 6 * l by ring]
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.1.ne'
  field_simp
  ring

private theorem ladderBulkRadial_add_faces (d l : ℂ) {Y x u : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) :
    ladderBulkRadial d l Y x u = ladderRadialRemainder d l Y x u +
      ladderUVFace d l Y x u + ladderOuterFace d l Y x u := by
  rw [ladderUVFace_split d l hY hx, ladderOuterFace_split d l hY hx]
  simp only [ladderBulkRadial, ladderRadialRemainder, ladderCommonRadial, ladderPowerRadial,
    Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem ladderLineRadial_weight (d l : ℂ) {Y x u g : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (hu : 0 < u) (hg : 0 < g) :
    let b := Y ^ 2 * u / x
    let U := b / x
    let E : ℝ := Y ^ 2 * (1 + u)
    ladderLineIndexWeight l ![b * g, Y, U * (1 - x), 1 - Y] *
      (U : ℂ) ^ (ladderEpsilon d - 11 * l) * (E : ℂ) ^ (-2 * ladderEpsilon d - 6 * l) =
      ladderCommonRadial d l Y x u * (1 + (u : ℂ)) ^ (-2 * ladderEpsilon d - 6 * l) *
        (g : ℂ) ^ (8 * l) := by
  let b := Y ^ 2 * u / x
  let U := b / x
  let E : ℝ := Y ^ 2 * (1 + u)
  have hy := hY.1
  have hx0 := hx.1
  have hY1 := sub_pos.mpr hY.2
  have hx1 := sub_pos.mpr hx.2
  have hb : 0 < b := by unfold b; positivity
  have hU : 0 < U := div_pos hb hx0
  have hv : 0 < 1 + u := by positivity
  have hE : 0 < E := by unfold E; positivity
  have hplus : 1 + (u : ℂ) = ((1 + u : ℝ) : ℂ) := by push_cast; rfl
  change ladderLineIndexWeight _ _ * (U : ℂ) ^ _ * (E : ℂ) ^ _ = _
  unfold ladderLineIndexWeight ladderCommonRadial
  simp only [rainbowFamily_direction.1, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Nat.cast_ofNat]
  change (↑(b * g) : ℂ) ^ (8 * l) * (Y : ℂ) ^ (11 * l) *
    (↑(U * (1 - x)) : ℂ) ^ (3 * l) * (↑(1 - Y) : ℂ) ^ (6 * l) *
    (U : ℂ) ^ _ * (E : ℂ) ^ _ = _
  rw [hplus]
  simp only [cpow_ofReal_pos (mul_pos hb hg), cpow_ofReal_pos hy,
    cpow_ofReal_pos (mul_pos hU hx1), cpow_ofReal_pos hY1, cpow_ofReal_pos hU,
    cpow_ofReal_pos hE, cpow_ofReal_pos hx0, cpow_ofReal_pos hx1, cpow_ofReal_pos hu,
    cpow_ofReal_pos hv, cpow_ofReal_pos hg]
  have hlb : Real.log b = 2 * Real.log Y + Real.log u - Real.log x := by
    unfold b
    rw [Real.log_div (by positivity) hx0.ne', Real.log_mul (by positivity) hu.ne', Real.log_pow]
    push_cast
    ring
  have hlU : Real.log U = 2 * Real.log Y + Real.log u - 2 * Real.log x := by
    unfold U
    rw [Real.log_div hb.ne' hx0.ne', hlb]
    ring
  have hlE : Real.log E = 2 * Real.log Y + Real.log (1 + u) := by
    unfold E
    rw [Real.log_mul (by positivity) hv.ne', Real.log_pow]
    push_cast
    ring
  rw [Real.log_mul hb.ne' hg.ne', Real.log_mul hU.ne' hx1.ne', hlb, hlU, hlE]
  simp only [← exp_add]
  congr 1
  push_cast
  ring

/-- The projective density, transformed to the radial variables, equals the subtracted
density with its two faces restored. -/
theorem ladderToRadial_eq_subtractions (d l : ℂ) {Y x u : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (hu : 0 < u) :
    ladderToRadial (ladderLineGraph d l) Y x u = ladderRadialRemainder d l Y x u +
      ladderUVFace d l Y x u + ladderOuterFace d l Y x u := by
  rw [← ladderBulkRadial_add_faces d l hY hx]
  let r := x * (1 - Y) / Y
  let b := Y ^ 2 * u / x
  let g := 1 - r / u
  let U := b / x
  let E := Y ^ 2 * (1 + u)
  let A := b - Y * (1 - Y)
  let a := b * (1 - x) / x
  let z : Fin 4 → ℝ := ![A, Y, a, 1 - Y]
  have hy := hY.1
  have hx0 := hx.1
  have hY1 := sub_pos.mpr hY.2
  have hx1 := sub_pos.mpr hx.2
  by_cases h : r < u
  · have hb : 0 < b := by unfold b; positivity
    have hg : 0 < g := sub_pos.mpr ((div_lt_one hu).mpr h)
    have hU : 0 < U := div_pos hb hx0
    have hE : 0 < E := by unfold E; positivity
    have hA : A = b * g := by unfold A b g r; field_simp
    have ha : a = U * (1 - x) := by unfold a U; ring
    have hz : ∀ i, 0 < z i := by
      intro i
      fin_cases i
      · change 0 < A
        exact hA ▸ mul_pos hb hg
      · exact hy
      · change 0 < a
        exact ha ▸ mul_pos hU hx1
      · exact hY1
    have eU : ladderU A Y a (1 - Y) = U := by
      unfold ladderU A a U
      field_simp
      ring
    have eE : ladderF A Y a (1 - Y) / U = E := by
      unfold ladderF A a E U b
      field_simp
      ring
    have eX : ladderInnerShift A Y a (1 - Y) = Y + (1 - Y) * x := by
      rw [ladderInnerShift, eU]
      unfold U A a
      field_simp
      ring
    have eW : ladderOuterShift A Y a (1 - Y) = x := by
      rw [ladderOuterShift, eU]
      unfold U A
      field_simp
      ring
    have eC : (A + a + (1 - Y)) / U = 1 + (1 - Y)^2 * x / b := by
      unfold U A a
      field_simp
      ring
    have eP := ladderNumeratorOnePair_radial d Y x hb.ne'
    have hweight := ladderLineRadial_weight d l hY hx hu hg
    dsimp only at hweight
    have hpowU : (U : ℂ) ^ (-(d / 2) - 11 * l) =
        ((U : ℂ)^2)⁻¹ * (U : ℂ) ^ (ladderEpsilon d - 11 * l) := by
      rw [show -(d / 2) - 11 * l = -((2 : ℕ) : ℂ) + (ladderEpsilon d - 11 * l) by
        unfold ladderEpsilon; push_cast; ring,
        cpow_add _ _ (ofReal_ne_zero.mpr hU.ne'), cpow_neg, cpow_natCast]
    have hK : ladderRadialGate l r u = (g : ℂ) * (g : ℂ) ^ (8 * l) := by
      rw [ladderRadialGate, ite_eq_left h, cpow_add _ _ (ofReal_ne_zero.mpr hg.ne'), cpow_one]
    have hGG := ladderLineGraph_factor d l hz
    dsimp only [z, Matrix.cons_val] at hGG
    rw [eX, eW, eU, eE, eC, hpowU] at hGG
    rw [show Y + (1 - Y) = 1 by ring, one_div] at hGG
    have hcommon : ladderLineIndexWeight l z *
        (U : ℂ) ^ (ladderEpsilon d - 11 * l) * (E : ℂ) ^ (-2 * ladderEpsilon d - 6 * l) =
      ladderCommonRadial d l Y x u * (1 + (u : ℂ)) ^ (-2 * ladderEpsilon d - 6 * l) *
        (g : ℂ) ^ (8 * l) := by
      simpa only [z, hA, ha, U, E, b] using hweight
    have hcov1 : (U : ℝ)⁻¹ = x / b := by unfold U; field_simp
    have hcov2 : (1 - Y) / U = (1 - Y) * x / b := by unfold U; field_simp
    rw [hcov1, hcov2, eP] at hGG
    have hfac (j : ℕ) :
        (1 + (u : ℂ)) ^ (-2 * ladderEpsilon d - 6 * l) / (1 + (u : ℂ)) ^ j =
          ladderPowerRadial d l u j := by
      rw [← cpow_natCast]
      simp only [ladderPowerRadial]
      rw [show -(j : ℂ) - 2 * ladderEpsilon d - 6 * l =
        (-2 * ladderEpsilon d - 6 * l) - j by ring, cpow_sub _ (j : ℂ) (by
          rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.mpr (by positivity))]
    unfold ladderToRadial
    dsimp only
    rw [ite_eq_left h]
    change (↑(Y ^ 2 / x * (b / x ^ 2)) : ℂ) * ladderLineGraph d l z = _
    let J : ℝ := Y ^ 2 / x * (b / x ^ 2)
    let C : ℂ := (J : ℂ) * (A : ℂ) * Y * ((U : ℂ) ^ 2)⁻¹
    let W := ladderLineIndexWeight l z *
      (U : ℂ) ^ (ladderEpsilon d - 11 * l) * (E : ℂ) ^ (-2 * ladderEpsilon d - 6 * l)
    let N := ladderNumeratorNoPair d (Y + (1 - Y) * x) x
    let P := ladderUVPoly d x
    let Q := ladderInverseRadialPoly d Y x
    let e := ladderEpsilon d
    have hgraph : (J : ℂ) * ladderLineGraph d l z =
        W * (Gamma (2 + 2 * e + 6 * l) * N * (C / (E : ℂ) ^ 2) +
          Gamma (1 + 2 * e + 6 * l) * (P + Q / (b : ℂ)) * (C * ((x : ℂ) / 2) / E)) := by
      rw [hGG]
      dsimp only [W, C, e, N, P, Q]
      ring
    have hrat0 : C / (E : ℂ)^2 =
        (g : ℂ) / ((x : ℂ) * Y * (1 + (u : ℂ))^2) := by
      unfold C J U E
      rw [hA]
      unfold b
      push_cast
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
      have hy' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
      have hpu : 1 + (u : ℂ) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.mpr (by positivity)
      field_simp
    have hrat1 : C * ((x : ℂ) / 2) / E =
        (g : ℂ) * Y / (2 * (1 + (u : ℂ))) := by
      unfold C J U E
      rw [hA]
      unfold b
      push_cast
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
      have hy' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
      have hpu : 1 + (u : ℂ) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.mpr (by positivity)
      field_simp
    have hQ : Q / (b : ℂ) = (x : ℂ) * Q / ((Y : ℂ)^2 * u) := by
      unfold b
      push_cast
      have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
      field_simp
    rw [hgraph, hrat0, hrat1, hQ, show W = _ from hcommon]
    unfold ladderBulkRadial
    dsimp only
    rw [hK, ← hfac, ← hfac]
    dsimp only [e, N, P, Q]
    have hpu : 1 + (u : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add]
      exact ofReal_ne_zero.mpr (by positivity)
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    have hY' : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    field_simp
  · simp only [ladderToRadial, ladderBulkRadial, ladderRadialGate, r, ite_eq_right h,
      zero_mul, mul_zero, zero_div, add_zero]

/-- In the common convergence region the line value is the remainder with its two faces. -/
theorem ladderLineValue_eq_subtractions {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) (hc : 2 * |d.re - 4| < l.re) :
    ladderLineValue d l = ladderRadialIntegral d l +
      ladderUVFaceValue d l + ladderOuterFaceValue d l := by
  have hnorm : ‖d - 4‖ ≤ 1 / 50 := by
    rw [show d - 4 = -2 * ladderEpsilon d by unfold ladderEpsilon; ring, norm_mul]
    norm_num
    linarith
  have hre : |d.re - 4| < 1 / 4 := by
    have h := abs_re_le_norm (d - 4)
    simp only [sub_re, re_ofNat] at h
    linarith
  obtain ⟨hi, hv⟩ := ladderLineValue_eq_projective hre hc
  have hr := integrable_ladderRadialRemainder hd hl
  have hu := ladderUVFace_integrable hd hl hc
  have ht := ladderOuterFace_integrable hd hl hc
  have he : (fun p : ℝ × ℝ × ℝ => ladderToRadial (ladderLineGraph d l) p.1 p.2.1 p.2.2)
      =ᵐ[ladderRadialMeasure] (fun p => ladderRadialRemainder d l p.1 p.2.1 p.2.2 +
        ladderUVFace d l p.1 p.2.1 p.2.2 + ladderOuterFace d l p.1 p.2.1 p.2.2) := by
    filter_upwards [ae_ladderRadialMeasure] with p hp
    exact ladderToRadial_eq_subtractions d l hp.1 hp.2.1 hp.2.2
  have ho := ((hr.add hu).add ht).congr he.symm
  have hs := QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex (1 : Fin 3)
  have hi' : IntegrableOn (fun y => ladderLineGraph d l
      (QED.Integration.Feynman.simplexPoint y)) (QED.Integration.Feynman.simplexSet 3) := by
    rw [IntegrableOn, Measure.restrict_congr_set hs]
    exact hi
  rw [hv, ← setIntegral_congr_set hs,
    integral_ladderToRadial _ (measurable_ladderLineGraph d l) (ladderLineGraph_homogeneous d l)
      hi' ho, integral_congr_ae he]
  have hru : Integrable (fun p : ℝ × ℝ × ℝ => ladderRadialRemainder d l p.1 p.2.1 p.2.2 +
      ladderUVFace d l p.1 p.2.1 p.2.2) ladderRadialMeasure := hr.add hu
  rw [integral_add hru ht, integral_add hr hu,
    ladderUVFace_integral hd hl hc, ladderOuterFace_integral hd hl hc]
  rfl

end QED.DimReg.LadderBridge
