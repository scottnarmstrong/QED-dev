/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPrimitive
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Second photon slice of the triple-cross period

Centering the four affine factors at the zero of the numerator gives
strictly positive intercepts, including when that zero lies outside the ray.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- Affine coefficients in y₅ of the slope of U in y₆. -/
@[expose] def i1RawA (y : Fin 8 → ℝ) : ℝ × ℝ :=
  (
  y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 0 * y 7 + y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 1 * y 7 +
    y 2 * y 3 + y 2 * y 4 + y 2 * y 7,
  y 2 + y 3 + y 4 + y 7)

/-- Affine coefficients in y₅ of the intercept of U in y₆. -/
@[expose] def i1RawB (y : Fin 8 → ℝ) : ℝ × ℝ :=
  (
  y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 * y 7 + y 0 * y 2 * y 4 + y 0 *
    y 2 * y 7 + y 0 * y 3 * y 4 + y 0 * y 3 * y 7 + y 1 * y 2 * y 3 + y 1 * y 3 * y 4 + y 1 * y 3
    * y 7 + y 2 * y 3 * y 4 + y 2 * y 3 * y 7,
  y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 1 * y 7 + y 2 * y 4 + y 2 * y 7 + y 3 * y 4 + y 3 * y 7)

/-- Affine coefficients in y₅ of the slope of F in y₆. -/
@[expose] def i1RawC (y : Fin 8 → ℝ) : ℝ × ℝ :=
  (
  y 0 ^ 2 * y 2 + y 0 ^ 2 * y 3 + y 0 ^ 2 * y 4 + y 0 ^ 2 * y 7 + 2 * y 0 * y 1 * y 2 + 2 * y 0 *
    y 1 * y 3 + 2 * y 0 * y 1 * y 4 + 2 * y 0 * y 1 * y 7 + y 0 * y 2 ^ 2 + 2 * y 0 * y 2 * y 3 +
    2 * y 0 * y 2 * y 4 + 2 * y 0 * y 2 * y 7 + y 0 * y 3 ^ 2 + 2 * y 0 * y 3 * y 4 + y 0 * y 4 ^
    2 + y 1 ^ 2 * y 2 + y 1 ^ 2 * y 3 + y 1 ^ 2 * y 4 + y 1 ^ 2 * y 7 + y 1 * y 2 ^ 2 + 2 * y 1 *
    y 2 * y 3 + 2 * y 1 * y 2 * y 4 + 2 * y 1 * y 2 * y 7 + y 1 * y 3 ^ 2 + 2 * y 1 * y 3 * y 4 +
    y 1 * y 4 ^ 2 + y 2 ^ 2 * y 3 + y 2 ^ 2 * y 4 + y 2 ^ 2 * y 7 + y 2 * y 3 ^ 2 + 2 * y 2 * y 3
    * y 4 + y 2 * y 4 ^ 2,
  y 2 ^ 2 + 2 * y 2 * y 3 + 2 * y 2 * y 4 + y 3 ^ 2 + 2 * y 3 * y 4 + y 4 ^ 2)

/-- Affine coefficients in y₅ of the intercept of F in y₆. -/
@[expose] def i1RawD (y : Fin 8 → ℝ) : ℝ × ℝ :=
  (
  y 0 ^ 2 * y 1 * y 2 + y 0 ^ 2 * y 1 * y 3 + y 0 ^ 2 * y 1 * y 4 + y 0 ^ 2 * y 1 * y 7 + y 0 ^ 2
    * y 2 * y 4 + y 0 ^ 2 * y 2 * y 7 + y 0 ^ 2 * y 3 * y 4 + y 0 ^ 2 * y 3 * y 7 + y 0 * y 1 ^ 2
    * y 2 + y 0 * y 1 ^ 2 * y 3 + y 0 * y 1 ^ 2 * y 4 + y 0 * y 1 ^ 2 * y 7 + y 0 * y 1 * y 2 ^ 2
    + 2 * y 0 * y 1 * y 2 * y 3 + 2 * y 0 * y 1 * y 2 * y 4 + 2 * y 0 * y 1 * y 2 * y 7 + y 0 * y
    1 * y 3 ^ 2 + 4 * y 0 * y 1 * y 3 * y 4 + 2 * y 0 * y 1 * y 3 * y 7 + y 0 * y 1 * y 4 ^ 2 + y
    0 * y 2 ^ 2 * y 4 + y 0 * y 2 ^ 2 * y 7 + 2 * y 0 * y 2 * y 3 * y 4 + 2 * y 0 * y 2 * y 3 * y
    7 + y 0 * y 2 * y 4 ^ 2 + y 0 * y 3 ^ 2 * y 4 + y 0 * y 3 ^ 2 * y 7 + y 0 * y 3 * y 4 ^ 2 + y
    1 ^ 2 * y 2 * y 3 + y 1 ^ 2 * y 3 * y 4 + y 1 ^ 2 * y 3 * y 7 + y 1 * y 2 ^ 2 * y 3 + y 1 * y
    2 * y 3 ^ 2 + 2 * y 1 * y 2 * y 3 * y 4 + 2 * y 1 * y 2 * y 3 * y 7 + y 1 * y 3 ^ 2 * y 4 + y
    1 * y 3 ^ 2 * y 7 + y 1 * y 3 * y 4 ^ 2 + y 2 ^ 2 * y 3 * y 4 + y 2 ^ 2 * y 3 * y 7 + y 2 * y
    3 ^ 2 * y 4 + y 2 * y 3 ^ 2 * y 7 + y 2 * y 3 * y 4 ^ 2,
  y 1 ^ 2 * y 2 + y 1 ^ 2 * y 3 + y 1 ^ 2 * y 4 + y 1 ^ 2 * y 7 + y 1 * y 2 ^ 2 + 2 * y 1 * y 2 *
    y 3 + 2 * y 1 * y 2 * y 4 + 2 * y 1 * y 2 * y 7 + y 1 * y 3 ^ 2 + 2 * y 1 * y 3 * y 4 + 2 * y
    1 * y 3 * y 7 + y 1 * y 4 ^ 2 + y 2 ^ 2 * y 4 + y 2 ^ 2 * y 7 + 2 * y 2 * y 3 * y 4 + 2 * y 2
    * y 3 * y 7 + y 2 * y 4 ^ 2 + y 3 ^ 2 * y 4 + y 3 ^ 2 * y 7 + y 3 * y 4 ^ 2)

/-- Affine coefficients in y₅ of the numerator in y₆. -/
@[expose] def i1RawQ (y : Fin 8 → ℝ) : ℝ × ℝ :=
  (
  -y 0 * y 2 * y 4 + y 0 * y 3 * y 7 + y 1 * y 2 * y 3 + y 1 * y 3 * y 7 + y 2 * y 3 * y 7,
  y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 1 * y 7 + y 2 * y 7 + y 3 * y 7)

/-- The first factor in the centered denominator coefficients. -/
@[expose] def i1CenterFactor1 (y : Fin 8 → ℝ) : ℝ :=
  y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 1 * y 7 + y 2 * y 4 + y 2 * y 7

/-- The second factor in the centered denominator coefficients. -/
@[expose] def i1CenterFactor2 (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 2 + y 0 * y 3 + y 0 * y 4 + y 0 * y 7 + y 1 * y 2 + y 1 * y 3 + y 1 * y 4 + y 1 * y 7 +
    y 2 * y 7

/-- Factor the centered intercept for affine form A. -/
theorem i1RawA_center_factor (y : Fin 8 → ℝ) :
    (i1RawA y).1 * (i1RawQ y).2 - (i1RawA y).2 * (i1RawQ y).1 =
      i1CenterFactor1 y * i1CenterFactor2 y := by
  unfold i1RawA i1RawQ i1CenterFactor1 i1CenterFactor2
  dsimp only
  ring

/-- The third factor in the centered denominator coefficients. -/
@[expose] def i1CenterFactor3 (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 * y 7 + y 0 * y 2 * y 4 + y 0 *
    y 2 * y 7 + y 0 * y 3 * y 4 + y 0 * y 3 * y 7 + y 1 * y 3 * y 4

/-- Factor the centered intercept for affine form B. -/
theorem i1RawB_center_factor (y : Fin 8 → ℝ) :
    (i1RawB y).1 * (i1RawQ y).2 - (i1RawB y).2 * (i1RawQ y).1 =
      i1CenterFactor1 y * i1CenterFactor3 y := by
  unfold i1RawB i1RawQ i1CenterFactor1 i1CenterFactor3
  dsimp only
  ring

/-- The fourth factor in the centered denominator coefficients. -/
@[expose] def i1CenterFactor4 (y : Fin 8 → ℝ) : ℝ :=
  y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 1 * y 7 + y 0 * y 2 * y 7 + y 0 *
    y 3 * y 7 + y 1 ^ 2 * y 2 + y 1 ^ 2 * y 3 + y 1 ^ 2 * y 4 + y 1 ^ 2 * y 7 + y 1 * y 2 ^ 2 + 2
    * y 1 * y 2 * y 3 + 2 * y 1 * y 2 * y 4 + 2 * y 1 * y 2 * y 7 + y 1 * y 3 ^ 2 + 2 * y 1 * y 3
    * y 4 + y 1 * y 3 * y 7 + y 1 * y 4 ^ 2 + y 2 ^ 2 * y 4 + y 2 ^ 2 * y 7 + y 2 * y 3 * y 4 + y
    2 * y 3 * y 7 + y 2 * y 4 ^ 2

/-- Factor the centered intercept for affine form C. -/
theorem i1RawC_center_factor (y : Fin 8 → ℝ) :
    (i1RawC y).1 * (i1RawQ y).2 - (i1RawC y).2 * (i1RawQ y).1 =
      i1CenterFactor2 y * i1CenterFactor4 y := by
  unfold i1RawC i1RawQ i1CenterFactor2 i1CenterFactor4
  dsimp only
  ring

/-- Factor the centered intercept for affine form D. -/
theorem i1RawD_center_factor (y : Fin 8 → ℝ) :
    (i1RawD y).1 * (i1RawQ y).2 - (i1RawD y).2 * (i1RawQ y).1 =
      i1CenterFactor3 y * i1CenterFactor4 y := by
  unfold i1RawD i1RawQ i1CenterFactor3 i1CenterFactor4
  dsimp only
  ring

private theorem i1SecondRaw_polynomials (y : Fin 8 → ℝ) (u t : ℝ) :
    let z := Function.update (Function.update y 5 u) 6 t
    i1U z = i1AffineAt (i1RawA y) u * t + i1AffineAt (i1RawB y) u ∧
    i1F z = i1AffineAt (i1RawC y) u * t + i1AffineAt (i1RawD y) u ∧
    i1Q z = i1AffineAt (i1RawQ y) u := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · norm_num [i1U, i1AffineAt, i1RawA, i1RawB, Function.update]
    ring
  · norm_num [i1F, i1AffineAt, i1RawC, i1RawD, Function.update]
    ring
  · norm_num [i1Q, i1AffineAt, i1RawQ, Function.update]
    ring

private theorem i1Second_block_resultant (a c d e f g h i : ℝ) :
    let α := a * f - c ^ 2
    let β := f * d ^ 2 - 2 * c * d * e + a * e ^ 2
    let γ := f * g ^ 2 - 2 * c * g * i + a * i ^ 2
    let δ := f * d * g - c * (d * i + e * g) + a * e * i
    let H := α * h ^ 2 - 2 * h * δ - (e * g - d * i) ^ 2
    α * H + β * γ = (α * h - δ) ^ 2 := by
  dsimp
  ring

private theorem i1SecondRaw_block (y : Fin 8 → ℝ) (u : ℝ) :
    let a := y 0 + y 1 + y 2 + u
    let h := y 1 + y 2 + y 3
    let c := y 2
    let d := y 1 + y 2
    let e := y 2 + y 3
    let f := y 2 + y 3 + y 4 + y 7
    let g := y 0 + y 1 + y 2
    let i := y 2 + y 3 + y 4
    let α := a * f - c ^ 2
    let β := f * d ^ 2 - 2 * c * d * e + a * e ^ 2
    let γ := f * g ^ 2 - 2 * c * g * i + a * i ^ 2
    let δ := f * d * g - c * (d * i + e * g) + a * e * i
    let H := α * h ^ 2 - 2 * h * δ - (e * g - d * i) ^ 2
    i1AffineAt (i1RawA y) u = α ∧ i1AffineAt (i1RawB y) u = α * h - β ∧
    i1AffineAt (i1RawC y) u = γ ∧ i1AffineAt (i1RawD y) u = γ * h + H ∧
    i1AffineAt (i1RawQ y) u = α * h - δ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold i1AffineAt i1RawA
    dsimp only
    ring
  · unfold i1AffineAt i1RawB
    dsimp only
    ring
  · unfold i1AffineAt i1RawC
    dsimp only
    ring
  · unfold i1AffineAt i1RawD
    dsimp only
    ring
  · unfold i1AffineAt i1RawQ
    dsimp only
    ring

/-- The two affine Symanzik polynomials have a resultant equal to the numerator squared. -/
theorem i1SecondRaw_det (y : Fin 8 → ℝ) (u : ℝ) :
    i1AffineAt (i1RawA y) u * i1AffineAt (i1RawD y) u -
      i1AffineAt (i1RawB y) u * i1AffineAt (i1RawC y) u = i1AffineAt (i1RawQ y) u ^ 2 := by
  obtain ⟨ha, hb, hc, hd, hq⟩ := i1SecondRaw_block y u
  rw [ha, hb, hc, hd, hq]
  have h := i1Second_block_resultant (y 0 + y 1 + y 2 + u) (y 2) (y 1 + y 2)
    (y 2 + y 3) (y 2 + y 3 + y 4 + y 7) (y 0 + y 1 + y 2) (y 1 + y 2 + y 3)
    (y 2 + y 3 + y 4)
  dsimp only at h
  linear_combination h

/-- Express an affine form in the coordinate given by a second affine form. -/
@[expose] noncomputable def i1Center (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 * q.2 - p.2 * q.1) / q.2, p.2 / q.2)

/-- Evaluating a centered form amounts to undoing the affine change of coordinates. -/
theorem i1Center_apply {p q : ℝ × ℝ} (hq : q.2 ≠ 0) (x : ℝ) :
    i1AffineAt (i1Center p q) x = i1AffineAt p ((x - q.1) / q.2) := by
  unfold i1Center i1AffineAt
  dsimp only
  field_simp
  ring

private theorem i1AffineAt_preimage {q : ℝ × ℝ} (hq : q.2 ≠ 0) (x : ℝ) :
    i1AffineAt q ((x - q.1) / q.2) = x := by
  unfold i1AffineAt
  field_simp
  ring

private theorem i1Center_comp {p q : ℝ × ℝ} (hq : q.2 ≠ 0) (u : ℝ) :
    i1AffineAt (i1Center p q) (i1AffineAt q u) = i1AffineAt p u := by
  rw [i1Center_apply hq]
  unfold i1AffineAt
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hq]

private theorem i1SecondCentered_det (y : Fin 8 → ℝ) (hm : (i1RawQ y).2 ≠ 0) (x : ℝ) :
    i1AffineAt (i1Center (i1RawA y) (i1RawQ y)) x *
      i1AffineAt (i1Center (i1RawD y) (i1RawQ y)) x -
    i1AffineAt (i1Center (i1RawB y) (i1RawQ y)) x *
      i1AffineAt (i1Center (i1RawC y) (i1RawQ y)) x = x ^ 2 := by
  simp only [i1Center_apply hm, i1SecondRaw_det, i1AffineAt_preimage hm]

/-- All slopes and all denominator intercepts are positive in the physical slice. -/
theorem i1Raw_positive {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2)
    (h3 : 0 < y 3) (h4 : 0 < y 4) (h7 : 0 < y 7) :
    0 < (i1RawA y).1 ∧ 0 < (i1RawA y).2 ∧ 0 < (i1RawB y).1 ∧ 0 < (i1RawB y).2 ∧
    0 < (i1RawC y).1 ∧ 0 < (i1RawC y).2 ∧ 0 < (i1RawD y).1 ∧ 0 < (i1RawD y).2 ∧
    0 < (i1RawQ y).2 := by
  unfold i1RawA i1RawB i1RawC i1RawD i1RawQ
  dsimp only
  exact ⟨by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity⟩

private theorem i1Centered_positive {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2)
    (h3 : 0 < y 3) (h4 : 0 < y 4) (h7 : 0 < y 7) (hm : 0 < (i1RawQ y).2) :
    0 < (i1Center (i1RawA y) (i1RawQ y)).1 ∧ 0 < (i1Center (i1RawB y) (i1RawQ y)).1 ∧
    0 < (i1Center (i1RawC y) (i1RawQ y)).1 ∧ 0 < (i1Center (i1RawD y) (i1RawQ y)).1 := by
  unfold i1Center
  dsimp only
  rw [i1RawA_center_factor, i1RawB_center_factor, i1RawC_center_factor, i1RawD_center_factor]
  unfold i1CenterFactor1 i1CenterFactor2 i1CenterFactor3 i1CenterFactor4
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private theorem i1Second_integral_affine (g : ℝ → ℝ) {m n : ℝ} (hm : 0 < m) :
    (∫ u in Ioi (0 : ℝ), g (m * u + n)) = m⁻¹ * ∫ x in Ioi n, g x := by
  calc
    _ = m⁻¹ • ∫ x in Ioi (m * 0), g (x + n) :=
      integral_comp_mul_left_Ioi (fun x => g (x + n)) 0 hm
    _ = _ := by
      simp only [mul_zero, smul_eq_mul]
      congr 1
      have h := (measurePreserving_add_right volume n).setIntegral_preimage_emb
        (MeasurableEquiv.addRight n).measurableEmbedding g (Ioi n)
      have hs : (fun x => x + n) ⁻¹' Ioi n = Ioi (0 : ℝ) := by
        ext x
        simp
      rwa [hs] at h

/-- The two-photon kernel on the remaining electron and photon parameters. -/
@[expose] noncomputable def i1TwoPhotonKernel (y : Fin 8 → ℝ) : ℝ :=
  let q := i1RawQ y
  (-i1SecondPrimitive (i1Center (i1RawA y) q) (i1Center (i1RawB y) q)
    (i1Center (i1RawC y) q) (i1Center (i1RawD y) q) q.1) / q.2

/-- Integrating the two photons on D₆ and D₇ in the positive orthant. -/
theorem integral_Ioi_i1TwoPhoton {y : Fin 8 → ℝ} (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2)
    (h3 : 0 < y 3) (h4 : 0 < y 4) (h7 : 0 < y 7) :
    (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      let z := Function.update (Function.update y 5 u) 6 t
      i1Q z / (i1U z * i1F z ^ 2)) = i1TwoPhotonKernel y := by
  obtain ⟨ha₀, ha₁, hb₀, hb₁, hc₀, hc₁, hd₀, hd₁, hm⟩ := i1Raw_positive h0 h1 h2 h3 h4 h7
  obtain ⟨hA, hB, hC, hD⟩ := i1Centered_positive h0 h1 h2 h3 h4 h7 hm
  let q := i1RawQ y
  let a := i1Center (i1RawA y) q
  let b := i1Center (i1RawB y) q
  let c := i1Center (i1RawC y) q
  let d := i1Center (i1RawD y) q
  have ha : 0 < a.2 := div_pos ha₁ hm
  have hb : 0 < b.2 := div_pos hb₁ hm
  have hc : 0 < c.2 := div_pos hc₁ hm
  have hd : 0 < d.2 := div_pos hd₁ hm
  have hp (p : ℝ × ℝ) (hpx : 0 < p.1) (hps : 0 < p.2) {u : ℝ} (hu : 0 ≤ u) :
      0 < i1AffineAt p u := by unfold i1AffineAt; positivity
  have hp₀ (p : ℝ × ℝ) (hpx : 0 < p.1) : 0 < i1AffineAt (i1Center p q) q.1 := by
    rw [i1Center_apply hm.ne', sub_self, zero_div, i1AffineAt, mul_zero, zero_add]
    exact hpx
  have hval := integral_Ioi_i1SecondDensity
    hA.ne' hB.ne' hC.ne' hD.ne' ha hb hc hd
    (hp₀ _ ha₀) (hp₀ _ hb₀) (hp₀ _ hc₀) (hp₀ _ hd₀) (i1SecondCentered_det y hm.ne')
  calc
    _ = ∫ u in Ioi (0 : ℝ), i1SecondDensity a b c d (q.2 * u + q.1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      calc
        _ = ∫ t in Ioi (0 : ℝ), i1AffineAt q u /
              ((i1AffineAt (i1RawA y) u * t + i1AffineAt (i1RawB y) u) *
              (i1AffineAt (i1RawC y) u * t + i1AffineAt (i1RawD y) u) ^ 2) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          obtain ⟨hU, hF, hQ⟩ := i1SecondRaw_polynomials y u t
          dsimp only
          rw [hU, hF, hQ]
        _ = i1SecondDensity a b c d (q.2 * u + q.1) := by
          rw [integral_Ioi_i1PhotonAffine (hp _ ha₀ ha₁ hu.le) (hp _ hb₀ hb₁ hu.le)
            (hp _ hc₀ hc₁ hu.le) (hp _ hd₀ hd₁ hu.le) (i1SecondRaw_det y u),
            i1SecondRaw_det y u]
          rw [show q.2 * u + q.1 = i1AffineAt q u from rfl, i1SecondDensity]
          simp only [a, b, c, d, q, i1Center_comp hm.ne']
          by_cases h : i1AffineAt (i1RawQ y) u = 0
          · simp [h]
          · field_simp [h]
    _ = q.2⁻¹ * ∫ x in Ioi q.1, i1SecondDensity a b c d x :=
      i1Second_integral_affine _ hm
    _ = i1TwoPhotonKernel y := by
      rw [hval]
      unfold i1TwoPhotonKernel
      dsimp only
      change q.2⁻¹ * -i1SecondPrimitive a b c d q.1 = -i1SecondPrimitive a b c d q.1 / q.2
      ring

end QED.ThreeLoopE
