/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.PowerSeries.Basic
public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The cancellation of the vertex and wave function counterterms
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open PowerSeries (X mk coeff constantCoeff)
open scoped BigOperators Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The unit sequence represents the constant series one. -/
theorem mk_unit : mk unitCoefficients = 1 := by
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, unitCoefficients]

/-- Convolution is multiplication of formal power series. -/
theorem mk_conv (a b : Coefficients) : mk (convolution a b) = mk a * mk b := by
  apply PowerSeries.ext
  intro i
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, convolution,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The recursive sequence powers agree with formal power series powers. -/
private theorem mk_power (a : Coefficients) (n : ℕ) : mk (convolutionPower a n) = mk a ^ n := by
  induction n with
  | zero => rw [convolutionPower, mk_unit, pow_zero]
  | succ n ih => rw [convolutionPower, mk_conv, ih, pow_succ']

/-- Multiplying the five-term geometric reciprocal by its input leaves a fifth power. -/
theorem mul_mk_recip (a : Coefficients) :
    mk a * mk (reciprocal a) = 1 - (1 - mk a) ^ 5 := by
  have hbase : mk (unitCoefficients - a) = 1 - mk a := by
    rw [← mk_unit]
    apply PowerSeries.ext
    intro i
    simp only [map_sub, PowerSeries.coeff_mk, Pi.sub_apply]
  have hsum : mk (reciprocal a) = ∑ j ∈ Finset.range 5, (1 - mk a) ^ j := by
    apply PowerSeries.ext
    intro i
    simp only [PowerSeries.coeff_mk, reciprocal, Finset.sum_apply, map_sum, ← hbase, ← mk_power]
  rw [hsum]
  simpa only [sub_sub_cancel] using mul_neg_geom_sum (1 - mk a) 5

/-- Under `Lower`, the coefficients of `Z` and `K` agree below degree three. -/
private theorem X_cubed_dvd_difference (D : Ct) (lower : HasLowerWard D) :
    (X : PowerSeries ℂ) ^ 3 ∣ mk (vertexSeries D) - mk (kineticSeries D) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero]
  by_cases h : i = 0
  · subst i
    simp [vertexSeries, kineticSeries, countertermCoeff, Pi.add_apply]
  · simp [vertexSeries, kineticSeries, countertermCoeff, Pi.add_apply, h,
      lower (i - 1) (by omega : i - 1 ≤ 1)]

/-- The ratio differs from one by a cubic whose leading coefficient is `mismatch D`. -/
private theorem ratio_factor (D : Ct) (lower : HasLowerWard D) :
    ∃ t : PowerSeries ℂ, mk (convolution (vertexSeries D) (reciprocal (kineticSeries D))) = 1 +
        X ^ 3 * t ∧
      constantCoeff t = wardDefect D := by
  let z := mk (vertexSeries D)
  let k := mk (kineticSeries D)
  let r := mk (reciprocal (kineticSeries D))
  have hk : constantCoeff k = 1 := by
    simp [k, PowerSeries.constantCoeff_mk, kineticSeries, unitCoefficients, countertermCoeff,
        Pi.add_apply]
  have hkr : k * r = 1 - (1 - k) ^ 5 := mul_mk_recip (kineticSeries D)
  have hx : (X : PowerSeries ℂ) ∣ 1 - k := by
    simp [PowerSeries.X_dvd_iff, hk]
  obtain ⟨v, hv⟩ := pow_dvd_pow_of_dvd hx 5
  obtain ⟨w, hw⟩ := X_cubed_dvd_difference D lower
  have hw0 : constantCoeff w = wardDefect D := by
    have hshift : coeff 3 (X ^ 3 * w) = coeff 0 w := PowerSeries.coeff_X_pow_mul w 3 0
    have h := congrArg (coeff (R := ℂ) 3) hw
    simpa only [map_sub, PowerSeries.coeff_mk, hshift, wardDefect,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  have hr : constantCoeff r = 1 := by
    have h := congrArg (constantCoeff (R := ℂ)) hkr
    simpa [hk] using h
  refine ⟨w * r - X ^ 2 * v, ?_, ?_⟩
  · rw [mk_conv]
    change z * r = _
    calc
      z * r = k * r + (z - k) * r := by ring
      _ = 1 + X ^ 3 * (w * r - X ^ 2 * v) := by
        change z - k = X ^ 3 * w at hw
        rw [hkr, hv, hw]
        ring
  · simp [hw0, hr]

/-- Each copy of the ratio adds one mismatch to the cubic coefficient. -/
private theorem ratio_power_factor (D : Ct) (lower : HasLowerWard D) (n : ℕ) :
    ∃ t : PowerSeries ℂ,
      mk (convolutionPower (convolution (vertexSeries D) (reciprocal (kineticSeries D))) n) = 1 +
          X ^ 3 * t ∧
      constantCoeff t = (n : ℂ) * wardDefect D := by
  obtain ⟨q, hq, hq0⟩ := ratio_factor D lower
  induction n with
  | zero => exact ⟨0, by simp [mk_power], by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, ht0⟩ := ih
    refine ⟨q + t + X ^ 3 * q * t, ?_, ?_⟩
    · rw [convolutionPower, mk_conv, hq, ht]
      ring
    · simp [hq0, ht0, Nat.cast_succ]
      ring

/-- A cubic term contributes through degree three only via the constant coefficients. -/
private theorem coeff_mul_cubic (a b t : PowerSeries ℂ) {i : ℕ} (hi : i ≤ 3) :
    coeff i (a * ((1 + X ^ 3 * t) * b)) =
      coeff i (a * b) +
        if i = 3 then constantCoeff a * constantCoeff t * constantCoeff b else 0 := by
  have h : a * ((1 + X ^ 3 * t) * b) = a * b + X ^ 3 * (a * t * b) := by ring
  rw [h, map_add, PowerSeries.coeff_X_pow_mul']
  by_cases he : i = 3
  · subst i
    simp
  · have hl : ¬3 ≤ i := by omega
    simp [he, hl]

/-- The vertex factor has constant coefficient one. -/
private theorem constant_Z (D : Ct) : constantCoeff (mk (vertexSeries D)) = 1 := by
  simp [PowerSeries.constantCoeff_mk, vertexSeries, unitCoefficients, countertermCoeff,
      Pi.add_apply]

/-- An insertion contributes to the constant coefficient only for the zeroth power. -/
private theorem constant_power_H (D : Ct) (j : ℕ) :
    constantCoeff (mk (convolutionPower (massSeries D) j)) = if j = 0 then 1 else 0 := by
  have hH : constantCoeff (mk (massSeries D)) = 0 := by
    rw [massSeries, mk_conv, map_mul]
    simp [PowerSeries.constantCoeff_mk, insertionSeries, countertermCoeff, Pi.sub_apply]
  rw [mk_power, map_pow, hH]
  by_cases hj : j = 0 <;> simp [hj]

/-- If `δ₁ = δ₂` at the first two levels, the vertices and lines cancel, up to the difference at
the third level. -/
theorem chainWeight_eq : ChainWeightEq := by
  intro D lower n k d hd
  obtain ⟨t, ht, ht0⟩ := ratio_power_factor D lower n
  have h := coeff_mul_cubic (mk (vertexSeries D)) (mk (convolutionPower (massSeries D) k)) t hd
  simp only [← ht, ← mk_conv, PowerSeries.coeff_mk, constant_Z, ht0, constant_power_H,
    one_mul] at h
  by_cases hd' : d = 3 <;> by_cases hk : k = 0 <;> simpa [chainWeight, hd', hk] using h

/-- If `δ₁ = δ₂` at the first two levels, the vertices and lines of a side cancel, up to the
difference at the third level. -/
theorem sideWeight_eq : SideWeightEq := by
  intro D lower n j i hi
  obtain ⟨t, ht, ht0⟩ := ratio_power_factor D lower n
  have h := coeff_mul_cubic 1 (mk (convolutionPower (massSeries D) j)) t hi
  simp only [← ht, one_mul, ← mk_conv, PowerSeries.coeff_mk, map_one, ht0,
    constant_power_H] at h
  by_cases hi' : i = 3 <;> by_cases hj : j = 0 <;> simpa [sideWeight, hi', hj] using h

end

end QED.FourLoop.GroupV.Link
