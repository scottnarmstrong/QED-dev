/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleLogSq

/-!
# Set (e), master I₄: squared logarithms of fractional-linear arguments

A fractional-linear substitution sends a single pole to a difference of two
poles. If either pole is sent to infinity, only the other term survives.
Polarization then gives a primitive for a product of two affine logarithms.
-/

@[expose] public section

open MeasureTheory Set Real Filter

namespace QED.ThreeLoopE

/-- A primitive of a squared fractional-linear logarithm over a simple pole. -/
noncomputable def i4LogSqRatioPolePrim (a b c d e s : ℝ) : ℝ :=
  let v := (a + b * s) / (c + d * s)
  if b * c - a * d = 0 then
    log (if d = 0 then a / c else b / d) ^ 2 * log (s - e)
  else if d = 0 then i4LogSqPolePrim ((a + b * e) / c) v
  else if c + d * e = 0 then -i4LogSqPolePrim (b / d) v
  else i4LogSqPolePrim ((a + b * e) / (c + d * e)) v - i4LogSqPolePrim (b / d) v

private theorem i4_ratio_constant {a b c d s : ℝ}
    (hV : c + d * s ≠ 0) (h : b * c - a * d = 0) :
    (a + b * s) / (c + d * s) = if d = 0 then a / c else b / d := by
  by_cases hd : d = 0
  · subst d
    simp only [zero_mul, add_zero, ite_true] at hV ⊢
    have hc : b * c = 0 := by simpa only [mul_zero, sub_zero] using h
    rw [(mul_eq_zero.mp hc).resolve_right hV, zero_mul, add_zero]
  · rw [ite_eq_right hd]
    apply (div_eq_div_iff hV hd).2
    linear_combination -h

private theorem i4_ratio_pole_algebra {D V E d s e : ℝ}
    (hD : D ≠ 0) (hV : V ≠ 0) (_hE : E ≠ 0) (_hd : d ≠ 0) (he : s ≠ e)
    (hv : V = E + d * (s - e)) :
    1 / (D * (s - e) / (V * E)) * (D / V ^ 2) -
      1 / (-D / (d * V)) * (D / V ^ 2) = 1 / (s - e) := by
  field_simp [sub_ne_zero.mpr he]
  linear_combination -hv

theorem i4_hasDerivAt_log_sq_ratio_pole {a b c d e s : ℝ}
    (hU : 0 < a + b * s) (hV : 0 < c + d * s) (he : s ≠ e) :
    HasDerivAt (i4LogSqRatioPolePrim a b c d e)
      (log ((a + b * s) / (c + d * s)) ^ 2 / (s - e)) s := by
  let v (t : ℝ) := (a + b * t) / (c + d * t)
  let D := b * c - a * d
  let E := c + d * e
  let V := c + d * s
  have hv : 0 < v s := div_pos hU hV
  have hV0 : V ≠ 0 := hV.ne'
  by_cases hD : D = 0
  · have eq := i4_ratio_constant (a := a) (b := b) hV0 hD
    have ev : v s = if d = 0 then a / c else b / d := eq
    have h := ((((hasDerivAt_id' s).sub_const e).log (sub_ne_zero.mpr he)).const_mul
      (log (if d = 0 then a / c else b / d) ^ 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · change _ = log (v s) ^ 2 / (s - e)
      rw [ev]
      simp only [div_eq_mul_inv, one_mul]
    · simp [i4LogSqRatioPolePrim, D, hD]
  have hU' := ((hasDerivAt_id' s).const_mul b).const_add a
  have hV' := ((hasDerivAt_id' s).const_mul d).const_add c
  have hv' : HasDerivAt v (D / V ^ 2) s := by
    refine (hU'.div hV' hV0).congr_deriv ?_
    simp only [mul_one]
    congr 1
    unfold D
    ring
  by_cases hd : d = 0
  · subst d
    have hc : c ≠ 0 := by simpa [V] using hV0
    have hb : b ≠ 0 := by
      intro h
      exact hD (by simp [D, h])
    have hvEq : v s - (a + b * e) / c = (b / c) * (s - e) := by
      unfold v
      simp only [zero_mul, add_zero]
      field_simp
      ring
    have hne : v s ≠ (a + b * e) / c :=
      sub_ne_zero.mp (hvEq ▸ mul_ne_zero (div_ne_zero hb hc) (sub_ne_zero.mpr he))
    have h := (i4_hasDerivAt_log_sq_pole_prim hv hne).comp s hv'
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · change _ = log (v s) ^ 2 / (s - e)
      rw [hvEq]
      have hzero : (s - e) ≠ 0 := sub_ne_zero.mpr he
      simp only [D, V, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp
    · simp [i4LogSqRatioPolePrim, hb, hc, v]
  · have hv₂ : v s - b / d = -D / (d * V) := by
      change (a + b * s) / V - b / d = _
      rw [div_sub_div _ _ hV0 hd, mul_comm V d]
      congr 1
      unfold D V
      ring
    have hp₂ : v s ≠ b / d :=
      sub_ne_zero.mp (hv₂ ▸ div_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero hd hV0))
    have h₂ := (i4_hasDerivAt_log_sq_pole_prim hv hp₂).comp s hv'
    by_cases hE : E = 0
    · refine (h₂.neg.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      · change _ = log (v s) ^ 2 / (s - e)
        rw [hv₂]
        have eV : V = d * (s - e) := by unfold V; dsimp [E] at hE; linarith
        rw [eV]
        field_simp [sub_ne_zero.mpr he]
      · simp [i4LogSqRatioPolePrim, D, hD, hd, E, hE, v, Function.comp_def]
    · have hv₁ : v s - (a + b * e) / E = D * (s - e) / (V * E) := by
        change (a + b * s) / V - (a + b * e) / E = _
        rw [div_sub_div _ _ hV0 hE]
        congr 1
        unfold D E V
        ring
      have hp₁ : v s ≠ (a + b * e) / E :=
        sub_ne_zero.mp (hv₁ ▸ div_ne_zero (mul_ne_zero hD (sub_ne_zero.mpr he))
          (mul_ne_zero hV0 hE))
      have h₁ := (i4_hasDerivAt_log_sq_pole_prim hv hp₁).comp s hv'
      refine ((h₁.sub h₂).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      · change _ = log (v s) ^ 2 / (s - e)
        rw [hv₁, hv₂]
        have eV : V = E + d * (s - e) := by unfold V E; ring
        have h := i4_ratio_pole_algebra hD hV0 hE hd he eV
        simp only [div_eq_mul_inv, one_mul] at h ⊢
        linear_combination log (v s) ^ 2 * h
      · simp [i4LogSqRatioPolePrim, v, D, hD, hd, E, hE, Function.comp_def]

/-- A product of two positive affine logarithms divided by a simple pole. -/
noncomputable def i4LogProductPolePrim (a b c d e s : ℝ) : ℝ :=
  (i4LogSqRatioPolePrim a b 1 0 e s + i4LogSqRatioPolePrim c d 1 0 e s -
    i4LogSqRatioPolePrim a b c d e s) / 2

theorem i4_hasDerivAt_log_product_pole {a b c d e s : ℝ}
    (hU : 0 < a + b * s) (hV : 0 < c + d * s) (he : s ≠ e) :
    HasDerivAt (i4LogProductPolePrim a b c d e)
      (log (a + b * s) * log (c + d * s) / (s - e)) s := by
  have h1 := i4_hasDerivAt_log_sq_ratio_pole (c := 1) (d := 0) hU (by simp) he
  have h2 := i4_hasDerivAt_log_sq_ratio_pole (c := 1) (d := 0) hV (by simp) he
  have h3 := i4_hasDerivAt_log_sq_ratio_pole hU hV he
  refine (((h1.add h2).sub h3).div_const 2).congr_deriv ?_
  simp only [zero_mul, add_zero, div_one, log_div hU.ne' hV.ne']
  ring

end QED.ThreeLoopE

end
