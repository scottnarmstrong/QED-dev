/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AffineLogPrimitive
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Affine logarithms at higher poles

Integration by parts reduces a higher-order logarithmic pole to a
finite recurrence of rational partial fractions. The coincident case
has a single elementary expression.
-/

public section

open Real Filter Topology

namespace QED.ThreeLoopE

/-- Primitive of the reciprocal power of order `n+1`. -/
@[expose] noncomputable def i1ReciprocalPowerPrimitive (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then log (x-b) else (x-b)^(-(n : ℤ))/(-(n : ℝ))

/-- Derivative of the elementary reciprocal-power primitive. -/
theorem hasDerivAt_i1ReciprocalPowerPrimitive (n : ℕ) {b x : ℝ} (hb : x ≠ b) :
    HasDerivAt (i1ReciprocalPowerPrimitive b n) ((x-b)^(-(n : ℤ)-1)) x := by
  have H := (hasDerivAt_id' x).sub_const b
  have hx := sub_ne_zero.mpr hb
  by_cases hn : n = 0
  · subst n
    change HasDerivAt (fun y => log (y-b)) _ x
    simpa [zpow_neg_one,one_div] using H.log hx
  · have h := ((hasDerivAt_zpow (-(n : ℤ)) (x-b) (Or.inl hx)).comp x H).div_const (-(n : ℝ))
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
    · push_cast
      field_simp [hn']
    · filter_upwards with y
      simp [i1ReciprocalPowerPrimitive,hn]

/-- Primitive of the product of a simple pole at `a` with `n` poles at `b`. -/
@[expose] noncomputable def i1AffinePolePairPrimitive (a b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => log (x-a)
  | n+1 => fun x =>
    (i1ReciprocalPowerPrimitive b n x - i1AffinePolePairPrimitive a b n x)/(b-a)

/-- The rational recursion integrates the product of the two pole factors. -/
theorem hasDerivAt_i1AffinePolePairPrimitive {a b x : ℝ}
    (hab : a ≠ b) (ha : x ≠ a) (hb : x ≠ b) (n : ℕ) :
    HasDerivAt (i1AffinePolePairPrimitive a b n) ((x-b)^(-(n : ℤ))/(x-a)) x := by
  induction n with
  | zero =>
    simpa [i1AffinePolePairPrimitive] using ((hasDerivAt_id' x).sub_const a).log
      (sub_ne_zero.mpr ha)
  | succ n ih =>
    have H := ((hasDerivAt_i1ReciprocalPowerPrimitive n hb).sub ih).div_const (b-a)
    refine H.congr_deriv ?_
    rw [show -((n+1 : ℕ) : ℤ) = -(n : ℤ)-1 by push_cast; ring]
    simp only [zpow_sub₀ (sub_ne_zero.mpr hb),zpow_one]
    field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr (Ne.symm hab)]
    ring

/-- The order-`n+2` logarithmic pole has an elementary primitive. -/
@[expose] noncomputable def i1AffineLogHighPolePrimitive (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let m := (n : ℝ)+1
  if a = b then (x-b)^(-(n : ℤ)-1)*(log (x-b)+1/m)/(-m) else
    ((x-b)^(-(n : ℤ)-1)*log (x-a) - i1AffinePolePairPrimitive a b (n+1) x)/(-m)

/-- The higher-pole primitive works away from the pole and the logarithmic zero. -/
theorem hasDerivAt_i1AffineLogHighPolePrimitive {a b x : ℝ} (n : ℕ) (ha : x ≠ a) (hb : x ≠ b) :
    HasDerivAt (i1AffineLogHighPolePrimitive a b n)
      (log (x-a)*(x-b)^(-(n : ℤ)-2)) x := by
  have hB := sub_ne_zero.mpr hb
  have hQ := (hasDerivAt_zpow (-(n : ℤ)-1) (x-b) (Or.inl hB)).comp x
    ((hasDerivAt_id' x).sub_const b)
  have hL := ((hasDerivAt_id' x).sub_const a).log (sub_ne_zero.mpr ha)
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  by_cases hab : a = b
  · subst a
    have H := (hQ.mul (hL.add_const (1/((n : ℝ)+1)))).div_const (-((n : ℝ)+1))
    refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      rw [show -(n : ℤ)-1-1 = -(n : ℤ)-2 by ring]
      rw [show -(n : ℤ)-1 = (-(n : ℤ)-2)+1 by ring, zpow_add₀ hB, zpow_one]
      push_cast
      field_simp [hn,hB]
      ring
    · filter_upwards with y
      simp [i1AffineLogHighPolePrimitive]
  · have hJ := hasDerivAt_i1AffinePolePairPrimitive hab ha hb (n+1)
    have H := ((hQ.mul hL).sub hJ).div_const (-((n : ℝ)+1))
    refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply]
      rw [show -(n : ℤ)-1-1 = -(n : ℤ)-2 by ring,
        show -((n+1 : ℕ) : ℤ) = -(n : ℤ)-1 by push_cast; ring]
      push_cast
      field_simp [hn,sub_ne_zero.mpr ha]
      ring
    · filter_upwards with y
      simp [i1AffineLogHighPolePrimitive,hab]

end QED.ThreeLoopE
