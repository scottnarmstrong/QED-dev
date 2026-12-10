/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterPoly
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Set (e), master I₄: rational arguments of the outer dilogarithms

The logarithm and logarithmic derivative of a factored rational function
are finite sums of affine logarithms and simple poles respectively.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- A constant times a finite product of integer powers of affine factors. -/
noncomputable def i4OuterFactor (C : ℝ) (u : List (ℤ × ℝ)) (t : ℝ) : ℝ :=
  C * (u.map fun q => (t - q.2) ^ q.1).prod

/-- Real coefficients of the affine logarithms associated with the integer exponents. -/
def i4OuterFactorPowers (u : List (ℤ × ℝ)) : List (ℝ × ℝ) :=
  u.map fun q => ((q.1 : ℝ), q.2)

private theorem i4_outer_factor_cons (C : ℝ) (a : ℤ × ℝ) (u : List (ℤ × ℝ)) :
    i4OuterFactor C (a :: u) = fun t => (t - a.2) ^ a.1 * i4OuterFactor C u t := by
  funext t
  simp only [i4OuterFactor, List.map_cons, List.prod_cons]
  ring

theorem i4_outer_factor_ne_zero {C t : ℝ} {u : List (ℤ × ℝ)}
    (hC : C ≠ 0) (hu : ∀ q ∈ u, t ≠ q.2) : i4OuterFactor C u t ≠ 0 := by
  induction u with
  | nil => simpa [i4OuterFactor] using hC
  | cons a u ih =>
    rw [i4_outer_factor_cons]
    exact mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr (hu a (by simp))))
      (ih fun q hq => hu q (List.mem_cons_of_mem _ hq))

theorem i4_hasDerivAt_outer_factor {C t : ℝ} {u : List (ℤ × ℝ)}
    (hu : ∀ q ∈ u, t ≠ q.2) :
    HasDerivAt (i4OuterFactor C u)
      (i4OuterFactor C u t * i4OuterPoleSum (i4OuterFactorPowers u) t) t := by
  induction u with
  | nil =>
    have e : i4OuterFactor C [] = fun _ => C := by
      funext s
      simp [i4OuterFactor]
    simpa [e, i4OuterPoleSum, i4OuterFactorPowers] using hasDerivAt_const t C
  | cons a u ih =>
    have ha := sub_ne_zero.mpr (hu a (by simp))
    have h₁ := (hasDerivAt_zpow a.1 (t - a.2) (Or.inl ha)).comp t
      ((hasDerivAt_id' t).sub_const a.2)
    have h₂ := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
    rw [i4_outer_factor_cons]
    refine ((h₁.mul h₂).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => rfl)
    simp only [Function.comp_apply, mul_one, i4OuterPoleSum, i4OuterFactorPowers,
      List.map_cons, List.sum_cons]
    rw [zpow_sub₀ ha, zpow_one]
    ring

theorem i4_log_outer_factor {C t : ℝ} {u : List (ℤ × ℝ)}
    (hC : C ≠ 0) (hu : ∀ q ∈ u, t ≠ q.2) :
    log (i4OuterFactor C u t) = i4OuterLogSum (log C) (i4OuterFactorPowers u) t := by
  induction u with
  | nil => simp [i4OuterFactor, i4OuterLogSum, i4OuterFactorPowers]
  | cons a u ih =>
    have ha := sub_ne_zero.mpr (hu a (by simp))
    have hv : ∀ q ∈ u, t ≠ q.2 := fun q hq => hu q (List.mem_cons_of_mem _ hq)
    rw [i4_outer_factor_cons, log_mul (zpow_ne_zero _ ha) (i4_outer_factor_ne_zero hC hv),
      log_zpow, ih hv]
    simp only [i4OuterLogSum, i4OuterFactorPowers, List.map_cons, List.sum_cons]
    ring

end QED.ThreeLoopE

end
