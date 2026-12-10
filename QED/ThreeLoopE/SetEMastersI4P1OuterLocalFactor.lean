/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFactors
public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (e), master I₄: endpoint order of a factored argument

The powers supported at the endpoint give the order of the argument.
All remaining factors extend differentiably with nonzero values at the
endpoint, giving the constant term of its logarithm.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The order of the affine factors at the selected endpoint. -/
noncomputable def i4OuterLocalOrder (u : List (ℤ × ℝ)) (e : ℝ) : ℤ :=
  (u.map fun q => if q.2 = e then q.1 else 0).sum

/-- Remove the factor vanishing at the endpoint from a shifted affine function. -/
noncomputable def i4OuterLocalAffine (a e s t : ℝ) : ℝ :=
  if a = e then s else (e - a) + s * t

/-- The differentiable nonvanishing part of the factored argument at the endpoint. -/
noncomputable def i4OuterLocalUnit (c : ℝ) (u : List (ℤ × ℝ)) (e s t : ℝ) : ℝ :=
  c * (u.map fun q => (i4OuterLocalAffine q.2 e s t) ^ q.1).prod

private theorem i4_outer_local_affine_value {a e s t : ℝ} :
    (e + s * t - a) =
      t ^ (if a = e then 1 else 0 : ℤ) * i4OuterLocalAffine a e s t := by
  by_cases h : a = e
  · subst a
    simp [i4OuterLocalAffine, mul_comm]
  · simp only [i4OuterLocalAffine, ite_eq_right h, zpow_zero, one_mul]
    ring

private theorem i4_outer_local_affine_ne {a e s : ℝ} (hs : s ≠ 0) :
    i4OuterLocalAffine a e s 0 ≠ 0 := by
  by_cases h : a = e
  · simpa only [i4OuterLocalAffine, ite_eq_left h] using hs
  · simpa only [i4OuterLocalAffine, ite_eq_right h, mul_zero, add_zero] using
      sub_ne_zero.mpr (Ne.symm h)

theorem i4_outer_factor_local_eq {c e s t : ℝ} (ht : t ≠ 0) (u : List (ℤ × ℝ)) :
    i4OuterFactor c u (e + s * t) = t ^ i4OuterLocalOrder u e * i4OuterLocalUnit c u e s t := by
  induction u with
  | nil => simp [i4OuterFactor, i4OuterLocalOrder, i4OuterLocalUnit]
  | cons a u ih =>
    have e₁ : i4OuterFactor c (a :: u) (e + s * t) =
        (e + s * t - a.2) ^ a.1 * i4OuterFactor c u (e + s * t) := by
      simp only [i4OuterFactor, List.map_cons, List.prod_cons]; ring
    have e₂ : i4OuterLocalUnit c (a :: u) e s t =
        i4OuterLocalAffine a.2 e s t ^ a.1 * i4OuterLocalUnit c u e s t := by
      simp only [i4OuterLocalUnit, List.map_cons, List.prod_cons]; ring
    rw [e₁, e₂, ih, i4_outer_local_affine_value, mul_zpow, ← zpow_mul]
    simp only [i4OuterLocalOrder, List.map_cons, List.sum_cons, zpow_add₀ ht]
    by_cases h : a.2 = e
    · simp only [ite_eq_left h, one_mul]; ring
    · simp only [ite_eq_right h, zero_mul, zpow_zero]; ring

theorem i4_outer_local_unit_calculus {c e s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (u : List (ℤ × ℝ)) :
    i4OuterLocalUnit c u e s 0 ≠ 0 ∧ DifferentiableAt ℝ (i4OuterLocalUnit c u e s) 0 := by
  induction u with
  | nil =>
    have e : i4OuterLocalUnit c [] e s = fun _ => c := by
      funext t
      simp [i4OuterLocalUnit]
    rw [e]
    exact ⟨hc, differentiableAt_const c⟩
  | cons a u ih =>
    obtain ⟨h0, hd⟩ := ih
    have ha := i4_outer_local_affine_ne (a := a.2) (e := e) hs
    have haD : DifferentiableAt ℝ (i4OuterLocalAffine a.2 e s) 0 := by
      by_cases h : a.2 = e
      · have he : i4OuterLocalAffine a.2 e s = fun _ => s := by
          funext t
          simp [i4OuterLocalAffine, h]
        rw [he]
        exact differentiableAt_const s
      · have he : i4OuterLocalAffine a.2 e s = fun t => (e - a.2) + s * t := by
          funext t
          simp [i4OuterLocalAffine, h]
        rw [he]
        fun_prop
    have he : i4OuterLocalUnit c (a :: u) e s =
        fun t => i4OuterLocalAffine a.2 e s t ^ a.1 * i4OuterLocalUnit c u e s t := by
      funext t
      simp only [i4OuterLocalUnit, List.map_cons, List.prod_cons]
      ring
    rw [he]
    exact ⟨mul_ne_zero (zpow_ne_zero _ ha) h0,
      ((differentiableAt_zpow.mpr (Or.inl ha)).comp 0 haD).mul hd⟩

theorem i4_outer_log_expansion_factor {c e s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (u : List (ℤ × ℝ)) :
    I4OuterLogExpansion (𝓝[>] 0) (fun t => log (i4OuterFactor c u (e + s * t)))
      (C (log (i4OuterLocalUnit c u e s 0)) + C (i4OuterLocalOrder u e : ℝ) * X) := by
  obtain ⟨hn, hd⟩ := i4_outer_local_unit_calculus (e := e) hc hs u
  have H := i4_outer_log_expansion_add (i4_outer_log_expansion_of_differentiable (hd.log hn))
    (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_log (𝓝[>] 0))
      (i4OuterLocalOrder u e : ℝ))
  have he : ∀ᶠ t in 𝓝[>] 0, i4OuterLocalUnit c u e s t ≠ 0 :=
    (hd.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  refine i4_outer_log_expansion_congr H ?_
  filter_upwards [self_mem_nhdsWithin, he] with t (ht : 0 < t) ht'
  rw [i4_outer_factor_local_eq ht.ne', log_mul (zpow_ne_zero _ ht.ne') ht', log_zpow, add_comm]

end QED.ThreeLoopE

end
