/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational partial fractions for the radial recurrence

A rational coefficient whose denominator factors into real affine factors
is a rational derivative plus a finite sum of simple logarithmic poles.
The polynomial expansion at a single root handles any multiplicity.
-/

public section

open Polynomial Set Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

private noncomputable def i1RadialShift (P : ℝ[X]) (r : ℝ) : ℝ[X] := P.comp (X + C r)

private def i1RadialExponent (n k : ℕ) : ℤ := (k : ℤ) - n + 1

private noncomputable def i1RadialPowerPrimitive (P : ℝ[X]) (r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let Q := i1RadialShift P r
  ∑ k ∈ Q.support, (Q.coeff k / (i1RadialExponent n k : ℝ)) * (x-r)^i1RadialExponent n k

private noncomputable def i1RadialPowerResidue (P : ℝ[X]) (r : ℝ) (n : ℕ) : ℝ :=
  let Q := i1RadialShift P r
  ∑ k ∈ Q.support, if i1RadialExponent n k = 0 then Q.coeff k else 0

private theorem i1RadialShift_eval (P : ℝ[X]) (x r : ℝ) :
    (i1RadialShift P r).eval (x-r) = P.eval x := by
  simp [i1RadialShift, eval_comp]

private theorem hasDerivAt_i1RadialPowerPrimitive (P : ℝ[X]) (r : ℝ) (n : ℕ)
    {x : ℝ} (hx : x ≠ r) :
    HasDerivAt (i1RadialPowerPrimitive P r n)
      (P.eval x/(x-r)^n - i1RadialPowerResidue P r n/(x-r)) x := by
  let Q := i1RadialShift P r
  let e := i1RadialExponent n
  let y := x-r
  have hn : y ≠ 0 := sub_ne_zero.mpr hx
  have hd := HasDerivAt.fun_sum (u := Q.support) fun k _ =>
    (((hasDerivAt_zpow (e k) y (Or.inl hn)).comp x ((hasDerivAt_id' x).sub_const r)).const_mul
      (Q.coeff k / (e k : ℝ)))
  refine hd.congr_deriv ?_
  have hQ : P.eval x = Q.eval y := (i1RadialShift_eval P x r).symm
  rw [hQ, eval_eq_sum, sum_def, Finset.sum_div]
  unfold i1RadialPowerResidue
  dsimp only
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change Q.coeff k/(e k : ℝ)*((e k : ℝ)*y^(e k-1)*1) =
    Q.coeff k*y^k/y^n - (if e k = 0 then Q.coeff k else 0)/y
  have he : e k - 1 = (k : ℤ) - n := by simp [e, i1RadialExponent]
  have hpow : y^(e k-1) = y^k/y^n := by
    rw [he, zpow_sub₀ hn, zpow_natCast, zpow_natCast]
  rw [mul_one, hpow]
  by_cases h : e k = 0
  · rw [ite_eq_left h]
    have Hp : y^k/y^n = y⁻¹ := by
      rw [← hpow, h]
      norm_num
    rw [h, Int.cast_zero, div_zero, zero_mul, mul_div_assoc, Hp, div_eq_mul_inv, sub_self]
  · rw [ite_eq_right h, zero_div, sub_zero, ← mul_assoc,
      div_mul_cancel₀ _ (by exact_mod_cast h), mul_div_assoc]

private theorem i1RadialSplitPolynomial (P : ℝ[X]) (S : Finset ℝ) (n : ℝ → ℕ)
    (r : ℝ) (hr : r ∉ S) :
    ∃ A B : ℝ[X], ∀ x : ℝ, x ≠ r → (∀ t ∈ S, x ≠ t) →
      P.eval x / ((x-r)^n r * ∏ t ∈ S, (x-t)^n t) =
        A.eval x / (x-r)^n r + B.eval x / (∏ t ∈ S, (x-t)^n t) := by
  let a := (X - C r) ^ n r
  let b := ∏ t ∈ S, (X - C t) ^ n t
  have hC : IsCoprime a b := by
    apply IsCoprime.prod_right
    intro t ht
    have H := isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem ht hr)).isUnit
    exact (H.symm.pow_left).pow_right
  obtain ⟨U,V,hUV⟩ := hC
  refine ⟨P*V,P*U,fun x hx hs => ?_⟩
  have h := congrArg (eval x) hUV
  simp only [a, b, eval_mul, eval_add, eval_one, eval_prod, eval_pow, eval_sub, eval_X, eval_C] at h
  have h1 := pow_ne_zero (n r) (sub_ne_zero.mpr hx)
  have h2 : (∏ t ∈ S, (x-t)^n t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht => pow_ne_zero _ (sub_ne_zero.mpr (hs t ht))
  simp only [eval_mul]
  field_simp [h1,h2]
  linear_combination -P.eval x*h

private noncomputable def i1RadialPowerNumerator (P : ℝ[X]) (r : ℝ) (n : ℕ) : ℝ[X] :=
  let Q := i1RadialShift P r
  ∑ k ∈ Q.support, C (Q.coeff k / (i1RadialExponent n k : ℝ)) * (X-C r)^(k+1)

private theorem i1RadialPowerPrimitive_eq (P : ℝ[X]) (r : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ≠ r) :
    i1RadialPowerPrimitive P r n x = (i1RadialPowerNumerator P r n).eval x/(x-r)^n := by
  simp only [i1RadialPowerPrimitive, i1RadialPowerNumerator, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_X, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (x-r)^i1RadialExponent n k = (x-r)^(k+1)/(x-r)^n := by
    have H : i1RadialExponent n k = ((k+1 : ℕ) : ℤ)-n := by
      unfold i1RadialExponent
      push_cast
      omega
    rw [H, zpow_sub₀ (sub_ne_zero.mpr hx), zpow_natCast, zpow_natCast]
  rw [h, mul_div_assoc]

/-- Partial fractions give a rational primitive after removal of all simple poles. -/
theorem exists_i1RadialRationalPrimitive_polynomial (S : Finset ℝ) (n : ℝ → ℕ) (P : ℝ[X]) :
    ∃ Q : ℝ[X], ∃ c : ℝ → ℝ, ∀ x : ℝ, 0 < x → (∀ r ∈ S, x ≠ r) →
      HasDerivAt (fun t => Q.eval t/(∏ r ∈ S, (t-r)^n r))
        (P.eval x/(∏ r ∈ S, (x-r)^n r) - ∑ r ∈ S, c r/(x-r)) x := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨i1RadialPowerNumerator P 0 0, fun _ => 0, fun x hx _ => ?_⟩
    have H : i1RadialPowerResidue P 0 0 = 0 := by
      simp only [i1RadialPowerResidue]
      apply Finset.sum_eq_zero
      intro k _
      have h : i1RadialExponent 0 k ≠ 0 := by unfold i1RadialExponent; omega
      exact ite_eq_right h
    have HD := hasDerivAt_i1RadialPowerPrimitive P 0 0 hx.ne'
    simp only [H, pow_zero, div_one, zero_div, sub_zero, Finset.prod_empty, Finset.sum_empty] at *
    refine HD.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    simpa only [pow_zero, div_one] using (i1RadialPowerPrimitive_eq P 0 0 ht.ne').symm
  | insert r T hr ih =>
    obtain ⟨A,B,hAB⟩ := i1RadialSplitPolynomial P T n r hr
    obtain ⟨Q,c,hQ⟩ := ih B
    let a := (X - C r) ^ n r
    let b := ∏ t ∈ T, (X - C t) ^ n t
    let F (t : ℝ) := i1RadialPowerPrimitive A r (n r) t + Q.eval t / b.eval t
    refine ⟨i1RadialPowerNumerator A r (n r) * b + Q * a,
      Function.update c r (i1RadialPowerResidue A r (n r)), fun x hx hn => ?_⟩
    have hb (t : ℝ) : b.eval t = ∏ a ∈ T, (t-a)^n a := by
      simp only [b, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have h1 := hn r (Finset.mem_insert_self _ _)
    have h2 (t : ℝ) (ht : t ∈ T) := hn t (Finset.mem_insert_of_mem ht)
    have hd : HasDerivAt F _ x :=
      (hasDerivAt_i1RadialPowerPrimitive A r (n r) h1).add
        (by simpa only [← hb] using hQ x hx h2)
    have he : (∑ t ∈ T, Function.update c r (i1RadialPowerResidue A r (n r)) t/(x-t)) =
        ∑ t ∈ T, c t/(x-t) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hr)]
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [Finset.prod_insert hr, Finset.sum_insert hr, Function.update_self, hAB x h1 h2, he, hb]
      ring
    let U : Set ℝ := ((↑(insert r T) : Set ℝ)ᶜ)
    have hxU : x ∈ U := fun hmem => hn x hmem rfl
    have hU : U ∈ 𝓝 x := (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds hxU
    filter_upwards [hU] with t ht
    have ht1 : t ≠ r := fun E => ht (E.symm ▸ Finset.mem_insert_self r T)
    have ht2 : ∀ s ∈ T, t ≠ s := fun s hs E => ht (E.symm ▸ Finset.mem_insert_of_mem hs)
    have hbn : b.eval t ≠ 0 := by
      rw [hb]
      exact Finset.prod_ne_zero_iff.mpr fun s hs => pow_ne_zero _ (sub_ne_zero.mpr (ht2 s hs))
    have han : (t-r)^n r ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr ht1)
    simp only [F, i1RadialPowerPrimitive_eq _ _ _ ht1, eval_add, eval_mul, a, eval_pow,
      eval_sub, eval_X, eval_C, Finset.prod_insert hr, ← hb]
    field_simp [han,hbn]

/-- Decompose every factored radial rational function into a derivative and simple poles. -/
theorem exists_i1RadialRationalPrimitive (S : Finset ℝ) (n : ℝ → ℕ) (P : ℝ[X]) :
    ∃ F : ℝ → ℝ, ∃ c : ℝ → ℝ, ∀ x : ℝ, 0 < x → (∀ r ∈ S, x ≠ r) →
      HasDerivAt F (P.eval x / (∏ r ∈ S, (x-r)^n r) - ∑ r ∈ S, c r/(x-r)) x := by
  obtain ⟨Q,c,h⟩ := exists_i1RadialRationalPrimitive_polynomial S n P
  exact ⟨fun x => Q.eval x/(∏ r ∈ S, (x-r)^n r), c, h⟩

end QED.ThreeLoopE
