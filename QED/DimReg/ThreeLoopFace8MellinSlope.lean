/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinInterior
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral contour slopes from affine polynomial data

The perturbation columns have sum zero and change the weighted exponent
vector in exactly one coordinate. Choosing their signs according to the
orthant box leaves positive barycentric weights and gives a strict
convergence margin.
-/

public section

open Complex Filter MeasureTheory Set
open QED.DimReg.TwoLoopSESector (atRe)

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

private noncomputable def axisSign (T : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ T then 1 else -1

/-- An integral affine basis yields a convergent contour whose slopes are
natural numbers. The proof uses the checked integer perturbations directly. -/
theorem eventually_integrableOn_of_affine_exponents
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (α : ι → Fin N → ℕ) (u : ι → Fin N → ℤ) (M : ℕ) (hM : 0 < M)
    (hsize : ∀ j ∈ s, ∑ i, (u j i).natAbs ≤ M)
    (hzero : ∀ i, ∑ j ∈ s, u j i = 0)
    (haxis : ∀ i k, ∑ j ∈ s, u j i * (α j k : ℤ) = if i = k then 1 else 0)
    (G : (Fin N → ℝ) → ℝ) (hG : Measurable G)
    (hmono : ∀ j ∈ s, ∀ x ∈ posOrthant N, (∏ i, x i ^ α j i) ≤ G x)
    (b : Fin N → ℝ) (c : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (M * ∑ j ∈ s, α j i : ℕ) * l.re - 1)) *
        G x ^ (-(c + (M * s.card : ℕ) * l.re))) (posOrthant N) := by
  let h : ℝ := (M * s.card : ℕ)
  let v (i : Fin N) : ℝ := (M * ∑ j ∈ s, α j i : ℕ)
  let w (T : Finset (Fin N)) (j : ι) : ℝ := ((M : ℝ) + ∑ i, u j i * axisSign T i) / h
  let a (T : Finset (Fin N)) (k : Fin N) : ℝ := ∑ j ∈ s, w T j * α j k
  have hh : 0 < h := by
    unfold h
    exact_mod_cast Nat.mul_pos hM hs.card_pos
  have hw (T : Finset (Fin N)) (j : ι) (hj : j ∈ s) : 0 ≤ w T j := by
    refine div_nonneg ?_ hh.le
    have hu : |∑ i, (u j i : ℝ) * axisSign T i| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul, show ∀ i, |axisSign T i| = 1 from fun i => by
        unfold axisSign
        split_ifs <;> norm_num, mul_one]
      have he : ∀ i, |(u j i : ℝ)| = ((u j i).natAbs : ℝ) := fun i => by
        rw [← Int.cast_abs]
        rw [Int.abs_eq_natAbs, Int.cast_natCast]
      rw [Finset.sum_congr rfl fun i _ => he i]
      exact_mod_cast hsize j hj
    linarith [(abs_le.mp hu).1]
  have hzeroR (i : Fin N) : ∑ j ∈ s, (u j i : ℝ) = 0 := by exact_mod_cast hzero i
  have haxisR (i k : Fin N) :
      ∑ j ∈ s, (u j i : ℝ) * α j k = if i = k then 1 else 0 := by
    by_cases h : i = k
    · subst i
      simp only [ite_true]
      have he := haxis k k
      simp only [ite_true] at he
      exact_mod_cast he
    · have he := haxis i k
      simp only [h, ite_false] at he ⊢
      exact_mod_cast he
  have hwSum (T : Finset (Fin N)) : ∑ j ∈ s, w T j = 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hzeroR, zero_mul, Finset.sum_const_zero, add_zero]
    rw [div_eq_iff hh.ne', one_mul]
    push_cast [h]
    ring
  have hsign (T : Finset (Fin N)) (k : Fin N) : h * a T k = v k + axisSign T k := by
    have hwe (j : ι) : h * (w T j * α j k) =
        (M : ℝ) * α j k + ∑ i, (u j i : ℝ) * α j k * axisSign T i := by
      unfold w
      rw [← mul_assoc, mul_div_cancel₀ _ hh.ne', add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [a, Finset.mul_sum, hwe, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, haxisR]
    congr 1
    · push_cast [v]
      rfl
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine eventually_integrableOn_of_box_monomial G hG v h hh a ?_ ?_ ?_ b c
  · intro T x hx
    exact rpow_monomial_le_of_weighted_exponents s _ α hx.2 (hw T) (hwSum T)
      fun j hj => hmono j hj x hx.2
  · intro T i hi
    rw [hsign, axisSign, ite_eq_right hi]
    linarith
  · intro T i hi
    rw [hsign, axisSign, ite_eq_left hi]
    linarith

end QED.DimReg.ThreeLoop
