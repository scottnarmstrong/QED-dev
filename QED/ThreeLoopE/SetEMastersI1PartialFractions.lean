/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial fractions for the last photon

For a denominator with distinct roots, each of multiplicity two, give the
simple and double pole coefficients by evaluation and differentiation.
The sum of simple pole coefficients vanishes when the numerator degree is
at most the denominator degree minus two.
-/

public section

open Polynomial
open scoped BigOperators

namespace QED.ThreeLoopE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factor left after omitting the square at index i. -/
@[expose] noncomputable def i1PoleComplement (r : ι → ℝ) (i : ι) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (r j)) ^ 2

/-- The double-pole coefficient of a rational function with monic squared factors. -/
@[expose] noncomputable def i1DoublePole (r : ι → ℝ) (p : ℝ[X]) (i : ι) : ℝ :=
  p.eval (r i) / (i1PoleComplement r i).eval (r i)

/-- The simple-pole coefficient at a root of a monic squared denominator. -/
@[expose] noncomputable def i1SimplePole (r : ι → ℝ) (p : ℝ[X]) (i : ι) : ℝ :=
  (p.derivative.eval (r i) - i1DoublePole r p i * (i1PoleComplement r i).derivative.eval (r i)) /
    (i1PoleComplement r i).eval (r i)

private noncomputable def i1PoleNumerator (r : ι → ℝ) (p : ℝ[X]) (i : ι) : ℝ[X] :=
  (C (i1SimplePole r p i) * (X - C (r i)) + C (i1DoublePole r p i)) *
    i1PoleComplement r i

private theorem i1PoleComplement_monic (r : ι → ℝ) (i : ι) :
    (i1PoleComplement r i).Monic :=
  monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C (r j)).pow 2

private theorem i1PoleComplement_degree (r : ι → ℝ) (i : ι) :
    (i1PoleComplement r i).natDegree = 2 * (Fintype.card ι - 1) := by
  unfold i1PoleComplement
  rw [natDegree_prod_of_monic _ _ (fun j _ => (monic_X_sub_C (r j)).pow 2)]
  simp [natDegree_pow, Finset.card_erase_of_mem (Finset.mem_univ i), mul_comm]

private theorem i1PoleComplement_nonzero {r : ι → ℝ} (hr : Function.Injective r) (i : ι) :
    (i1PoleComplement r i).eval (r i) ≠ 0 := by
  simp only [i1PoleComplement, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun j hj =>
    pow_ne_zero 2 (sub_ne_zero_of_ne (hr.ne (Finset.mem_erase.mp hj).1.symm))

private theorem i1PoleComplement_mul (r : ι → ℝ) (i : ι) :
    (X - C (r i)) ^ 2 * i1PoleComplement r i = ∏ j, (X - C (r j)) ^ 2 :=
  Finset.mul_prod_erase _ (fun j => (X - C (r j)) ^ 2) (Finset.mem_univ i)

private theorem i1SquaredFactor_dvd {p : ℝ[X]} {r : ℝ}
    (hval : p.eval r = 0) (hderiv : p.derivative.eval r = 0) :
    (X - C r) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := (dvd_iff_isRoot (a := r) (p := p)).mpr hval
  have hq : q.eval r = 0 := by simpa [derivative_mul] using hderiv
  obtain ⟨u, rfl⟩ := (dvd_iff_isRoot (a := r) (p := q)).mpr hq
  exact ⟨u, by ring⟩

private theorem i1PoleNumerator_dvd {r : ι → ℝ} {p : ℝ[X]} {i j : ι} (h : i ≠ j) :
    (X - C (r i)) ^ 2 ∣ i1PoleNumerator r p j := by
  have hM : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  unfold i1PoleNumerator i1PoleComplement
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hM) _

private theorem i1DvdPole_zero {p : ℝ[X]} {r : ℝ} (h : (X - C r) ^ 2 ∣ p) :
    p.eval r = 0 ∧ p.derivative.eval r = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

private theorem i1PoleNumerator_eval {r : ι → ℝ} (hr : Function.Injective r)
    (p : ℝ[X]) (i : ι) :
    (i1PoleNumerator r p i).eval (r i) = p.eval (r i) ∧
    (i1PoleNumerator r p i).derivative.eval (r i) = p.derivative.eval (r i) := by
  have hq := i1PoleComplement_nonzero hr i
  constructor
  · simp [i1PoleNumerator, i1DoublePole, hq]
  · simp only [i1PoleNumerator, derivative_mul, derivative_add, derivative_sub, derivative_X,
      derivative_C, sub_zero, zero_mul, mul_one, add_zero, zero_add, eval_add, eval_sub,
      eval_mul, eval_C, eval_X, sub_self]
    unfold i1SimplePole
    field_simp
    ring

private theorem i1PoleNumerator_natDegree {r : ι → ℝ} (p : ℝ[X]) (i : ι) :
    (i1PoleNumerator r p i).natDegree ≤ 1 + 2 * (Fintype.card ι - 1) := by
  unfold i1PoleNumerator
  apply natDegree_mul_le_of_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  · exact (i1PoleComplement_degree r i).le

private theorem i1PoleNumerator_identity [Nonempty ι] {r : ι → ℝ}
    (hr : Function.Injective r) {p : ℝ[X]} (hp : p.natDegree + 2 ≤ 2 * Fintype.card ι) :
    p = ∑ i, i1PoleNumerator r p i := by
  let R := p - ∑ i, i1PoleNumerator r p i
  have hdvd : ∏ i, (X - C (r i)) ^ 2 ∣ R := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact ((pairwise_coprime_X_sub_C hr) hij).pow
    · intro i
      unfold R
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sub_sub]
      have h := i1PoleNumerator_eval hr p i
      exact dvd_sub (i1SquaredFactor_dvd (by simp [h.1]) (by simp [h.2]))
        (Finset.dvd_sum fun j hj => i1PoleNumerator_dvd (Finset.mem_erase.mp hj).1.symm)
  by_contra hn
  have hRn : R ≠ 0 := sub_ne_zero.mpr hn
  have hm : (∏ i, (X - C (r i)) ^ 2 : ℝ[X]).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (r i)).pow 2
  have hd : (∏ i, (X - C (r i)) ^ 2 : ℝ[X]).natDegree = 2 * Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (r i)).pow 2)]
    simp [natDegree_pow, mul_comm]
  have hi := hm.natDegree_le_of_dvd hRn hdvd
  have hR : R.natDegree ≤ 1 + 2 * (Fintype.card ι - 1) := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ (natDegree_sum_le_of_forall_le _ _ fun i _ => i1PoleNumerator_natDegree p i)
    omega
  rw [hd] at hi
  have hz : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- The rational function expands as a sum over its simple and double poles. -/
theorem i1_eval_div_prod_sq_eq_partialFractions [Nonempty ι] {r : ι → ℝ}
    (hr : Function.Injective r) {p : ℝ[X]} (hp : p.natDegree + 2 ≤ 2 * Fintype.card ι)
    {x : ℝ} (hx : ∀ i, x ≠ r i) :
    p.eval x / (∏ i, (x - r i) ^ 2) =
      ∑ i, (i1SimplePole r p i / (x - r i) + i1DoublePole r p i / (x - r i) ^ 2) := by
  conv_lhs => rw [i1PoleNumerator_identity hr hp, eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv]
  have h := congrArg (eval x) (i1PoleComplement_mul r i)
  simp only [eval_prod, eval_pow, eval_sub, eval_X, eval_C, eval_mul] at h
  rw [← h]
  have hq : (i1PoleComplement r i).eval x ≠ 0 := by
    simp only [i1PoleComplement, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr (hx j))
  simp only [i1PoleNumerator, eval_mul, eval_add, eval_sub, eval_X, eval_C]
  field_simp [sub_ne_zero.mpr (hx i)]

/-- If the rational function decays quadratically at infinity, its simple residues sum to zero. -/
theorem i1_sum_simplePole_eq_zero [Nonempty ι] {r : ι → ℝ}
    (hr : Function.Injective r) {p : ℝ[X]} (hp : p.natDegree + 2 ≤ 2 * Fintype.card ι) :
    ∑ i, i1SimplePole r p i = 0 := by
  let n := 2 * (Fintype.card ι - 1)
  have hc : 0 < Fintype.card ι := Fintype.card_pos
  have hzero : p.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n]; omega)
  have hcoeff (i : ι) : (i1PoleNumerator r p i).coeff (n+1) = i1SimplePole r p i := by
    let Q := i1PoleComplement r i
    have hdeg : Q.natDegree = n := i1PoleComplement_degree r i
    have h1 : Q.coeff n = 1 := hdeg ▸ i1PoleComplement_monic r i
    have h2 : Q.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h : i1PoleNumerator r p i =
        C (i1SimplePole r p i) * (X * Q) +
          C (i1DoublePole r p i - i1SimplePole r p i * r i) * Q := by
      unfold i1PoleNumerator
      rw [C_sub, C_mul]
      change _ * Q = _
      ring
    rw [h, coeff_add, coeff_C_mul, coeff_X_mul, h1, mul_one, coeff_C_mul, h2, mul_zero, add_zero]
  have h := congrArg (fun q : ℝ[X] => q.coeff (n+1)) (i1PoleNumerator_identity hr hp)
  simpa only [finsetSum_coeff, hzero, hcoeff] using h.symm

end QED.ThreeLoopE
