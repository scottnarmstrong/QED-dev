/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomOperator
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The chain rule for polynomials in the derivatives

A family `val f q` of functionals on a commutative algebra `A` models the values at `q` of
differential operators applied to a function `f`. Along a curve in the quadratic-form coordinates,
with moving scalar coefficients, the value of a polynomial `P` in the derivatives is differentiated
by an operator on `P`: multiplication by the velocity of `q`, plus a derivation of the coefficient
variables.
-/

public section

open Complex MvPolynomial

namespace QED.ChainProof.SetDModel

variable {A H Q : Type*} [CommRing A] [Algebra ℂ A]

/-- The evaluation at five derivatives and six scalars. -/
@[expose] noncomputable def domEval (dual : Fin 5 → A) (c : Fin 6 → ℂ) : DomRing →+* A :=
  eval₂Hom ((algebraMap ℂ A).comp (Int.castRingHom ℂ))
    (Fin.append (m := 5) (n := 6) dual fun k => algebraMap ℂ A (c k))

variable (dual : Fin 5 → A)

theorem domEval_natAdd (c : Fin 6 → ℂ) (k : Fin 6) :
    domEval dual c (X (Fin.natAdd 5 k)) = algebraMap ℂ A (c k) := by
  simp only [domEval, coe_eval₂Hom, eval₂_X, Fin.append_right]

theorem domEval_castAdd (c : Fin 6 → ℂ) (h : Fin 5) :
    domEval dual c (X (Fin.castAdd 6 h)) = dual h := by
  simp only [domEval, coe_eval₂Hom, eval₂_X, Fin.append_left]

theorem domEval_C (c : Fin 6 → ℂ) (n : ℤ) : domEval dual c (C n) = algebraMap ℂ A n := by
  simp only [domEval, coe_eval₂Hom, eval₂_C]
  rfl

private theorem value_scalar (φ : A →ₗ[ℂ] ℂ) (a : ℂ) (x : A) :
    φ (algebraMap ℂ A a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Algebra ℂ A] in
private theorem dual_add (E : DomRing →+* A) (V : A)
    (δ : Derivation ℤ DomRing DomRing) (P Q : DomRing) :
    V * E (P + Q) + E (δ (P + Q)) = (V * E P + E (δ P)) + (V * E Q + E (δ Q)) := by
  rw [map_add δ, map_add E, map_add E]
  ring

omit [Algebra ℂ A] in
private theorem dual_mul (E : DomRing →+* A) (V : A)
    (δ : Derivation ℤ DomRing DomRing) (P Q : DomRing) :
    V * E (P * Q) + E (δ (P * Q)) = (V * E P + E (δ P)) * E Q + E (δ Q) * E P := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add E, map_mul E, map_mul E, map_mul E]
  ring

/-- The chain rule for the values of differential operators with moving scalar coefficients. -/
theorem domValue_hasDerivAt {val : H → Q → A →ₗ[ℂ] ℂ} {shift : Fin 5 → H → H}
    (hs : ∀ h f r x, val f r (x * dual h) = val (shift h f) r x)
    {q : ℝ → Q} {V : A} {c : ℝ → Fin 6 → ℂ} {c' : Fin 6 → ℂ} {t : ℝ}
    (hq : ∀ f, HasDerivAt (fun s => val f (q s) 1) (-val f (q t) V) t)
    (hc : ∀ k, HasDerivAt (fun s => c s k) (-c' k) t)
    (δ : Derivation ℤ DomRing DomRing) (hδ : ∀ h : Fin 5, δ (X (Fin.castAdd 6 h)) = 0)
    (hδ' : ∀ k : Fin 6, domEval dual (c t) (δ (X (Fin.natAdd 5 k))) = algebraMap ℂ A (c' k))
    (P : DomRing) (f : H) :
    HasDerivAt (fun s => val f (q s) (domEval dual (c s) P))
      (-val f (q t) (V * domEval dual (c t) P + domEval dual (c t) (δ P))) t := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C n =>
    have h1 (s : ℝ) : val f (q s) (domEval dual (c s) (C n)) = n * val f (q s) 1 := by
      rw [domEval_C, ← value_scalar, mul_one]
    have h2 : δ (C n) = 0 := by rw [← algebraMap_eq]; exact δ.map_algebraMap n
    refine (((hq f).const_mul (n : ℂ)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall h1)
    rw [h2, map_zero, add_zero, domEval_C, mul_comm V, value_scalar, mul_neg]
  | add P Q hP hQ =>
    refine (HasDerivAt.congr_deriv (HasDerivAt.add (hP f) (hQ f)) ?_).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    · rw [dual_add, map_add (val f (q t)) (_ + _) (_ + _), neg_add]
    · change val f (q s) (domEval dual (c s) (P + Q)) =
        val f (q s) (domEval dual (c s) P) + val f (q s) (domEval dual (c s) Q)
      rw [map_add (domEval dual (c s)), map_add (val f (q s))]
  | mul_X P j hP =>
    refine Fin.addCases (m := 5) (n := 6) (fun h => ?_) (fun k => ?_) j
    · refine ((hP (shift h f)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · rw [dual_mul, hδ, map_zero, zero_mul, add_zero, domEval_castAdd, hs]
      · change val f (q s) (domEval dual (c s) (P * X (Fin.castAdd 6 h))) = _
        rw [map_mul, domEval_castAdd, hs]
    · refine (((hc k).mul (hP f)).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      · rw [dual_mul, hδ', domEval_natAdd, mul_comm _ (algebraMap ℂ A (c t k)),
          map_add (val f (q t)) (algebraMap ℂ A (c t k) * _), value_scalar, value_scalar]
        ring
      · change val f (q s) (domEval dual (c s) (P * X (Fin.natAdd 5 k))) =
          c s k * val f (q s) (domEval dual (c s) P)
        rw [map_mul, domEval_natAdd, mul_comm, value_scalar]

end QED.ChainProof.SetDModel
