/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The commuting operators of the reduced numerator

The variables `X 0, …, X 10` are `s₁₁, s₂₂, s₁₂, t₁, t₂, u, B₅, B₇, B₈, H, d₀`. Each of the
letters 0 to 8 acts on polynomials by a multiplier plus a derivation of `u, B₅, B₇, B₈`; the
letters 9 and 10 multiply by `H` and `d₀`. The letters 3, 4, 8 stand for differences of two
lines. All these operators commute, so a polynomial in the letters acts (`domWord`).
-/

public section

open MvPolynomial
open scoped IsMulCommutative

namespace QED.ChainProof.SetDModel

/-- Polynomials in scalar products and coefficient variables. -/
abbrev DomRing := MvPolynomial (Fin 11) ℤ

/-- The monomial with exponents `e`. -/
@[expose] noncomputable def domPower (e : Fin 11 → ℕ) : DomRing := ∏ k, X k ^ e k

/-- The square of `a k₁ + b k₂ + c p` with `p² = -1`. -/
@[expose] noncomputable def domSquare (a b c : DomRing) : DomRing :=
  a ^ 2 * X 0 + b ^ 2 * X 1 + 2 * a * b * X 2 + 2 * a * c * X 3 + 2 * b * c * X 4 - c ^ 2

/-- The multipliers of the letters. -/
@[expose] noncomputable def domMult : Fin 11 → DomRing :=
  ![X 0, X 1, X 0 + X 1 + 2 * X 2, -2 * X 3, -2 * X 3 - 2 * X 4,
    domSquare (X 6 + X 8 - 1) (-X 7) (-X 8) + 1 + X 9 * X 5,
    domSquare (X 6 + X 8) (-X 7) (-X 8) + 1 + X 9 * X 5,
    domSquare (X 6 + X 8) (1 - X 7) (-X 8) + 1 + X 9 * X 5,
    domSquare (X 6 + X 8 - 1) (-X 7) (1 - X 8) - domSquare (X 6 + X 8 - 1) (-X 7) (-X 8) - 1,
    X 9, X 10]

/-- The derivatives of `u, B₅, B₇, B₈` attached to the letters. -/
@[expose] noncomputable def domSlope : Fin 11 → Fin 4 → DomRing :=
  ![0, 0, 0, 0, 0,
    ![X 5 ^ 2, X 5 * (X 6 - 1), X 5 * X 7, X 5 * X 8],
    ![X 5 ^ 2, X 5 * X 6, X 5 * X 7, X 5 * X 8],
    ![X 5 ^ 2, X 5 * X 6, X 5 * (X 7 - 1), X 5 * X 8],
    ![0, X 5, 0, -X 5], 0, 0]

/-- The derivation attached to a letter. -/
@[expose] noncomputable def domDeriv (k : Fin 11) : Derivation ℤ DomRing DomRing :=
  mkDerivation ℤ ![0, 0, 0, 0, 0, domSlope k 0, domSlope k 1, domSlope k 2, domSlope k 3, 0, 0]

/-- The operator attached to a letter. -/
@[expose] noncomputable def domLetter (k : Fin 11) : Module.End ℤ DomRing :=
  LinearMap.mulLeft ℤ (domMult k) + (domDeriv k).toLinearMap

theorem domLetter_apply (k : Fin 11) (P : DomRing) :
    domLetter k P = domMult k * P + domDeriv k P := rfl

theorem domDeriv_X (k j : Fin 11) : domDeriv k (X j) =
    (![0, 0, 0, 0, 0, domSlope k 0, domSlope k 1, domSlope k 2, domSlope k 3, 0, 0] :
      Fin 11 → DomRing) j := mkDerivation_X _ _ _

private theorem deriv_vals (k : Fin 11) :
    domDeriv k (X 0) = 0 ∧ domDeriv k (X 1) = 0 ∧ domDeriv k (X 2) = 0 ∧
    domDeriv k (X 3) = 0 ∧ domDeriv k (X 4) = 0 ∧ domDeriv k (X 5) = domSlope k 0 ∧
    domDeriv k (X 6) = domSlope k 1 ∧ domDeriv k (X 7) = domSlope k 2 ∧
    domDeriv k (X 8) = domSlope k 3 ∧ domDeriv k (X 9) = 0 ∧ domDeriv k (X 10) = 0 := by
  simp only [domDeriv_X]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem deriv_two (k : Fin 11) : domDeriv k (2 : DomRing) = 0 := by
  simpa using (domDeriv k).map_natCast 2

/-- The derivative of a square along a letter. -/
private theorem deriv_square (k : Fin 11) (a b c : DomRing) :
    domDeriv k (domSquare a b c) =
      2 * a * domDeriv k a * X 0 + 2 * b * domDeriv k b * X 1 +
      2 * (a * domDeriv k b + b * domDeriv k a) * X 2 +
      2 * (a * domDeriv k c + c * domDeriv k a) * X 3 +
      2 * (b * domDeriv k c + c * domDeriv k b) * X 4 - 2 * c * domDeriv k c := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := deriv_vals k
  simp only [domSquare, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, h0, h1, h2,
    h3, h4, deriv_two, smul_eq_mul]
  ring

private theorem deriv_one (k : Fin 11) : domDeriv k (1 : DomRing) = 0 :=
  (domDeriv k).map_one_eq_zero

theorem domDeriv_mul (k : Fin 11) (P Q : DomRing) :
    domDeriv k (P * Q) = P * domDeriv k Q + Q * domDeriv k P := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem domDeriv_eq_zero {k : Fin 11} (hk : domSlope k = 0) : domDeriv k = 0 := by
  refine MvPolynomial.derivation_ext fun j => ?_
  rw [domDeriv_X, hk]
  fin_cases j <;> rfl

private theorem mult_plain (j k : Fin 11) (hk : k < 5 ∨ 8 < k) : domDeriv j (domMult k) = 0 := by
  obtain ⟨a0, a1, a2, a3, a4, -, -, -, -, a9, a10⟩ := deriv_vals j
  have h0 : domDeriv j (domMult 0) = 0 := a0
  have h1 : domDeriv j (domMult 1) = 0 := a1
  have h2 : domDeriv j (X 0 + X 1 + 2 * X 2) = 0 := by
    simp only [map_add, domDeriv_mul, a0, a1, a2, deriv_two]; ring
  have h3 : domDeriv j (-2 * X 3) = 0 := by
    simp only [neg_mul, map_neg, domDeriv_mul, a3, deriv_two]; ring
  have h4 : domDeriv j (-2 * X 3 - 2 * X 4) = 0 := by
    simp only [neg_mul, map_sub, map_neg, domDeriv_mul, a3, a4, deriv_two]; ring
  have h9 : domDeriv j (domMult 9) = 0 := a9
  have h10 : domDeriv j (domMult 10) = 0 := a10
  fin_cases k
  exacts [h0, h1, h2, h3, h4, by simp at hk, by simp at hk, by simp at hk, by simp at hk, h9, h10]

private theorem mult_five : domMult 5 =
    domSquare (X 6 + X 8 - 1) (-X 7) (-X 8) + 1 + X 9 * X 5 := rfl
private theorem mult_six : domMult 6 =
    domSquare (X 6 + X 8) (-X 7) (-X 8) + 1 + X 9 * X 5 := rfl
private theorem mult_seven : domMult 7 =
    domSquare (X 6 + X 8) (1 - X 7) (-X 8) + 1 + X 9 * X 5 := rfl
private theorem mult_eight : domMult 8 = domSquare (X 6 + X 8 - 1) (-X 7) (1 - X 8) -
    domSquare (X 6 + X 8 - 1) (-X 7) (-X 8) - 1 := rfl

private theorem vals_five : domDeriv 5 (X 5) = X 5 ^ 2 ∧ domDeriv 5 (X 6) = X 5 * (X 6 - 1) ∧
    domDeriv 5 (X 7) = X 5 * X 7 ∧ domDeriv 5 (X 8) = X 5 * X 8 ∧ domDeriv 5 (X 9) = 0 := by
  simp only [domDeriv_X]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem vals_six : domDeriv 6 (X 5) = X 5 ^ 2 ∧ domDeriv 6 (X 6) = X 5 * X 6 ∧
    domDeriv 6 (X 7) = X 5 * X 7 ∧ domDeriv 6 (X 8) = X 5 * X 8 ∧ domDeriv 6 (X 9) = 0 := by
  simp only [domDeriv_X]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem vals_seven : domDeriv 7 (X 5) = X 5 ^ 2 ∧ domDeriv 7 (X 6) = X 5 * X 6 ∧
    domDeriv 7 (X 7) = X 5 * (X 7 - 1) ∧ domDeriv 7 (X 8) = X 5 * X 8 ∧
    domDeriv 7 (X 9) = 0 := by
  simp only [domDeriv_X]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem vals_eight : domDeriv 8 (X 5) = 0 ∧ domDeriv 8 (X 6) = X 5 ∧
    domDeriv 8 (X 7) = 0 ∧ domDeriv 8 (X 8) = -X 5 ∧ domDeriv 8 (X 9) = 0 := by
  simp only [domDeriv_X]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem symm_five_six : domDeriv 5 (domMult 6) = domDeriv 6 (domMult 5) := by
  obtain ⟨a5, a6, a7, a8, a9⟩ := vals_five
  obtain ⟨b5, b6, b7, b8, b9⟩ := vals_six
  simp only [mult_five, mult_six, map_add, map_sub, map_neg, deriv_square, domDeriv_mul, deriv_one,
    a5, a6, a7, a8, a9, b5, b6, b7, b8, b9]
  ring

private theorem symm_five_seven : domDeriv 5 (domMult 7) = domDeriv 7 (domMult 5) := by
  obtain ⟨a5, a6, a7, a8, a9⟩ := vals_five
  obtain ⟨b5, b6, b7, b8, b9⟩ := vals_seven
  simp only [mult_five, mult_seven, map_add, map_sub, map_neg, deriv_square, domDeriv_mul,
    deriv_one, a5, a6, a7, a8, a9, b5, b6, b7, b8, b9]
  ring

private theorem symm_five_eight : domDeriv 5 (domMult 8) = domDeriv 8 (domMult 5) := by
  obtain ⟨-, a6, a7, a8, -⟩ := vals_five
  obtain ⟨b5, b6, b7, b8, b9⟩ := vals_eight
  simp only [mult_five, mult_eight, map_add, map_sub, map_neg, deriv_square, domDeriv_mul,
    deriv_one, a6, a7, a8, b5, b6, b7, b8, b9]
  ring

private theorem symm_six_seven : domDeriv 6 (domMult 7) = domDeriv 7 (domMult 6) := by
  obtain ⟨a5, a6, a7, a8, a9⟩ := vals_six
  obtain ⟨b5, b6, b7, b8, b9⟩ := vals_seven
  simp only [mult_six, mult_seven, map_add, map_sub, map_neg, deriv_square, domDeriv_mul, deriv_one,
    a5, a6, a7, a8, a9, b5, b6, b7, b8, b9]
  ring

private theorem symm_six_eight : domDeriv 6 (domMult 8) = domDeriv 8 (domMult 6) := by
  obtain ⟨-, a6, a7, a8, -⟩ := vals_six
  obtain ⟨b5, b6, b7, b8, b9⟩ := vals_eight
  simp only [mult_six, mult_eight, map_add, map_sub, map_neg, deriv_square, domDeriv_mul, deriv_one,
    a6, a7, a8, b5, b6, b7, b8, b9]
  ring

private theorem symm_seven_eight : domDeriv 7 (domMult 8) = domDeriv 8 (domMult 7) := by
  obtain ⟨-, a6, a7, a8, -⟩ := vals_seven
  obtain ⟨b5, b6, b7, b8, b9⟩ := vals_eight
  simp only [mult_seven, mult_eight, map_add, map_sub, map_neg, deriv_square, domDeriv_mul,
    deriv_one, a6, a7, a8, b5, b6, b7, b8, b9]
  ring

private theorem slope_zero_of_plain (k : Fin 11) (hk : k < 5 ∨ 8 < k) : domSlope k = 0 := by
  fin_cases k <;> first | rfl | simp at hk

private theorem cases_letter (k : Fin 11) :
    (k < 5 ∨ 8 < k) ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
  revert k; decide

theorem domDeriv_mult_symm (j k : Fin 11) :
    domDeriv j (domMult k) = domDeriv k (domMult j) := by
  rcases cases_letter j with hj | hj
  · rw [mult_plain k j hj, domDeriv_eq_zero (slope_zero_of_plain j hj)]; rfl
  rcases cases_letter k with hk | hk
  · rw [mult_plain j k hk, domDeriv_eq_zero (slope_zero_of_plain k hk)]; rfl
  rcases hj with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
  exacts [rfl, symm_five_six, symm_five_seven, symm_five_eight, symm_five_six.symm, rfl,
    symm_six_seven, symm_six_eight, symm_five_seven.symm, symm_six_seven.symm, rfl,
    symm_seven_eight, symm_five_eight.symm, symm_six_eight.symm, symm_seven_eight.symm, rfl]

private theorem comm_of_coeff {j k : Fin 11}
    (h5 : domDeriv j (domDeriv k (X 5)) = domDeriv k (domDeriv j (X 5)))
    (h6 : domDeriv j (domDeriv k (X 6)) = domDeriv k (domDeriv j (X 6)))
    (h7 : domDeriv j (domDeriv k (X 7)) = domDeriv k (domDeriv j (X 7)))
    (h8 : domDeriv j (domDeriv k (X 8)) = domDeriv k (domDeriv j (X 8))) (P : DomRing) :
    domDeriv j (domDeriv k P) = domDeriv k (domDeriv j P) := by
  have key : ⁅domDeriv j, domDeriv k⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero]
    obtain ⟨a0, a1, a2, a3, a4, -, -, -, -, a9, a10⟩ := deriv_vals j
    obtain ⟨b0, b1, b2, b3, b4, -, -, -, -, b9, b10⟩ := deriv_vals k
    have hz (n : Fin 11) (ha : domDeriv j (X n) = 0) (hb : domDeriv k (X n) = 0) :
        domDeriv j (domDeriv k (X n)) = domDeriv k (domDeriv j (X n)) := by
      rw [ha, hb, map_zero, map_zero]
    fin_cases i
    exacts [hz 0 a0 b0, hz 1 a1 b1, hz 2 a2 b2, hz 3 a3 b3, hz 4 a4 b4, h5, h6, h7, h8,
      hz 9 a9 b9, hz 10 a10 b10]
  have h := DFunLike.congr_fun key P
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at h
  exact h

private theorem comm_five_six (P : DomRing) :
    domDeriv 5 (domDeriv 6 P) = domDeriv 6 (domDeriv 5 P) := by
  obtain ⟨a5, a6, a7, a8, -⟩ := vals_five
  obtain ⟨b5, b6, b7, b8, -⟩ := vals_six
  refine comm_of_coeff ?_ ?_ ?_ ?_ P
  · simp only [a5, b5, pow_two, domDeriv_mul]
  all_goals
    simp only [a5, a6, a7, a8, b5, b6, b7, b8, domDeriv_mul, map_sub, deriv_one]
    try ring

private theorem comm_five_seven (P : DomRing) :
    domDeriv 5 (domDeriv 7 P) = domDeriv 7 (domDeriv 5 P) := by
  obtain ⟨a5, a6, a7, a8, -⟩ := vals_five
  obtain ⟨b5, b6, b7, b8, -⟩ := vals_seven
  refine comm_of_coeff ?_ ?_ ?_ ?_ P
  · simp only [a5, b5, pow_two, domDeriv_mul]
  all_goals
    simp only [a5, a6, a7, a8, b5, b6, b7, b8, domDeriv_mul, map_sub, deriv_one]
    try ring

private theorem comm_five_eight (P : DomRing) :
    domDeriv 5 (domDeriv 8 P) = domDeriv 8 (domDeriv 5 P) := by
  obtain ⟨a5, a6, a7, a8, -⟩ := vals_five
  obtain ⟨b5, b6, b7, b8, -⟩ := vals_eight
  refine comm_of_coeff ?_ ?_ ?_ ?_ P
  · simp only [a5, b5, map_zero, pow_two, domDeriv_mul]; ring
  all_goals
    simp only [a5, a6, a7, a8, b5, b6, b7, b8, domDeriv_mul, map_sub, map_neg, map_zero, deriv_one]
    ring

private theorem comm_six_seven (P : DomRing) :
    domDeriv 6 (domDeriv 7 P) = domDeriv 7 (domDeriv 6 P) := by
  obtain ⟨a5, a6, a7, a8, -⟩ := vals_six
  obtain ⟨b5, b6, b7, b8, -⟩ := vals_seven
  refine comm_of_coeff ?_ ?_ ?_ ?_ P
  · simp only [a5, b5, pow_two, domDeriv_mul]
  all_goals
    simp only [a5, a6, a7, a8, b5, b6, b7, b8, domDeriv_mul, map_sub, deriv_one]
    try ring

private theorem comm_six_eight (P : DomRing) :
    domDeriv 6 (domDeriv 8 P) = domDeriv 8 (domDeriv 6 P) := by
  obtain ⟨a5, a6, a7, a8, -⟩ := vals_six
  obtain ⟨b5, b6, b7, b8, -⟩ := vals_eight
  refine comm_of_coeff ?_ ?_ ?_ ?_ P
  · simp only [a5, b5, map_zero, pow_two, domDeriv_mul]; ring
  all_goals
    simp only [a5, a6, a7, a8, b5, b6, b7, b8, domDeriv_mul, map_neg, map_zero]
    ring

private theorem comm_seven_eight (P : DomRing) :
    domDeriv 7 (domDeriv 8 P) = domDeriv 8 (domDeriv 7 P) := by
  obtain ⟨a5, a6, a7, a8, -⟩ := vals_seven
  obtain ⟨b5, b6, b7, b8, -⟩ := vals_eight
  refine comm_of_coeff ?_ ?_ ?_ ?_ P
  · simp only [a5, b5, map_zero, pow_two, domDeriv_mul]; ring
  all_goals
    simp only [a5, a6, a7, a8, b5, b6, b7, b8, domDeriv_mul, map_sub, map_neg, map_zero, deriv_one]
    ring

private theorem deriv_comm (j k : Fin 11) (P : DomRing) :
    domDeriv j (domDeriv k P) = domDeriv k (domDeriv j P) := by
  rcases cases_letter j with hj | hj
  · rw [domDeriv_eq_zero (slope_zero_of_plain j hj)]; simp
  rcases cases_letter k with hk | hk
  · rw [domDeriv_eq_zero (slope_zero_of_plain k hk)]; simp
  rcases hj with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl
  exacts [rfl, comm_five_six P, comm_five_seven P, comm_five_eight P, (comm_five_six P).symm, rfl,
    comm_six_seven P, comm_six_eight P, (comm_five_seven P).symm, (comm_six_seven P).symm, rfl,
    comm_seven_eight P, (comm_five_eight P).symm, (comm_six_eight P).symm,
    (comm_seven_eight P).symm, rfl]

/-- The letters commute. -/
theorem domLetter_commute (j k : Fin 11) : Commute (domLetter j) (domLetter k) := by
  refine LinearMap.ext fun P => ?_
  have h1 := domDeriv_mult_symm j k
  have h2 := deriv_comm j k P
  change domLetter j (domLetter k P) = domLetter k (domLetter j P)
  rw [domLetter_apply j, domLetter_apply k, domLetter_apply k, domLetter_apply j, map_add,
    map_add, domDeriv_mul, domDeriv_mul, h1, h2]
  ring

/-- The algebra generated by the letters. -/
noncomputable abbrev DomLetterAlg : Subalgebra ℤ (Module.End ℤ DomRing) :=
  Algebra.adjoin ℤ (Set.range domLetter)

instance : IsMulCommutative DomLetterAlg :=
  Algebra.isMulCommutative_adjoin ℤ (by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _
    exact domLetter_commute j k)

/-- The action of a polynomial in the letters. -/
@[expose] noncomputable def domWord : DomRing →ₐ[ℤ] Module.End ℤ DomRing :=
  DomLetterAlg.val.comp (aeval fun k => ⟨domLetter k, Algebra.subset_adjoin ⟨k, rfl⟩⟩)

@[simp] theorem domWord_X (k : Fin 11) : domWord (X k) = domLetter k := by simp [domWord]

end QED.ChainProof.SetDModel
