/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactLookup

/-!
# Set (e), master I₄: factoring logarithmic arguments

The four positive polynomials in the projective coordinate
generate the logarithms in the P1 reciprocal endpoint formulas.
Checked equality verifies the supplied rational factorization.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

/-- Polynomial factors of the P1 logarithmic arguments. -/
def i4ExactLogBasis : ℕ → I4ExactRational
  | 0 => ⟨[0, 1], [1]⟩
  | 1 => ⟨[1, 1], [1]⟩
  | 2 => ⟨[1, 2], [1]⟩
  | 3 => ⟨[1, 3, 3], [1]⟩
  | _ => .constant 1

theorem i4_exact_log_basis_pos {y : ℝ} (hy : 0 < y) (i : ℕ) :
    0 < (i4ExactLogBasis i).value y := by
  match i with
  | 0 | 1 | 2 | 3 => exact i4_exact_rational_value_positive hy (by decide)
  | i + 4 => simp [i4ExactLogBasis, i4_exact_rational_value_constant]

/-- Signed integer powers of the positive polynomial factors. -/
def i4ExactLogFactorProduct : List (ℕ × ℤ) → I4ExactRational
  | [] => .constant 1
  | a :: u => (i4ExactIntPow (i4ExactLogBasis a.1) a.2).mul (i4ExactLogFactorProduct u)

private theorem log_factor_power_value (y : ℝ) (i : ℕ) (n : ℤ) :
    (i4ExactIntPow (i4ExactLogBasis i) n).value y = (i4ExactLogBasis i).value y ^ n := by
  have H (r : I4ExactRational) (m : ℕ) : (i4ExactNatPow r m).value y = r.value y ^ m := by
    induction m with
    | zero => simp [i4ExactNatPow, i4_exact_rational_value_constant]
    | succ m ih => rw [i4ExactNatPow, i4_exact_rational_value_mul, ih, pow_succ]
  cases n
  · exact H _ _
  · rw [i4ExactIntPow, i4_exact_rational_value_inv, H, zpow_negSucc]

private theorem log_factor_product_pos {y : ℝ} (hy : 0 < y) (u : List (ℕ × ℤ)) :
    0 < (i4ExactLogFactorProduct u).value y := by
  induction u with
  | nil => simp [i4ExactLogFactorProduct, i4_exact_rational_value_constant]
  | cons a u ih =>
    rw [i4ExactLogFactorProduct, i4_exact_rational_value_mul, log_factor_power_value]
    exact mul_pos (zpow_pos (i4_exact_log_basis_pos hy a.1) _) ih

/-- Expand the logarithm of a product of the basis factors. -/
def i4ExactLogFactorMonomials (u : List (ℕ × ℤ)) : List I4ExactMonomial :=
  u.map fun q => (.constant q.2, [q.1])

theorem i4_exact_log_factor_monomials_sound {y : ℝ} (hy : 0 < y) {g : ℕ → ℝ}
    (u : List (ℕ × ℤ)) (hu : ∀ q ∈ u, g q.1 = log ((i4ExactLogBasis q.1).value y)) :
    log ((i4ExactLogFactorProduct u).value y) =
      i4ExactMonomialValue y g (i4ExactLogFactorMonomials u) := by
  induction u with
  | nil => simp [i4ExactLogFactorProduct, i4ExactLogFactorMonomials, i4ExactMonomialValue,
      i4_exact_rational_value_constant]
  | cons a u ih =>
    have h₁ := (zpow_pos (i4_exact_log_basis_pos hy a.1) a.2).ne'
    have h₂ := (log_factor_product_pos hy u).ne'
    have ha := hu a (List.mem_cons_self)
    have h := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))
    rw [i4ExactLogFactorProduct, i4_exact_rational_value_mul, log_factor_power_value,
      log_mul h₁ h₂, log_zpow, h]
    simp only [i4ExactLogFactorMonomials, i4ExactMonomialValue, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, i4_exact_rational_value_constant,
      Rat.cast_intCast, ha]

/-- Recover a supplied factorization and verify it after fixing the irrelevant sign. -/
def i4ExactLogResolve (table : List (I4ExactRational × List (ℕ × ℤ)))
    (r : I4ExactRational) : Option (List I4ExactMonomial) :=
  if r.zeroTest then some [] else do
    let r := if r.negativeTest then r.neg else r
    let u ← i4ExactLookup r table
    let q := i4ExactLogFactorProduct u
    if r.denominatorTest && q.denominatorTest && r.equalTest q then
      return i4ExactLogFactorMonomials u
    else none

private theorem i4_exact_log_fix_sign (r : I4ExactRational) (y : ℝ) :
    log ((if r.negativeTest then r.neg else r).value y) = log (r.value y) := by
  split
  · rw [i4_exact_rational_value_neg, log_neg_eq_log]
  · rfl

theorem i4_exact_log_resolve_sound {y : ℝ} (hy : 0 < y) {g : ℕ → ℝ}
    {table : List (I4ExactRational × List (ℕ × ℤ))}
    (hg : ∀ u, (∃ q, (q, u) ∈ table) →
      ∀ p ∈ u, g p.1 = log ((i4ExactLogBasis p.1).value y))
    {r : I4ExactRational} {P : List I4ExactMonomial} (h : i4ExactLogResolve table r = some P) :
    log (r.value y) = i4ExactMonomialValue y g P := by
  unfold i4ExactLogResolve at h
  split at h
  next hz =>
    rw [← Option.some.inj h, i4_exact_rational_value_zero _ _ hz, log_zero]
    rfl
  next =>
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, _⟩ := i4_exact_lookup_sound hy hu
    let R := if r.negativeTest then r.neg else r
    let S := i4ExactLogFactorProduct u
    change (if (R.denominatorTest && S.denominatorTest && R.equalTest S) = true then
      some (i4ExactLogFactorMonomials u) else none) = some P at h
    by_cases ht : (R.denominatorTest && S.denominatorTest && R.equalTest S) = true
    · rw [ite_eq_left ht] at h
      simp only [Bool.and_eq_true] at ht
      rw [← Option.some.inj h, ← i4_exact_log_fix_sign r y]
      change log (R.value y) = _
      rw [i4_exact_rational_value_eq hy ht.1.1 ht.1.2 ht.2]
      exact i4_exact_log_factor_monomials_sound hy u (hg u ⟨q, hq⟩)
    · rw [ite_eq_right ht] at h
      contradiction

end QED.ThreeLoopE

end
