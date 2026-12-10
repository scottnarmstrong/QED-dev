/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactRational

/-!
# Set (e), master I₄: certified polynomial quotients

Long division supplies a candidate quotient. Equality of the
coefficient lists verifies the result before the certificate is used
to clear denominators of a finite rational expression.
-/

@[expose] public section

namespace QED.ThreeLoopE

/-- Candidate quotient from long division in descending degree order. -/
def I4ExactPolynomial.quotientCandidate (d : I4ExactPolynomial) :
    ℕ → I4ExactPolynomial → I4ExactPolynomial
  | 0, _ => []
  | n + 1, p =>
    let p := I4ExactPolynomial.trim p
    if p.isEmpty || p.length < d.length then [] else
      let c := p.getLastD 0 / d.getLastD 0
      let shift := List.replicate (p.length - d.length) 0
      let q := shift ++ [c]
      let r := I4ExactPolynomial.add p (shift ++ I4ExactPolynomial.scale (-c) d)
      I4ExactPolynomial.add q (I4ExactPolynomial.quotientCandidate d n r)

/-- Trim the quotient candidate, using coefficient scaling for constant divisors. -/
def I4ExactPolynomial.quotientGuess (p d : I4ExactPolynomial) : I4ExactPolynomial :=
  I4ExactPolynomial.trim (match d with
    | [a] => I4ExactPolynomial.scale a⁻¹ p
    | _ => I4ExactPolynomial.quotientCandidate d p.length p)

/-- Check the quotient obtained by exact polynomial division. -/
def I4ExactPolynomial.quotientChecked (p d : I4ExactPolynomial) : Option I4ExactPolynomial :=
  let d := I4ExactPolynomial.trim d
  let q := I4ExactPolynomial.quotientGuess p d
  if I4ExactPolynomial.trim (I4ExactPolynomial.mul q d) = I4ExactPolynomial.trim p then some q
  else none

theorem i4_exact_poly_quotient_checked_sound {p d q : I4ExactPolynomial}
    (h : I4ExactPolynomial.quotientChecked p d = some q) (y : ℝ) :
    I4ExactPolynomial.value y q * I4ExactPolynomial.value y d = I4ExactPolynomial.value y p := by
  unfold I4ExactPolynomial.quotientChecked at h
  dsimp only at h
  split at h
  next hP =>
    obtain rfl := Option.some.inj h
    have H := congrArg (I4ExactPolynomial.value y) hP
    simpa only [i4_exact_poly_value_trim, i4_exact_poly_value_mul] using H
  next => contradiction

/-- Scale an exact rational value by a polynomial and return the polynomial result. -/
def I4ExactRational.clearDenominator (d : I4ExactPolynomial) (r : I4ExactRational) :
    Option I4ExactPolynomial :=
  if r.zeroTest then some [] else
    if r.denominatorTest then
      I4ExactPolynomial.quotientChecked (I4ExactPolynomial.mul d r.numerator) r.denominator
    else none

theorem i4_exact_rational_clear_denominator_sound {y : ℝ} (hy : 0 < y)
    {d p : I4ExactPolynomial} {r : I4ExactRational}
    (h : r.clearDenominator d = some p) :
    I4ExactPolynomial.value y d * r.value y = I4ExactPolynomial.value y p := by
  unfold I4ExactRational.clearDenominator at h
  split at h
  next hz =>
    obtain rfl := Option.some.inj h
    rw [i4_exact_rational_value_zero _ _ hz, mul_zero, I4ExactPolynomial.value]
  next =>
    split at h
    next hd =>
      have H := i4_exact_poly_quotient_checked_sound h y
      rw [i4_exact_poly_value_mul] at H
      rw [I4ExactRational.value, ← mul_div_assoc, div_eq_iff
        (i4_exact_rational_denominator_ne hy hd), H]
    next => contradiction

end QED.ThreeLoopE

end
