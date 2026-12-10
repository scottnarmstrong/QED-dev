/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactMonomial

/-!
# Set (e), master I₄: lookup of rational transcendental arguments

The lookup of a logarithm, dilogarithm or trilogarithm argument
uses a checked rational identity. The value attached to an entry
can be any expression verified at its representative.
-/

@[expose] public section

namespace QED.ThreeLoopE

variable {α : Type*}

/-- Rational Horner evaluation for the initial inexpensive lookup test. -/
def I4ExactPolynomial.sample : I4ExactPolynomial → ℚ
  | [] => 0
  | a :: p => a + 7 * I4ExactPolynomial.sample p

/-- Rational sample used to discard entries before testing full equality. -/
def I4ExactRational.sample (r : I4ExactRational) : ℚ :=
  r.numerator.sample / r.denominator.sample

/-- Lookup of a rational function by an exact equality test. -/
def i4ExactLookup (r : I4ExactRational) : List (I4ExactRational × α) → Option α
  | [] => none
  | a :: u =>
    if (r.sample == a.1.sample) && r.denominatorTest && a.1.denominatorTest && r.equalTest a.1
    then some a.2 else i4ExactLookup r u

theorem i4_exact_lookup_sound {y : ℝ} (hy : 0 < y)
    {r : I4ExactRational} {u : List (I4ExactRational × α)} {a : α}
    (h : i4ExactLookup r u = some a) :
    ∃ q, (q, a) ∈ u ∧ r.value y = q.value y := by
  induction u with
  | nil => simp [i4ExactLookup] at h
  | cons p u ih =>
    unfold i4ExactLookup at h
    split at h
    next ht =>
      rw [← Option.some.inj h]
      simp only [Bool.and_eq_true] at ht
      exact ⟨p.1, by simp, i4_exact_rational_value_eq hy ht.1.1.2 ht.1.2 ht.2⟩
    next =>
      obtain ⟨q, hq, hv⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hv⟩

end QED.ThreeLoopE

end
