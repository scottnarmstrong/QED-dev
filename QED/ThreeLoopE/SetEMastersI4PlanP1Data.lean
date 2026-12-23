/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactP1Prune
public import QED.ThreeLoopE.SetEMastersI4PlanFastEqual

/-!
# Set (e), master I₄: collected endpoint values

A collected endpoint value is a list of integer polynomials over six times the
common ray denominator, each attached to a product of indexed factors.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

/-- The primitive expression with the given factor index. -/
def i4P1CertFactor (i : ℕ) : I4ExactFiniteValue :=
  if i = 0 then .sub (.logarithm ⟨[1, 1], [1]⟩) (.logarithm ⟨[1, 1], [0, 1]⟩)
  else if i = 3 then
    .add (.logarithm ⟨[1, 3, 3], [1, 2, 1]⟩) (.mul (.constant 2) (.logarithm ⟨[1, 1], [1]⟩))
  else if i < 4 then .logarithm (i4ExactLogBasis i)
  else if i = 4 then .piSquared
  else if i = 5 then .zetaThree
  else if i < 100 then .dilogarithm (i4ExactP1DilogArgs.getD (i - 6) (.constant 0))
  else .trilogarithm (i4ExactP1TrilogArgs.getD (i - 100) (.constant 0))

/-- Expression for one collected monomial. -/
def i4P1CertTerm (q : List ℤ × List ℕ) : I4ExactFiniteValue :=
  q.2.foldr (fun i A => .mul (i4P1CertFactor i) A)
    (.rational ⟨q.1.map fun n : ℤ => (n : ℚ) / 6, i4ExactP1Common⟩)

/-- Expression for a list of collected monomials. -/
def i4P1CertValue (u : List (List ℤ × List ℕ)) : I4ExactFiniteValue :=
  i4ExactFiniteListSum (u.map i4P1CertTerm)

/-- Compare the finite parts of weighted atoms at one endpoint with collected data. -/
def i4P1CertCheck (e s : I4ExactRational) (u : List I4ExactP1Term)
    (v : List (List ℤ × List ℕ)) : Bool :=
  match i4ExactSum (i4ExactP1TermValue e s) u with
  | some A => i4KronEqual A (i4P1CertValue v)
  | none => false

end QED.ThreeLoopE

end
