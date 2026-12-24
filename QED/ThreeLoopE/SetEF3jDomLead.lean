/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly

/-!
# Leading coefficients of the soft terms of f3j

Along the soft face `C` (lines `0, 3`) a monomial `w ^ k z ^ c` has order `2 k + c`, along `D`
(lines `0, 1, 3, 4`) a monomial `v ^ j w ^ k y ^ b z ^ c` has order `2 j + 2 k + b + c`. The kernel
checks that the numerator of f3j starts at order one along `C` and at order two along `D`, and that
its leading part agrees with that of the soft term, identically in `d` and in the other variables.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-- The order of a label along `C`. -/
def jpOrdC : List ℤ → ℤ
  | [_, _, k, _, c, _] => 2 * k + c
  | _ => 0

/-- The order of a label along `D`. -/
def jpOrdD : List ℤ → ℤ
  | [_, j, k, _, c, b] => 2 * j + 2 * k + b + c
  | _ => 0

/-- The part of order at most `n`. -/
def jpLow (o : List ℤ → ℤ) (n : ℤ) (l : LinComb) : LinComb := l.filter fun t => decide (o t.1 ≤ n)

/-- Whether two combinations have the same terms, up to the factor `c`. -/
def jpSame (c : ℤ) (l m : LinComb) : Bool :=
  (LinComb.add (LinComb.smul [-c] l) m).isEmpty

/-- **Leading coefficients along the soft faces.** No term of the numerator has order zero along
`C` or order at most one along `D`; the parts of order one along `C` agree (`jpC4` carries a factor
four), and so do the parts of order two along `D`. -/
theorem jp_lead : (jpLow jpOrdC 0 jpN).isEmpty = true ∧
    jpSame 4 (jpLow jpOrdC 1 jpN) (jpLow jpOrdC 1 (jpC4 jpN)) = true ∧
    (jpLow jpOrdD 1 jpN).isEmpty = true ∧
    jpSame 1 (jpLow jpOrdD 2 jpN) (jpLow jpOrdD 2 jpD) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3j
