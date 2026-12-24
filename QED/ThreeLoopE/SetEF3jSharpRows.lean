/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpDefs
public import QED.ThreeLoopE.SetEF3jSharpLow

/-!
# The numerators of `jSharp - jSub`

For a forest `S` with `A` the difference of the two terms at the same exponentials of the blocks
`{1, 4}`, `{0, 3}` has a part `jsR1 S` with the on-shell exponential of the lines `2, 5` and a part
`jsPh S` with the difference of the two exponentials. This file contains the signed sums over the forests and the numerators of the terms
with `P`. The kernel checks are in `SetEF3jSharpChkA`, `SetEF3jSharpChkB`, `SetEF3jSharpChkQ`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-- `2 (d + 2) (d - 1)` times the difference of the on-shell parts of the two subtractions `A`. -/
def jsR1 (S : JForest) : LinComb :=
  jpSum [(jpDen, jsOs S), (jpDen, jsPh S), ([-1], jpA2 (jsBase S))]

/-- The signed sum at `t = 1` of a numerator of the forests with `A`, times four. -/
def jsSa (X : JForest → LinComb) : LinComb := jpSum [([4], X .A), ([-4], X .AD)]

/-- The signed sum at `t = 0`, times four. -/
def jsSb (X : JForest → LinComb) : LinComb :=
  jpSum [([1], X .AC), ([-1], X .ACD), ([4], X .PA), ([-1], X .PAC)]

/-- The part of `jsSb` with `P`. -/
def jsSp (X : JForest → LinComb) : LinComb := jpSum [([4], X .PA), ([-1], X .PAC)]

/-- The difference of the two signed sums. -/
def jsSd (X : JForest → LinComb) : LinComb := jpSum [([1], jsSa X), ([-1], jsSb X)]

/-- The exponents of the block `{2, 5}`: `u ^ 0 x ^ a` with `1 ≤ a` if `i` is false, `u x ^ a` with
`0 ≤ a` if `i` is true. -/
def jsV (i : Bool) (m : JMon) : Bool :=
  intIsZero (Int.sub m.i (bif i then 1 else 0)) && jpPos (Int.add m.a (bif i then 1 else 0)) &&
    intIsZero m.a'

/-! ### The terms with `P` -/

/-- A label `u ^ i v ^ j w ^ k x ^ a z ^ c y ^ b` with `a₀ ≤ a`, `0 ≤ b`, and with positive order of
the outer block: `k = 0`, `2 ≤ c` or `k = 1`, `0 ≤ c`. -/
def jsLab (i j a₀ : ℤ) (t : List ℤ × Poly) : Bool :=
  match t.1 with
  | [i', j', k, a, c, b] => intIsZero (Int.sub i' i) && intIsZero (Int.sub j' j) &&
      jpPos (Int.add (Int.sub a a₀) 1) && jpPos (Int.add b 1) &&
      ((intIsZero k && jpPos (Int.add c (-1))) ||
        (intIsZero (Int.add k (-1)) && jpPos (Int.add c 1)))
  | _ => false

/-- Four times the numerator of `P (1 - C)`. -/
def jsQ : LinComb := jpSum [([4], jpP jpN), ([-1], jpP (jpC4 jpN))]

/-- Its part of degree one in `u`. -/
def jsQ1 : LinComb := jpU jsQ

/-- The part without `u`, divided by `(1 - x) ^ 2`: its terms from `x ^ 0` and from `x ^ 3`. -/
def jsQ0 : LinComb := jsQ.filterMap fun t => match t.1 with
  | [i, j, k, a, c, b] => bif intIsZero i then bif intIsZero a then some t else
      bif intIsZero (Int.sub a 3) then some ([i, j, k, 1, c, b], t.2) else none else none
  | _ => none

/-- Multiplication by `x ^ 2 - 2 x`. -/
def jsXX (l : LinComb) : LinComb := LinComb.add
  (l.map fun t => match t.1 with
    | [i, j, k, a, c, b] => ([i, j, k, Int.add a 1, c, b], Poly.smul (-2) t.2)
    | _ => t)
  (l.map fun t => match t.1 with
    | [i, j, k, a, c, b] => ([i, j, k, Int.add a 2, c, b], t.2)
    | _ => t)

/-- The numerator of the pilot terms with `P A`, times `8 (d + 2) (d - 1)`. -/
def jsQA : LinComb := jpSum [([4], jpA2 (jpP jpN)), ([-1], jpA2 (jpP (jpC4 jpN)))]

/-- Its part without `u`. -/
def jsQM : LinComb := jpSum [([1], jsQA), (Poly.smul (-2) jpDen, jsQ1)]

end QED.ThreeLoopE.SetEF3j
