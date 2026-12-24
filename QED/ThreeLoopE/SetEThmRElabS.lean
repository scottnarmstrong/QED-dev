/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRElab

/-!
# The elaborator for the data of Theorem R: mass shapes and soft letters

Untrusted functions for the terms of f3b and f3g with a mass insertion or a soft letter. Here the
digit 2 is `y = 1 - x` and the digit 8 is `1 / V` (`V` is the block parameter and `x` the electron
fraction of the self-energy block) in all numerators without the third loop momentum.
-/

public section

namespace QED.ThreeLoopE.ThmR.El

/-- The sum of two packed polynomials. -/
def add (p q : Pk) : Pk := clr <| q.fold ad p

/-- A packed polynomial as a multiplication. -/
def mulO (l : List (ℕ × ℤ)) : Op := l.map fun t => (none, t.1, t.2)

/-- The variables of `p` in `vs` are replaced by the operators `ops`. -/
def subst (ops : Array Op) (vs : List ℕ) (p : Pk) : Pk :=
  clr <| horner ops vs (p.toList.map fun t => (t.1 % V 9, {(t.1 / V 9 * V 9, t.2)}))

/-- The product with `2 f / V`, where `f = 2 + (d ^ 2 - 4) x / 2`. -/
def shF : Pk → Pk := act <| mulO [(V 8 + 2 * V 9, 1), (V 8 + 2 * V 9 + V 2, -1), (V 8 + V 2, 4)]

/-- The product with `2 ρ`, where `ρ = x (2 - x) (2 + (d - 2) x)`. -/
def shR : Pk → Pk := act <| mulO [(V 9, 2), (V 9 + V 2, -2), (V 2, 4), (V 9 + 2 * V 2, -2),
  (V 9 + 3 * V 2, 2), (3 * V 2, -4)]

/-- The product with the hard factor of the letter `D`,
`64 (d - 1) (d - 2) (x (8 - 2 (d - 2) x ^ 2 + (d ^ 2 - 4) / V) - 4 (d - 2) / V)`. -/
def hard (p : Pk) : Pk :=
  let x := act <| mulO [(0, 1), (V 2, -1)]
  let d2 := act <| mulO [(V 9, 1), (0, -2)]
  let q := add (act (mulO [(0, 8), (V 8 + 2 * V 9, 1), (V 8, -4)]) p)
    (act (mulO [(0, -2)]) (x (x (d2 p))))
  act (mulO [(V 9, 64), (0, -64)]) <| d2 <| add (x q) (act (mulO [(V 8, -4)]) (d2 p))

/-- Twice the soft letter `E` of f3b: the first order in the mean of `k₂` without its covariances,
times `2 z - z ^ 2 + d w`. -/
def softE (p : Pk) : Pk := act (mulO [(V 1, 2), (2 * V 1, -1), (V 9 + V 6, 1)]) <|
  part [1, 4, 5, 6, 7] 0 <| act [(some 1, 0, 1)] p

/-- The lists with the lengths `ls` of monomials with `n` powers and a coefficient modulo 8, from
the digits `l`. -/
def polysOf (n : ℕ) (ls l : List ℕ) : List ThmR.Poly :=
  let m := (rows (n + 1) (l.length / (n + 1)) l).map fun x =>
    (x.take n, let c := x.getD n 0; if c = 7 then (-1 : ℤ) else c)
  (ls.foldl (fun s k => (s.1.drop k, s.2 ++ [s.1.take k])) (m, [])).2

end QED.ThreeLoopE.ThmR.El
