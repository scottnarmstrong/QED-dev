/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertPoly
public import QED.ThreeLoopE.SetEF3jTable
public import QED.ThreeLoopE.SetEF3jDomInt

/-!
# The numerators of the forest terms of f3j

A numerator is a polynomial in `u = V⁻¹`, `v = W⁻¹`, `w = T⁻¹`, in the electron fractions
`x, y, z` of the three blocks, and in `d`. It is stored as a sorted `LinComb` whose label
`[i, j, k, a, c, b]` stands for `u ^ i v ^ j w ^ k x ^ a z ^ c y ^ b`. The common factor
`-(d - 1) (d - 2)` of the mean is left out.

The operations of the forest are maps of such polynomials.

* `jpP` (ultraviolet, all loops of `{1, 2, 4, 5}`): the part of degree three in `u, v`.
* `jpC4` (soft, the lines `0` and `3`): the part of degree one in `z` and zero in `w`, with `z`
  replaced by the full mean `E[D₃] / 2` of the lifted label; `4 (E[D₃] / 2) = 4 z - 2 z² + d w`.
  The inner factor `jpK` is the leading coefficient of the numerator of f3j itself.
* `jpA2` (ultraviolet, the lines `2` and `5`, on-shell mass): `u (c₀ + c₁ x)` is kept, and
  `(6 c₀ + 4 c₁) / (d² + 2)` times half of `ρ = x (2 - x) (2 + (d - 2) x)` is added. This is
  `M f / 2 + N (3 x - 2)` in the on-shell scheme; everything is multiplied by `2 (d² + 2)`.
* `jpD` (soft, the lines `0, 1, 3, 4`): `16 h · 4 E[D₃ D₄]`, the lift of the plain label.

This file contains the computable definitions.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-! ### Products -/

/-- Sum of labels; a missing entry counts as zero. -/
def jpLab : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => Int.add a b :: jpLab l m

/-- Product by one term. -/
def jpShift (t : List ℤ × Poly) (l : LinComb) : LinComb :=
  l.map fun s => (jpLab t.1 s.1, Poly.mul t.2 s.2)

/-- Product. The shorter factor should come first. -/
def jpMul (m l : LinComb) : LinComb := LinComb.sumTree 12 (m.map fun t => jpShift t l)

/-- Sum of a list of combinations with integer weights in `d`. -/
def jpSum (ls : List (Poly × LinComb)) : LinComb :=
  LinComb.sumTree 12 (ls.map fun s => LinComb.smul s.1 s.2)

/-! ### The numerator of f3j -/

/-- The coefficients of `(1 - r) ^ n`. -/
def jpBin : ℕ → Poly
  | 0 => [1]
  | n + 1 => Poly.mul [1, -1] (jpBin n)

/-- The terms `cₑ r ^ e` of `p` times a polynomial with label `f e`, from the exponent `e` on. -/
def jpPow (f : ℤ → List ℤ) (q : Poly) : ℤ → Poly → LinComb
  | _, [] => []
  | e, c :: p => (f e, Poly.smul c q) :: jpPow f q (Int.add e 1) p

/-- Replace the last variable `R` of every label by `1 - r` and move it to the front:
`[k, l, e] ↦ [e', k, l]`. -/
def jpFlip (l : LinComb) : LinComb :=
  LinComb.sumTree 12 (l.map fun t => match t.1 with
    | [a, c, b] => jpPow (fun e => [e, a, c]) t.2 0 (jpBin b.toNat)
    | _ => [t])

/-- The rows of one block, with the photon fractions in the order `[X, Z, Y]`. -/
def jpBlk (l : List JRow) : LinComb :=
  l.map fun r => ([.ofNat r.1, .ofNat r.2.2.1, .ofNat r.2.1], r.2.2.2)

/-- The numerator of f3j without the factor `-(d - 1) (d - 2)`: the table with the photon
fractions `X, Y, Z` replaced by `1 - x, 1 - y, 1 - z`. -/
def jpN : LinComb :=
  jTable.flatMap fun b => (jpFlip (jpFlip (jpFlip (jpBlk b.2)))).map fun t =>
    (.ofNat b.1.1 :: .ofNat b.1.2.1 :: .ofNat b.1.2.2 :: t.1, t.2)

/-! ### The operations -/

/-- The part of degree three in `u, v`. -/
def jpP (l : LinComb) : LinComb :=
  l.filter fun t => match t.1 with
    | i :: j :: _ => intIsZero (Int.add (Int.add i j) (-3))
    | _ => false

/-- The inner factor `K` of the soft operation `C` of the lines `0, 3`: the leading coefficient
of the numerator of f3j along `C`, that is the coefficient of `z ^ 1 w ^ 0`.

`K` is not pointwise `-8` times the lifted numerator of the two-loop family f2b. That the two have
the same integral over the inner parameters is an offline result; it is not proved in Lean and it
is not used here. With the numerator of f2b in place of `K` the leading parts along `C` do not
cancel, and the bound fails on the ray `(0, 2, 2, 1, 2, 2)` in dimension four (offline). -/
def jpK (l : LinComb) : LinComb :=
  l.filterMap fun t => match t.1 with
    | [i, j, k, a, c, b] =>
      bif intIsZero k && intIsZero (Int.add c (-1)) then some ([i, j, k, a, 0, b], t.2) else none
    | _ => none

/-- `2 E[D₃] = 4 z - 2 z² + d w`. -/
def jpE : LinComb :=
  [([0, 0, 0, 0, 1, 0], [4]), ([0, 0, 0, 0, 2, 0], [-2]), ([0, 0, 1, 0, 0, 0], [0, 1])]

/-- Four times the soft operation of the lines `0, 3`. -/
def jpC4 (l : LinComb) : LinComb := jpMul jpE (jpK l)

/-- `d² + 2`. -/
def jpDen : Poly := [2, 0, 1]

/-- `ρ = 4 x + (2 d - 6) x² + (2 - d) x³`. -/
def jpRho : LinComb :=
  [([0, 0, 0, 1], [4]), ([0, 0, 0, 2], [-6, 2]), ([0, 0, 0, 3], [2, -1])]

/-- The part of degree one in `u`. -/
def jpU (l : LinComb) : LinComb :=
  l.filter fun t => match t.1 with
    | i :: _ => intIsZero (Int.add i (-1))
    | _ => false

/-- The mass coefficient `6 c₀ + 4 c₁` of the part `u (c₀ + c₁ x)`: its terms from `x ^ a`. -/
def jpM (a w : ℤ) (l : LinComb) : LinComb :=
  l.filterMap fun t => match t.1 with
    | [i, j, k, a', c, b] =>
      bif intIsZero (Int.add i (-1)) && intIsZero (Int.sub a' a) then
        some ([0, j, k, 0, c, b], Poly.smul w t.2) else none
    | _ => none

/-- `2 (d² + 2)` times the ultraviolet operation of the lines `2, 5`. -/
def jpA2 (l : LinComb) : LinComb :=
  LinComb.add (LinComb.smul (Poly.smul 2 jpDen) (jpU l))
    (jpMul jpRho (LinComb.add (jpM 0 6 l) (jpM 1 4 l)))

/-- `h = u (4 (d - 2) - (d² - 4) x) + (2 d - 4) x³ - 8 x`. -/
def jpH : LinComb :=
  [([0, 0, 0, 1, 0, 0], [-8]), ([0, 0, 0, 3, 0, 0], [-4, 2]), ([1, 0, 0, 0, 0, 0], [-8, 4]),
    ([1, 0, 0, 1, 0, 0], [4, 0, -1])]

/-- `4 E[D₃ ²] - 4 E[D₃]`, with `E[D₃] = m + d w / 2`, `m = 2 z - z²` and
`E[D₃ ²] = m² + d m w + (d² + 2 d) w² / 4 - 2 (z - 1)² w`. -/
def jpE2 : LinComb := jpSum
  [([1], [([0, 0, 0, 0, 2, 0], [16]), ([0, 0, 0, 0, 3, 0], [-16]), ([0, 0, 0, 0, 4, 0], [4]),
      ([0, 0, 1, 0, 0, 0], [-8]), ([0, 0, 1, 0, 1, 0], [16, 8]), ([0, 0, 1, 0, 2, 0], [-8, -4]),
      ([0, 0, 2, 0, 0, 0], [0, 2, 1])]),
    ([-2], jpE)]

/-- `4 E[D₃ D₄] = (1 - y)² (4 E[D₃ ²] - 4 E[D₃]) + (2 + d v) 2 E[D₃]`. -/
def jpE34 : LinComb := LinComb.add
  (jpMul [([0, 0, 0, 0, 0, 0], [1]), ([0, 0, 0, 0, 0, 1], [-2]), ([0, 0, 0, 0, 0, 2], [1])] jpE2)
  (jpMul [([0, 0, 0, 0, 0, 0], [2]), ([0, 1, 0, 0, 0, 0], [0, 1])] jpE)

/-- The soft term of the lines `0, 1, 3, 4`. -/
def jpD : LinComb := LinComb.smul [16] (jpMul jpH jpE34)

/-! ### The numerators of the four exponents -/

/-- `2 (d² + 2)`. -/
def jpS : Poly := Poly.smul 2 jpDen

/-- `8 (d² + 2)` times the numerator at the exponent `(1, 1)`. -/
def jpN1 : LinComb := LinComb.smul (Poly.smul 4 jpS) jpN

/-- `8 (d² + 2)` times the numerator of `A + D - A D`. -/
def jpN2 : LinComb :=
  jpSum [([4], jpA2 jpN), (Poly.smul 4 jpS, jpD), ([-4], jpA2 jpD)]

/-- `8 (d² + 2)` times the numerator of `P + C - P C`. -/
def jpN3 : LinComb :=
  jpSum [(Poly.smul 4 jpS, jpP jpN), (jpS, jpC4 jpN), (Poly.neg jpS, jpP (jpC4 jpN))]

/-- `8 (d² + 2)` times the numerator of `P A + A C - P A C + C D - A C D`. -/
def jpN4 : LinComb :=
  jpSum [([4], jpA2 (jpP jpN)), ([1], jpA2 (jpC4 jpN)), ([-1], jpA2 (jpP (jpC4 jpN))),
    (jpS, jpC4 jpD), ([-1], jpA2 (jpC4 jpD))]

/-! ### The regrouping by finite differences -/

/-- Differenced in both parameters. -/
def jpY1 : LinComb := jpN4

/-- Differenced in `s` at `t = 1`. -/
def jpY2 : LinComb := jpSum [([1], jpN2), ([-1], jpN4)]

/-- Differenced in `t` at `s = 1`. -/
def jpY3 : LinComb := jpSum [([1], jpN3), ([-1], jpN4)]

/-- Taken at the exponent `(1, 1)`. -/
def jpY4 : LinComb := jpSum [([1], jpN1), ([-1], jpN2), ([-1], jpN3), ([1], jpN4)]

/-! ### Factors `1 - y`

The rows below are the polynomials in `y` at fixed exponents of the other variables. The division
is not trusted: `jpBack` expands the result again, and the kernel compares. -/

/-- Fill `n` zero coefficients. -/
def jpZeros : ℕ → List Poly → List Poly
  | 0, l => l
  | n + 1, l => [] :: jpZeros n l

/-- Group the terms of a sorted combination into rows `(prefix, first exponent, coefficients)`. -/
def jpRows : LinComb → List (List ℤ × ℤ × List Poly)
  | [] => []
  | t :: ts => match t.1 with
    | [i, j, k, a, c, b] => match jpRows ts with
      | (q, b', cs) :: rs => match labelCmp q [i, j, k, a, c] with
        | .eq => (q, b, t.2 :: jpZeros (Int.toNat (Int.sub (Int.sub b' b) 1)) cs) :: rs
        | _ => ([i, j, k, a, c], b, [t.2]) :: (q, b', cs) :: rs
      | [] => [([i, j, k, a, c], b, [t.2])]
    | _ => jpRows ts

/-- Division of `acc + Σ cₑ y ^ e` by `1 - y`, if exact. -/
def jpDiv (acc : Poly) : List Poly → Option (List Poly)
  | [] => bif Poly.isZero acc then some [] else none
  | c :: cs => match jpDiv (Poly.add acc c) cs with
    | some r => some (Poly.add acc c :: r)
    | none => none

/-- Divide by `1 - y` as often as possible, at most `n` times. -/
def jpDivs : ℕ → List Poly → ℕ × List Poly
  | 0, l => (0, l)
  | n + 1, l => match jpDiv [] l with
    | some r => match jpDivs n r with
      | (m, r') => (m + 1, r')
    | none => (0, l)

/-- The monomials of a row. -/
def jpOut (q : List ℤ) (m : ℕ) : ℤ → List Poly → List (Poly × JMon)
  | _, [] => []
  | b, c :: cs => match q with
    | [i, j, k, a, z] => bif Poly.isZero c then jpOut q m (Int.add b 1) cs else
        (c, ⟨i, j, k, a, 0, b, .ofNat m, z, 0⟩) :: jpOut q m (Int.add b 1) cs
    | _ => []

/-- A combination as a list of monomials with factors `1 - y`. -/
def jpSplit (l : LinComb) : List (Poly × JMon) :=
  (jpRows l).flatMap fun r => match jpDivs 4 r.2.2 with
    | (m, cs) => jpOut r.1 m r.2.1 cs

/-- The expansion of one monomial with a factor `(1 - y) ^ b'`. -/
def jpBack (t : Poly × JMon) : LinComb :=
  jpPow (fun e => [t.2.i, t.2.j, t.2.k, t.2.a, t.2.c, Int.add t.2.b e]) t.1 0 (jpBin t.2.b'.toNat)

/-! ### The checks -/

/-- The monomials of the derivative in `s`. -/
def jpDs (m : JMon) : List JMon :=
  m.mul ⟨-1, 1, 0, 1, 1, 0, 0, 0, 0⟩ :: m.mul ⟨-1, 0, 0, 1, 1, 1, 0, 0, 0⟩ ::
  m.mul ⟨-1, 0, 0, 1, 1, 2, 0, 0, 0⟩ :: m.mul ⟨-1, 0, 1, 1, 1, 0, 2, 0, 1⟩ ::
  m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 1, 1⟩ :: m.mul ⟨-1, 0, 0, 1, 1, 0, 2, 2, 1⟩ ::
  ((bif intIsZero m.b then [] else [m.mul ⟨-1, 1, 0, 1, 1, -1, 1, 0, 0⟩]) ++
    bif intIsZero m.c then [] else [m.mul ⟨-1, 0, 1, 1, 1, 0, 2, -1, 1⟩])

/-- The monomials of the derivative in `t`. -/
def jpDt (m : JMon) : List JMon :=
  m.mul ⟨0, -1, 1, 0, 0, 1, 1, 0, 0⟩ :: m.mul ⟨0, -1, 0, 0, 0, 1, 1, 1, 0⟩ ::
  m.mul ⟨0, -1, 0, 0, 0, 1, 1, 2, 0⟩ ::
  bif intIsZero m.c then [] else [m.mul ⟨0, -1, 1, 0, 0, 1, 1, -1, 0⟩]

/-- The split form of `l` has the same expansion as `l`, and `f` holds for its monomials. -/
def jpChk (f : JMon → Bool) (l : LinComb) : Bool :=
  (LinComb.add (LinComb.smul [-1] l) (LinComb.sumTree 12 ((jpSplit l).map jpBack))).isEmpty &&
    (jpSplit l).all fun t => Nat.beq t.2.n 0 && f t.2

end QED.ThreeLoopE.SetEF3j
