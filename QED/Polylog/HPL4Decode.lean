/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Letter
public import QED.Polylog.MZVStuffle

/-!
# Nested sums with period-four characters and the quarter letters

The functions of period four `evenP`, `evenM`, `oddP`, `oddM` (values on `0, 1, 2, 3`:
`1, 0, 1, 0`; `1, 0, -1, 0`; `0, 1, 0, 1`; `0, 1, 0, -1`) and the zero function `nul` are closed
under products. An index is a pair `(s, χ)` with weight `χ n / nˢ`; the truncated nested sums
of lists of indices are `QED.Polylog.MZV.nestedSum idxTerm`, and they obey the stuffle product
for `idxOp`.

`decode l` is an integer combination of words in the letters `0, 1, -1, qa, qb`
(`QED.Polylog.HPL4.Letter4`), leftmost letter outermost, whose Taylor coefficients `coef4` sum
to `2 ^ |l|` times the nested sum of `l`. At the end point this gives the stuffle product for
the values `hpl4 w 1`; the statement is `StuffleAtOne`.
-/

@[expose] public section

open Real Set Filter Topology Finset
open QED.Polylog.MZV

namespace QED.Polylog.HPL4

open Letter4

/-! ### Characters and indices -/

/-- The zero function and four functions of period four. -/
inductive Char4 where
  /-- The zero function. -/
  | nul
  /-- `1, 0, 1, 0`. -/
  | evenP
  /-- `1, 0, -1, 0`. -/
  | evenM
  /-- `0, 1, 0, 1`. -/
  | oddP
  /-- `0, 1, 0, -1`. -/
  | oddM
  deriving DecidableEq, Repr

namespace Char4

/-- The value on a residue. -/
def valR : Char4 → ℕ → ℤ
  | nul, _ => 0
  | evenP, 0 => 1
  | evenP, 2 => 1
  | evenP, _ => 0
  | evenM, 0 => 1
  | evenM, 2 => -1
  | evenM, _ => 0
  | oddP, 1 => 1
  | oddP, 3 => 1
  | oddP, _ => 0
  | oddM, 1 => 1
  | oddM, 3 => -1
  | oddM, _ => 0

/-- The value at a natural number. -/
def val (χ : Char4) (n : ℕ) : ℤ := χ.valR (n % 4)

/-- The product of characters. -/
def mul : Char4 → Char4 → Char4
  | evenP, evenP => evenP
  | evenP, evenM => evenM
  | evenM, evenP => evenM
  | evenM, evenM => evenP
  | oddP, oddP => oddP
  | oddP, oddM => oddM
  | oddM, oddP => oddM
  | oddM, oddM => oddP
  | _, _ => nul

/-- The support of the character is the odd numbers. -/
def odd : Char4 → Bool
  | oddP => true
  | oddM => true
  | _ => false

/-- The character changes sign under a shift by two. -/
def alt : Char4 → Bool
  | evenM => true
  | oddM => true
  | _ => false

end Char4

open Char4

/-- The weight `χ n / nˢ` of the index `(s, χ)`. -/
noncomputable def idxTerm (x : ℕ × Char4) (n : ℕ) : ℝ := (x.2.val n : ℝ) / (n : ℝ) ^ x.1

/-- The product of indices. -/
def idxOp (x y : ℕ × Char4) : ℕ × Char4 := (x.1 + y.1, x.2.mul y.2)

/-- All exponents are positive. -/
def IdxValid (l : List (ℕ × Char4)) : Prop := ∀ x ∈ l, 1 ≤ x.1

instance (l : List (ℕ × Char4)) : Decidable (IdxValid l) :=
  inferInstanceAs (Decidable (∀ x ∈ l, 1 ≤ x.1))

/-- The convergence condition: nonempty, and a first exponent `1` only with an alternating
character. -/
def IdxConv : List (ℕ × Char4) → Prop
  | [] => False
  | x :: _ => x.1 = 1 → x.2.alt = true

instance : (l : List (ℕ × Char4)) → Decidable (IdxConv l)
  | [] => inferInstanceAs (Decidable False)
  | x :: _ => inferInstanceAs (Decidable (x.1 = 1 → x.2.alt = true))

/-! ### Taylor coefficients of words -/

/-- The Taylor coefficients of the kernels, on residues modulo four. The value for the letter
`0` is not used. -/
def kapR : Letter4 → ℕ → ℤ
  | zero, _ => 0
  | one, _ => 1
  | negOne, 0 => 1
  | negOne, 2 => 1
  | negOne, _ => -1
  | qa, i => evenM.valR i
  | qb, i => oddM.valR i

/-- The Taylor coefficients of the kernels of the letters other than `0`. -/
def kap (a : Letter4) (n : ℕ) : ℤ := kapR a (n % 4)

/-- The nested-sum coefficients of `hpl4 w x = ∑ₙ coef4 w n xⁿ` for `w` with no trailing `0`. -/
noncomputable def coef4 : List Letter4 → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | zero :: w, n => coef4 w n / n
  | a :: w, n => (∑ m ∈ range n, (kap a (n - 1 - m) : ℝ) * coef4 w m) / n

/-! ### The dictionary -/

/-- The value of an integer combination of words. -/
noncomputable def combEval (φ : List Letter4 → ℝ) (c : List (ℤ × List Letter4)) : ℝ :=
  (c.map fun p => (p.1 : ℝ) * φ p.2).sum

/-- The parity of the first index; the empty list counts as even. -/
def headOdd : List (ℕ × Char4) → Bool
  | [] => false
  | x :: _ => x.2.odd

/-- The letters for an index: `q`, `q'` are the parities of this and of the next index and `B`
tells whether an alternating sign is pending. -/
def stepLetters : (B q q' : Bool) → List (ℤ × Letter4)
  | false, false, false => [(1, one), (-1, negOne)]
  | false, true, true => [(1, one), (-1, negOne)]
  | false, _, _ => [(1, one), (1, negOne)]
  | true, false, false => [(-2, qb)]
  | true, true, true => [(-2, qb)]
  | true, true, false => [(2, qa)]
  | true, false, true => [(-2, qa)]

/-- The combination of words of a list of indices, with a pending alternating sign `b`. The
nested sum itself is the case `b = false`. -/
def decode : Bool → List (ℕ × Char4) → List (ℤ × List Letter4)
  | _, [] => [(1, [])]
  | b, x :: l =>
    if x.2 = nul then [] else
      (stepLetters (b ^^ x.2.alt) x.2.odd (headOdd l)).flatMap fun p =>
        (decode (b ^^ x.2.alt) l).map fun r =>
          (p.1 * r.1, List.replicate (x.1 - 1) zero ++ p.2 :: r.2)

/-! ### The statements -/

/-- The partial sums of the coefficients of a convergent word tend to its value at `1`. -/
def SumCoef4AtOne : Prop := ∀ w : List Letter4, w.head? ≠ some one → w.getLast? ≠ some zero →
  Tendsto (fun N => ∑ n ∈ range N, coef4 w n) atTop (𝓝 (hpl4 w 1))

/-- The dictionary: `decode false l` has the partial sums `2 ^ |l| Z_N(l)`. -/
def SumCoef4Decode : Prop := ∀ l : List (ℕ × Char4), l ≠ [] → IdxValid l → ∀ N : ℕ,
  combEval (fun w => ∑ n ∈ range N, coef4 w n) (decode false l) =
    2 ^ l.length * nestedSum idxTerm l N

/-- The stuffle product for the values at `1`. -/
def StuffleAtOne : Prop := ∀ u v : List (ℕ × Char4), IdxValid u → IdxValid v →
  IdxConv u → IdxConv v →
  combEval (fun w => hpl4 w 1) (decode false u) * combEval (fun w => hpl4 w 1) (decode false v) =
    ((stuffle idxOp u v).map fun l =>
      2 ^ (u.length + v.length - l.length) *
        combEval (fun w => hpl4 w 1) (decode false l)).sum

end QED.Polylog.HPL4
