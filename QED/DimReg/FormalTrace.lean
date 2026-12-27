/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.ProdSigma

/-!
# Traces of slashed vectors as polynomials in the dimension

A letter is a vector or a contracted index. The trace of a word of letters is defined by the usual
recursion: the first letter is paired with each other letter. A pair of vectors gives their scalar
product, a pair of the same index gives the dimension, and an index paired with another letter puts
this letter in the other place of the index. The matrices anticommute to `-2` times the scalar
product, and the trace of the empty word is `4`.

The vectors may be of any type, and the scalar products are any function with values in a
commutative ring, so the trace is defined for every value of the dimension.

* `Letter`, `letterTrace`: the letters and the trace of a word of letters;
* `Factor`, `expand`, `wordTrace`: words that contain also the numerators `M - slash v` of
  propagators, and their trace.

These are definitions only.
-/

@[expose] public section

namespace QED.DimReg.FormalTrace

/-- A vector, or the contracted index `q`. -/
inductive Letter (V : Type*)
  | vec (v : V)
  | idx (q : ℕ)

/-- A letter as a site, or the numerator `M - slash v` of a propagator. -/
inductive Factor (V : Type*)
  | site (z : Letter V)
  | prop (v : V)

variable {V R : Type*} [CommRing R]

/-- The scalar product of a pair of letters. -/
def pairing (d : R) (B : V → V → R) : Letter V → Letter V → R
  | .vec v, .vec w => B v w
  | .idx q, .idx r => if q = r then d else 1
  | _, _ => 1

/-- The letter `z` in the place of the index `q`. -/
def Letter.put (q : ℕ) (z : Letter V) : Letter V → Letter V
  | .vec v => .vec v
  | .idx r => if r = q then z else .idx r

/-- The other letters after the first two arguments have been paired. -/
def joined : Letter V → Letter V → List (Letter V) → List (Letter V)
  | .vec _, .vec _, l => l
  | .vec v, .idx r, l => l.map (Letter.put r (.vec v))
  | .idx q, z, l => l.map (Letter.put q z)

theorem length_joined (a z : Letter V) (l : List (Letter V)) :
    (joined a z l).length = l.length := by
  rcases a with v | q <;> rcases z with w | r <;> simp [joined]

/-- **The trace of a word of letters** in the dimension `d`, for the scalar products `B`. -/
def letterTrace (d : R) (B : V → V → R) : List (Letter V) → R
  | [] => 4
  | a :: l => ∑ j : Fin l.length, (-1) ^ (j.val + 1) * pairing d B a l[j] *
      letterTrace d B (joined a l[j] (l.eraseIdx j))
  termination_by l => l.length
  decreasing_by
    rw [length_joined, List.length_eraseIdx_of_lt j.2, List.length_cons]
    omega

/-- The product with the numerators `M - slash v` multiplied out: coefficients and words. -/
def expand (M : R) : List (Factor V) → List (R × List (Letter V))
  | [] => [(1, [])]
  | .site z :: w => (expand M w).map fun t => (t.1, z :: t.2)
  | .prop v :: w => (expand M w).flatMap fun t => [(M * t.1, t.2), (-t.1, .vec v :: t.2)]

/-- **The trace of a word with numerators of propagators** of mass `M`. -/
def wordTrace (d : R) (B : V → V → R) (M : R) (w : List (Factor V)) : R :=
  ((expand M w).map fun t => t.1 * letterTrace d B t.2).sum

/-- The number of propagators whose momentum satisfies `p`. -/
def propCount (p : V → Bool) : List (Factor V) → ℕ
  | [] => 0
  | .site _ :: w => propCount p w
  | .prop v :: w => (if p v then 1 else 0) + propCount p w

end QED.DimReg.FormalTrace

end
