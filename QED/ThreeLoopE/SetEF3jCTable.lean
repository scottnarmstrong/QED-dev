/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngine

/-!
# The rainbow block with two massive lines, as a table of the letter engine

The block has two photons, with parameters `a` (outer) and `b` (inner), and two on-shell electron
lines, with parameters `p` (outer, momentum `l₀`) and `q` (inner, momentum `l₀ + l₁`). With
`u = 1 / (b + q)`, `x = q u` and `v = 1 / (a + p + b x)`, the mean of the outer line is
`y = (p + q (1 - x)) v`, that of the inner line is `t = y + x (1 - y)`, and the first Symanzik
polynomial is `1 / (u v)`.

The four functions `p, q, u, v` are independent, and all derivatives at fixed photon parameters are
polynomials in them. So the table needs no relations. The atoms are `d / 2, p, q, u, v`.
-/

@[expose] public section

namespace QED.ThreeLoopE.Engine.Rainbow

open CPoly

/-- Power of a polynomial. -/
def pow (P : CPoly) : ℕ → CPoly
  | 0 => [([], 1)]
  | n + 1 => mul P (pow P n)

/-- `x = q u`, the share of the inner electron line in the inner loop. -/
def xP : CPoly := [([0, 0, 1, 1], 1)]

/-- `y = (p + q (1 - x)) v`, the mean of the outer line. -/
def yP : CPoly := [([0, 0, 1, 0, 1], 1), ([0, 0, 2, 1, 1], -1), ([0, 1, 0, 0, 1], 1)]

/-- `t = y + x (1 - y)`, the mean of the inner line. -/
def tP : CPoly := add yP (sub xP (mul xP yP))

/-- Minus the sum of `d / 2` times `e` and of `s (2 m - m ^ 2)`: the logarithmic derivative of the
weight in the parameter `s` of a line with mean `m`, if `e` is that of the Symanzik polynomial. -/
def dlogP (s e m : CPoly) : CPoly :=
  smul (-1) (add (mul [([1], 1)] e) (mul s (sub (smul 2 m) (mul m m))))

/-- `p ∂ₚ` (line `0`) and `q ∂_q` (line `1`) of the atoms. -/
def datom : ℕ → ℕ → CPoly
  | 0, 1 => [([0, 1], 1)]
  | 0, 4 => [([0, 1, 0, 0, 2], -1)]
  | 1, 2 => [([0, 0, 1], 1)]
  | 1, 3 => [([0, 0, 1, 2], -1)]
  | 1, 4 => [([0, 0, 1, 0, 2], -1), ([0, 0, 2, 1, 2], 2), ([0, 0, 3, 2, 2], -1)]
  | _, _ => []

/-- `p ∂ₚ` (line `0`) and `q ∂_q` (line `1`) of the logarithm of the weight. -/
def dlog : ℕ → CPoly
  | 0 => dlogP [([0, 1], 1)] [([0, 1, 0, 0, 1], 1)] yP
  | 1 => dlogP [([0, 0, 1], 1)] [([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1], 1), ([0, 0, 2, 1, 1], -2),
      ([0, 0, 3, 2, 1], 1)] tP
  | _ => []

/-- **The table of the rainbow block.** -/
def table : Table where
  n := 2
  datom := datom
  dlog := dlog
  rels := []
  consts := [0]

/-- An integer polynomial in `d`, in the atom `d / 2`. -/
def dP (c : List ℤ) : CPoly := c.zipIdx.map fun t => ([t.2], Int.mul t.1 (2 ^ t.2))

/-- `c(d) u ^ i v ^ j x ^ a y ^ b`. -/
def lab (c : List ℤ) (i j a b : ℕ) : CPoly :=
  mulT ([0, 0, a, Nat.add i a, j], 1) (mul (dP c) (pow yP b))

end QED.ThreeLoopE.Engine.Rainbow
