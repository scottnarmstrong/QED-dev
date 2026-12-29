/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextTableFunctionsOne
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsTwo
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsThree
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsFour
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsFive
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsSix
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsSeven
public import QED.FourLoop.GroupV.Relations.NextTableFunctionsEight
public import QED.FourLoop.GroupV.Relations.NextUnpackingBounds
public import QED.FourLoop.GroupV.Relations.NextWeights

/-!
# Compact records, 2816 bits

The rows of the segments from the records of a 24-order table.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

noncomputable section

/-- The mask of a row with `y` bits. -/
def rowOnes (y : Nat) : Nat := Nat.pred (Nat.shiftLeft (nat_lit 1) y)

/-- Certifies a decoded relation row of a packed segment; `y` is the number of bits of a row. It is
a numeral in the tables, so the kernel computes the places and the mask of the rows once for all
records with rows of this length. -/
theorem okRC {T : Tr} {c g y : Nat} {d : Dat} (t : Tie T c d) (he : isE d.s g = false)
    (hy : Nat.mul (nat_lit 192) d.st = y) (r : Nat) (h : r < 32) :
    OKR T (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y r)) (rowOnes y)) (d.v.sel r) := by
  subst hy
  have hd : dat T (c % 8192) = d := (dat_mod T c).trans t.eq
  refine ⟨⟨c % 8192, g, r, Nat.mod_lt _ (by norm_num), h, rowC_eq hd g r, ?_⟩, (t.2.2 r h).1.ok⟩
  unfold vOf segE; rw [hd, he, Bool.cond_false]

/-- Certifies a decoded row with the multiplier of a segment with the coefficient `-(d - 4)`. -/
theorem okSC {T : Tr} {c g y : Nat} {d : Dat} (t : Tie T c d) (he : isE d.s g = true)
    (hy : Nat.mul (nat_lit 192) d.st = y) (r : Nat) (h : r < 32) :
    OKR T (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y r)) (rowOnes y))
      (neg4 (d.v.sel r)) := by
  subst hy
  have hd : dat T (c % 8192) = d := (dat_mod T c).trans t.eq
  refine ⟨⟨c % 8192, g, r, Nat.mod_lt _ (by norm_num), h, rowC_eq hd g r, ?_⟩,
    neg4_ok (t.2.2 r h).1⟩
  unfold vOf segE; rw [hd, he, Bool.cond_true]

/-- All rows of a segment with the multipliers of the record. -/
def hcR (T : Tr) (c g y : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false)
    (hy : Nat.mul (nat_lit 192) d.st = y) : HC T :=
  HC.mk (T := T)
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 0))) (rowOnes y))
      d.v.v0 (okRC t he hy 0 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 1))) (rowOnes y))
      d.v.v1 (okRC t he hy 1 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 2))) (rowOnes y))
      d.v.v2 (okRC t he hy 2 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 3))) (rowOnes y))
      d.v.v3 (okRC t he hy 3 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 4))) (rowOnes y))
      d.v.v4 (okRC t he hy 4 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 5))) (rowOnes y))
      d.v.v5 (okRC t he hy 5 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 6))) (rowOnes y))
      d.v.v6 (okRC t he hy 6 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 7))) (rowOnes y))
      d.v.v7 (okRC t he hy 7 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 8))) (rowOnes y))
      d.v.v8 (okRC t he hy 8 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 9))) (rowOnes y))
      d.v.v9 (okRC t he hy 9 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 10))) (rowOnes y))
      d.v.v10 (okRC t he hy 10 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 11))) (rowOnes y))
      d.v.v11 (okRC t he hy 11 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 12))) (rowOnes y))
      d.v.v12 (okRC t he hy 12 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 13))) (rowOnes y))
      d.v.v13 (okRC t he hy 13 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 14))) (rowOnes y))
      d.v.v14 (okRC t he hy 14 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 15))) (rowOnes y))
      d.v.v15 (okRC t he hy 15 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 16))) (rowOnes y))
      d.v.v16 (okRC t he hy 16 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 17))) (rowOnes y))
      d.v.v17 (okRC t he hy 17 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 18))) (rowOnes y))
      d.v.v18 (okRC t he hy 18 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 19))) (rowOnes y))
      d.v.v19 (okRC t he hy 19 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 20))) (rowOnes y))
      d.v.v20 (okRC t he hy 20 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 21))) (rowOnes y))
      d.v.v21 (okRC t he hy 21 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 22))) (rowOnes y))
      d.v.v22 (okRC t he hy 22 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 23))) (rowOnes y))
      d.v.v23 (okRC t he hy 23 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 24))) (rowOnes y))
      d.v.v24 (okRC t he hy 24 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 25))) (rowOnes y))
      d.v.v25 (okRC t he hy 25 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 26))) (rowOnes y))
      d.v.v26 (okRC t he hy 26 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 27))) (rowOnes y))
      d.v.v27 (okRC t he hy 27 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 28))) (rowOnes y))
      d.v.v28 (okRC t he hy 28 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 29))) (rowOnes y))
      d.v.v29 (okRC t he hy 29 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 30))) (rowOnes y))
      d.v.v30 (okRC t he hy 30 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 31))) (rowOnes y))
      d.v.v31 (okRC t he hy 31 (by decide)))

/-- All rows of a segment with the multipliers of the record times `-(d - 4)`. -/
def hcS (T : Tr) (c g y : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true)
    (hy : Nat.mul (nat_lit 192) d.st = y) : HC T :=
  HC.mk (T := T)
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 0))) (rowOnes y))
      (neg4 d.v.v0) (okSC t he hy 0 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 1))) (rowOnes y))
      (neg4 d.v.v1) (okSC t he hy 1 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 2))) (rowOnes y))
      (neg4 d.v.v2) (okSC t he hy 2 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 3))) (rowOnes y))
      (neg4 d.v.v3) (okSC t he hy 3 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 4))) (rowOnes y))
      (neg4 d.v.v4) (okSC t he hy 4 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 5))) (rowOnes y))
      (neg4 d.v.v5) (okSC t he hy 5 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 6))) (rowOnes y))
      (neg4 d.v.v6) (okSC t he hy 6 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 7))) (rowOnes y))
      (neg4 d.v.v7) (okSC t he hy 7 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 8))) (rowOnes y))
      (neg4 d.v.v8) (okSC t he hy 8 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 9))) (rowOnes y))
      (neg4 d.v.v9) (okSC t he hy 9 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 10))) (rowOnes y))
      (neg4 d.v.v10) (okSC t he hy 10 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 11))) (rowOnes y))
      (neg4 d.v.v11) (okSC t he hy 11 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 12))) (rowOnes y))
      (neg4 d.v.v12) (okSC t he hy 12 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 13))) (rowOnes y))
      (neg4 d.v.v13) (okSC t he hy 13 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 14))) (rowOnes y))
      (neg4 d.v.v14) (okSC t he hy 14 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 15))) (rowOnes y))
      (neg4 d.v.v15) (okSC t he hy 15 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 16))) (rowOnes y))
      (neg4 d.v.v16) (okSC t he hy 16 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 17))) (rowOnes y))
      (neg4 d.v.v17) (okSC t he hy 17 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 18))) (rowOnes y))
      (neg4 d.v.v18) (okSC t he hy 18 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 19))) (rowOnes y))
      (neg4 d.v.v19) (okSC t he hy 19 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 20))) (rowOnes y))
      (neg4 d.v.v20) (okSC t he hy 20 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 21))) (rowOnes y))
      (neg4 d.v.v21) (okSC t he hy 21 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 22))) (rowOnes y))
      (neg4 d.v.v22) (okSC t he hy 22 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 23))) (rowOnes y))
      (neg4 d.v.v23) (okSC t he hy 23 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 24))) (rowOnes y))
      (neg4 d.v.v24) (okSC t he hy 24 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 25))) (rowOnes y))
      (neg4 d.v.v25) (okSC t he hy 25 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 26))) (rowOnes y))
      (neg4 d.v.v26) (okSC t he hy 26 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 27))) (rowOnes y))
      (neg4 d.v.v27) (okSC t he hy 27 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 28))) (rowOnes y))
      (neg4 d.v.v28) (okSC t he hy 28 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 29))) (rowOnes y))
      (neg4 d.v.v29) (okSC t he hy 29 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 30))) (rowOnes y))
      (neg4 d.v.v30) (okSC t he hy 30 (by decide)))
    (Row.mk (T := T) (Nat.land (Nat.shiftRight (cells d g) (Nat.mul y (nat_lit 31))) (rowOnes y))
      (neg4 d.v.v31) (okSC t he hy 31 (by decide)))

end

end QED.FourLoop.GroupV.Relations.Next
