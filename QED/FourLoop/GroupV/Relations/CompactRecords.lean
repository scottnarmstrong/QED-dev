/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.TableFunctionsOne
public import QED.FourLoop.GroupV.Relations.TableFunctionsTwo
public import QED.FourLoop.GroupV.Relations.TableFunctionsThree
public import QED.FourLoop.GroupV.Relations.TableFunctionsFour
public import QED.FourLoop.GroupV.Relations.TableFunctionsFive
public import QED.FourLoop.GroupV.Relations.TableFunctionsSix
public import QED.FourLoop.GroupV.Relations.TableFunctionsSeven
public import QED.FourLoop.GroupV.Relations.UnpackingFunctions

/-!
# Compact Records

The records of a table and their unpacking to the rows of the segments.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations

noncomputable section

/-- the row `r` of a segment, computed -/
def rowC (d : Dat) (g r : Nat) : Nat := Nat.land (Nat.shiftRight (cells d g)
  (Nat.mul (Nat.mul (nat_lit 192) d.st) r)) (Nat.pred (Nat.shiftLeft (nat_lit 1)
  (Nat.mul (nat_lit 192) d.st)))
/-- Identifies the computed row with the corresponding entry of the checked segment. -/
theorem rowC_eq {T : Tr} {c : Nat} {d : Dat} (h : dat T c = d) (g r : Nat)
  : rowC d g r = rowOf T c g r := by
  unfold rowC rowOf stOf; rw [h]
  show (cells d g >>> (192 * d.st * r)) &&& (1 <<< (192 * d.st)).pred = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.pred_eq_sub_one,
    Nat.and_two_pow_sub_one_eq_mod]
/-- Certifies a decoded relation row of a packed segment. -/
theorem okRC {T : Tr} {c g : Nat} {d : Dat} (t : Tie T c d) (he : isE d.s g = false) (r : Nat)
  (h : r < 32) : OKR T (rowC d g r) (d.v.sel r) := by
  have hd : dat T (c % 8192) = d := (dat_mod T c).trans t.eq
  refine ⟨⟨c % 8192, g, r, Nat.mod_lt _ (by norm_num), h, rowC_eq hd g r, ?_⟩,
    ((chkV_ok _ _ t.2).2 r h).ok⟩
  unfold vOf segE; rw [hd, he, Bool.cond_false]
/-- Certifies a decoded row with the segment’s closing multiplier. -/
theorem okSC {T : Tr} {c g : Nat} {d : Dat} (t : Tie T c d) (he : isE d.s g = true) (r : Nat)
  (h : r < 32) : OKR T (rowC d g r) (neg4 (d.v.sel r)) := by
  have hd : dat T (c % 8192) = d := (dat_mod T c).trans t.eq
  refine ⟨⟨c % 8192, g, r, Nat.mod_lt _ (by norm_num), h, rowC_eq hd g r, ?_⟩, neg4_ok
    ((chkV_ok _ _ t.2).2 r h)⟩
  unfold vOf segE; rw [hd, he, Bool.cond_true]
/-- Checks the combined weight of a packed segment. -/
theorem okWC {T : Tr} {c g w : Nat} {d : Dat} (t : Tie T c d) (h : Nat.beq (wsum d.st (cells d g))
  w = true) : segW T c g = w := by
  unfold segW stOf; rw [t.eq]; exact Nat.eq_of_beq_eq_true h
/-- Certifies the relation multiplier at row index 0. -/
theorem okRC0 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 0)) d.v.v0 := okRC t he 0 (by decide)
/-- Certifies the relation multiplier at row index 1. -/
theorem okRC1 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 1)) d.v.v1 := okRC t he 1 (by decide)
/-- Certifies the relation multiplier at row index 2. -/
theorem okRC2 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 2)) d.v.v2 := okRC t he 2 (by decide)
/-- Certifies the relation multiplier at row index 3. -/
theorem okRC3 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 3)) d.v.v3 := okRC t he 3 (by decide)
/-- Certifies the relation multiplier at row index 4. -/
theorem okRC4 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 4)) d.v.v4 := okRC t he 4 (by decide)
/-- Certifies the relation multiplier at row index 5. -/
theorem okRC5 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 5)) d.v.v5 := okRC t he 5 (by decide)
/-- Certifies the relation multiplier at row index 6. -/
theorem okRC6 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 6)) d.v.v6 := okRC t he 6 (by decide)
/-- Certifies the relation multiplier at row index 7. -/
theorem okRC7 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 7)) d.v.v7 := okRC t he 7 (by decide)
/-- Certifies the relation multiplier at row index 8. -/
theorem okRC8 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 8)) d.v.v8 := okRC t he 8 (by decide)
/-- Certifies the relation multiplier at row index 9. -/
theorem okRC9 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 9)) d.v.v9 := okRC t he 9 (by decide)
/-- Certifies the relation multiplier at row index 10. -/
theorem okRC10 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 10)) d.v.v10 := okRC t he 10 (by decide)
/-- Certifies the relation multiplier at row index 11. -/
theorem okRC11 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 11)) d.v.v11 := okRC t he 11 (by decide)
/-- Certifies the relation multiplier at row index 12. -/
theorem okRC12 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 12)) d.v.v12 := okRC t he 12 (by decide)
/-- Certifies the relation multiplier at row index 13. -/
theorem okRC13 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 13)) d.v.v13 := okRC t he 13 (by decide)
/-- Certifies the relation multiplier at row index 14. -/
theorem okRC14 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 14)) d.v.v14 := okRC t he 14 (by decide)
/-- Certifies the relation multiplier at row index 15. -/
theorem okRC15 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 15)) d.v.v15 := okRC t he 15 (by decide)
/-- Certifies the relation multiplier at row index 16. -/
theorem okRC16 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 16)) d.v.v16 := okRC t he 16 (by decide)
/-- Certifies the relation multiplier at row index 17. -/
theorem okRC17 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 17)) d.v.v17 := okRC t he 17 (by decide)
/-- Certifies the relation multiplier at row index 18. -/
theorem okRC18 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 18)) d.v.v18 := okRC t he 18 (by decide)
/-- Certifies the relation multiplier at row index 19. -/
theorem okRC19 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 19)) d.v.v19 := okRC t he 19 (by decide)
/-- Certifies the relation multiplier at row index 20. -/
theorem okRC20 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 20)) d.v.v20 := okRC t he 20 (by decide)
/-- Certifies the relation multiplier at row index 21. -/
theorem okRC21 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 21)) d.v.v21 := okRC t he 21 (by decide)
/-- Certifies the relation multiplier at row index 22. -/
theorem okRC22 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 22)) d.v.v22 := okRC t he 22 (by decide)
/-- Certifies the relation multiplier at row index 23. -/
theorem okRC23 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 23)) d.v.v23 := okRC t he 23 (by decide)
/-- Certifies the relation multiplier at row index 24. -/
theorem okRC24 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 24)) d.v.v24 := okRC t he 24 (by decide)
/-- Certifies the relation multiplier at row index 25. -/
theorem okRC25 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 25)) d.v.v25 := okRC t he 25 (by decide)
/-- Certifies the relation multiplier at row index 26. -/
theorem okRC26 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 26)) d.v.v26 := okRC t he 26 (by decide)
/-- Certifies the relation multiplier at row index 27. -/
theorem okRC27 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 27)) d.v.v27 := okRC t he 27 (by decide)
/-- Certifies the relation multiplier at row index 28. -/
theorem okRC28 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 28)) d.v.v28 := okRC t he 28 (by decide)
/-- Certifies the relation multiplier at row index 29. -/
theorem okRC29 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 29)) d.v.v29 := okRC t he 29 (by decide)
/-- Certifies the relation multiplier at row index 30. -/
theorem okRC30 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 30)) d.v.v30 := okRC t he 30 (by decide)
/-- Certifies the relation multiplier at row index 31. -/
theorem okRC31 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false) : OKR T
  (rowC d g (nat_lit 31)) d.v.v31 := okRC t he 31 (by decide)
/-- all rows of a segment -/
def hcR (T : Tr) (c g w : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = false)
  (hw : Nat.beq (wsum d.st (cells d g)) w = true) : HC T :=
  HC.mk (T := T) (Row.mk (T := T) (rowC d g (nat_lit 0)) d.v.v0 (okRC0 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 1)) d.v.v1 (okRC1 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 2)) d.v.v2 (okRC2 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 3)) d.v.v3 (okRC3 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 4)) d.v.v4 (okRC4 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 5)) d.v.v5 (okRC5 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 6)) d.v.v6 (okRC6 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 7)) d.v.v7 (okRC7 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 8)) d.v.v8 (okRC8 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 9)) d.v.v9 (okRC9 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 10)) d.v.v10 (okRC10 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 11)) d.v.v11 (okRC11 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 12)) d.v.v12 (okRC12 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 13)) d.v.v13 (okRC13 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 14)) d.v.v14 (okRC14 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 15)) d.v.v15 (okRC15 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 16)) d.v.v16 (okRC16 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 17)) d.v.v17 (okRC17 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 18)) d.v.v18 (okRC18 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 19)) d.v.v19 (okRC19 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 20)) d.v.v20 (okRC20 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 21)) d.v.v21 (okRC21 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 22)) d.v.v22 (okRC22 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 23)) d.v.v23 (okRC23 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 24)) d.v.v24 (okRC24 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 25)) d.v.v25 (okRC25 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 26)) d.v.v26 (okRC26 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 27)) d.v.v27 (okRC27 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 28)) d.v.v28 (okRC28 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 29)) d.v.v29 (okRC29 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 30)) d.v.v30 (okRC30 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 31)) d.v.v31 (okRC31 T c g d t he)) c g w (okWC t hw)
/-- Certifies the closing multiplier at row index 0. -/
theorem okSC0 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 0)) (neg4 d.v.v0) := okSC t he 0 (by decide)
/-- Certifies the closing multiplier at row index 1. -/
theorem okSC1 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 1)) (neg4 d.v.v1) := okSC t he 1 (by decide)
/-- Certifies the closing multiplier at row index 2. -/
theorem okSC2 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 2)) (neg4 d.v.v2) := okSC t he 2 (by decide)
/-- Certifies the closing multiplier at row index 3. -/
theorem okSC3 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 3)) (neg4 d.v.v3) := okSC t he 3 (by decide)
/-- Certifies the closing multiplier at row index 4. -/
theorem okSC4 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 4)) (neg4 d.v.v4) := okSC t he 4 (by decide)
/-- Certifies the closing multiplier at row index 5. -/
theorem okSC5 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 5)) (neg4 d.v.v5) := okSC t he 5 (by decide)
/-- Certifies the closing multiplier at row index 6. -/
theorem okSC6 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 6)) (neg4 d.v.v6) := okSC t he 6 (by decide)
/-- Certifies the closing multiplier at row index 7. -/
theorem okSC7 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 7)) (neg4 d.v.v7) := okSC t he 7 (by decide)
/-- Certifies the closing multiplier at row index 8. -/
theorem okSC8 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 8)) (neg4 d.v.v8) := okSC t he 8 (by decide)
/-- Certifies the closing multiplier at row index 9. -/
theorem okSC9 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 9)) (neg4 d.v.v9) := okSC t he 9 (by decide)
/-- Certifies the closing multiplier at row index 10. -/
theorem okSC10 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 10)) (neg4 d.v.v10) := okSC t he 10 (by decide)
/-- Certifies the closing multiplier at row index 11. -/
theorem okSC11 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 11)) (neg4 d.v.v11) := okSC t he 11 (by decide)
/-- Certifies the closing multiplier at row index 12. -/
theorem okSC12 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 12)) (neg4 d.v.v12) := okSC t he 12 (by decide)
/-- Certifies the closing multiplier at row index 13. -/
theorem okSC13 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 13)) (neg4 d.v.v13) := okSC t he 13 (by decide)
/-- Certifies the closing multiplier at row index 14. -/
theorem okSC14 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 14)) (neg4 d.v.v14) := okSC t he 14 (by decide)
/-- Certifies the closing multiplier at row index 15. -/
theorem okSC15 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 15)) (neg4 d.v.v15) := okSC t he 15 (by decide)
/-- Certifies the closing multiplier at row index 16. -/
theorem okSC16 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 16)) (neg4 d.v.v16) := okSC t he 16 (by decide)
/-- Certifies the closing multiplier at row index 17. -/
theorem okSC17 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 17)) (neg4 d.v.v17) := okSC t he 17 (by decide)
/-- Certifies the closing multiplier at row index 18. -/
theorem okSC18 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 18)) (neg4 d.v.v18) := okSC t he 18 (by decide)
/-- Certifies the closing multiplier at row index 19. -/
theorem okSC19 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 19)) (neg4 d.v.v19) := okSC t he 19 (by decide)
/-- Certifies the closing multiplier at row index 20. -/
theorem okSC20 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 20)) (neg4 d.v.v20) := okSC t he 20 (by decide)
/-- Certifies the closing multiplier at row index 21. -/
theorem okSC21 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 21)) (neg4 d.v.v21) := okSC t he 21 (by decide)
/-- Certifies the closing multiplier at row index 22. -/
theorem okSC22 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 22)) (neg4 d.v.v22) := okSC t he 22 (by decide)
/-- Certifies the closing multiplier at row index 23. -/
theorem okSC23 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 23)) (neg4 d.v.v23) := okSC t he 23 (by decide)
/-- Certifies the closing multiplier at row index 24. -/
theorem okSC24 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 24)) (neg4 d.v.v24) := okSC t he 24 (by decide)
/-- Certifies the closing multiplier at row index 25. -/
theorem okSC25 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 25)) (neg4 d.v.v25) := okSC t he 25 (by decide)
/-- Certifies the closing multiplier at row index 26. -/
theorem okSC26 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 26)) (neg4 d.v.v26) := okSC t he 26 (by decide)
/-- Certifies the closing multiplier at row index 27. -/
theorem okSC27 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 27)) (neg4 d.v.v27) := okSC t he 27 (by decide)
/-- Certifies the closing multiplier at row index 28. -/
theorem okSC28 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 28)) (neg4 d.v.v28) := okSC t he 28 (by decide)
/-- Certifies the closing multiplier at row index 29. -/
theorem okSC29 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 29)) (neg4 d.v.v29) := okSC t he 29 (by decide)
/-- Certifies the closing multiplier at row index 30. -/
theorem okSC30 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 30)) (neg4 d.v.v30) := okSC t he 30 (by decide)
/-- Certifies the closing multiplier at row index 31. -/
theorem okSC31 (T : Tr) (c g : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true) : OKR T
  (rowC d g (nat_lit 31)) (neg4 d.v.v31) := okSC t he 31 (by decide)
/-- all rows of a segment -/
def hcS (T : Tr) (c g w : Nat) (d : Dat) (t : Tie T c d) (he : isE d.s g = true)
  (hw : Nat.beq (wsum d.st (cells d g)) w = true) : HC T :=
  HC.mk (T := T) (Row.mk (T := T) (rowC d g (nat_lit 0)) (neg4 d.v.v0) (okSC0 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 1)) (neg4 d.v.v1) (okSC1 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 2)) (neg4 d.v.v2) (okSC2 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 3)) (neg4 d.v.v3) (okSC3 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 4)) (neg4 d.v.v4) (okSC4 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 5)) (neg4 d.v.v5) (okSC5 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 6)) (neg4 d.v.v6) (okSC6 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 7)) (neg4 d.v.v7) (okSC7 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 8)) (neg4 d.v.v8) (okSC8 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 9)) (neg4 d.v.v9) (okSC9 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 10)) (neg4 d.v.v10) (okSC10 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 11)) (neg4 d.v.v11) (okSC11 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 12)) (neg4 d.v.v12) (okSC12 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 13)) (neg4 d.v.v13) (okSC13 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 14)) (neg4 d.v.v14) (okSC14 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 15)) (neg4 d.v.v15) (okSC15 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 16)) (neg4 d.v.v16) (okSC16 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 17)) (neg4 d.v.v17) (okSC17 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 18)) (neg4 d.v.v18) (okSC18 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 19)) (neg4 d.v.v19) (okSC19 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 20)) (neg4 d.v.v20) (okSC20 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 21)) (neg4 d.v.v21) (okSC21 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 22)) (neg4 d.v.v22) (okSC22 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 23)) (neg4 d.v.v23) (okSC23 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 24)) (neg4 d.v.v24) (okSC24 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 25)) (neg4 d.v.v25) (okSC25 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 26)) (neg4 d.v.v26) (okSC26 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 27)) (neg4 d.v.v27) (okSC27 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 28)) (neg4 d.v.v28) (okSC28 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 29)) (neg4 d.v.v29) (okSC29 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 30)) (neg4 d.v.v30) (okSC30 T c g d t he))
    (Row.mk (T := T) (rowC d g (nat_lit 31)) (neg4 d.v.v31) (okSC31 T c g d t he)) c g w (okWC t hw)

end

end QED.FourLoop.GroupV.Relations
