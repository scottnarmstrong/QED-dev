/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedClosedTests
public import QED.FourLoop.LineTrace.PackedTarget

/-! # Right and wrong hints for the packed test

Each wrong hint, claim, program or change of the layout in this file must be refused, and the right
ones next to them must be accepted. These theorems keep the definitions of the test from being
weakened by a later change. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedTest.Refusals
open QED.FourLoop.LineTrace.PackedTest

/-! ### Wrong hints and wrong data for one step: each must be refused. The first theorem of a group
shows that the right hint is accepted. -/

def N : Nat := nat_lit 64
/-- a lane -/
def r (k v : Nat) : Nat := Nat.add (Nat.shiftLeft k V) v
def two (a b : Nat) : Nat := Nat.add a (Nat.shiftLeft b w)
def cd (c : Nat) : Nat := Nat.shiftLeft c E
/-- all letters, all digits -/
def all : NL := .cons 10 (.cons 9
    (.cons 8 (.cons 7 (.cons 6 (.cons 5 (.cons 4 (.cons 3 (.cons 2 (.cons 1 (.cons 0 .nil))))))))))
def dgs : NL := .cons 1 (.cons 2
    (.cons 3 (.cons 4 (.cons 5 (.cons 8
    (.cons 9 (.cons 10 (.cons 11 (.cons 12 (.cons 13 .nil))))))))))
/-- one step: a copy of the register `b` -/
noncomputable def one (b : Blk) (h : Hint) (k : Blk → Bool) : Bool := step N 11 29 6 8
    (.cons 1 0 .one 0 .nil) h (.cons 3 0 b .nil) k
noncomputable def acc (b : Blk) (h : Hint) : Bool := one b h (fun _ => true)
/-- a hint without a network -/
def hint (g : Reg) : Hint := .mk 0 .nil g
/-- the head of a letter 0 with the digit 1 -/
def c1 : Nat := dh 0 1

theorem right_one : one (.cons c1 1 5 .nil) (hint (.keep c1 (2 ^ 35 - 1) 1 .nil))
    (same (.cons c1 1 5 .nil)) = true := by decide +kernel
/-- the digit may stay in the lane -/
theorem right_lane : one (.cons c1 1 5 .nil) (hint (.keep 0 0 1 .nil))
    (same (.cons 0 1 (r (cd c1) 5) .nil)) = true := by decide +kernel
/-- 1. the zero region with a longer row -/
theorem zero_long : acc (.cons 0 2 (two 0 5) .nil) (hint (.zero 0 (.cons 2 .nil))) = false := by
  decide +kernel
theorem zero_long' : acc (.cons 0 2 (two 0 5) .nil) (hint (.zero 1 (.cons 1 .nil))) = false := by
  decide +kernel
/-- 2. a row longer than the first -/
theorem row_long : acc (.cons 0 3 (two 5 (two 7 9)) .nil) (hint (.keep 0 0 1 (.cons 2 .nil))) =
    false := by decide +kernel
/-- 3. more lanes than N -/
theorem lanes_many : acc (.cons 0 65 (Nat.shiftLeft 5 (Nat.mul 64 w)) .nil)
    (hint (.keep 0 0 65 .nil)) = false := by decide +kernel
theorem lanes_many' : acc (.cons 0 65 (Nat.shiftLeft 5 (Nat.mul 64 w)) .nil) (hint (.zero 65 .nil))
    = false := by decide +kernel
/-- 4. guard bits -/
theorem mask_24 : acc (.cons c1 2 (two 5 7) .nil)
    (hint (.keep (Nat.add c1 (2 ^ 35)) (2 ^ 35) 2 .nil)) = false := by decide +kernel
theorem mask_wide : acc (.cons 0 2 (two 5 7) .nil) (hint (.keep 0 (2 ^ 36) 2 .nil)) = false := by
  decide +kernel
theorem mask_wider : acc (.cons 0 2 (two 5 7) .nil) (hint (.keep 0 (2 ^ 296 - 1) 2 .nil)) = false :=
    by decide +kernel
/-- two keys whose exponents run into the guard bit -/
theorem guard_exps : step N 11 29 6 8 (.cons 1 0 (.vec (.cons 3 .nil) all) 0 .nil)
    (hint (.node 1 (.keep 0 0 1 .nil) (.keep 8 0 1 .nil)))
    (.cons 3 0 (.cons (Nat.shiftLeft 1 4) 1 (r (2 ^ 42 - 1) 5) .nil) .nil) (fun _ => true) =
        false := by decide +kernel
/-- 5. factors out of the range: the limit is 2 ^ 66, and it is tested again after the factor of a
contraction of a letter with itself -/
theorem factor_ok : step N 11 29 6 8 (.cons (2 ^ 33) 8 .one 0 .nil) (hint (.keep 0 0 1 .nil))
    (.cons 3 0 (.cons 0 1 5 .nil) .nil)
    (same (.cons 0 1 (20 * 2 ^ 31 - 40) .nil)) = true := by decide +kernel
theorem factor_big : step N 11 29 6 8 (.cons (2 ^ 66) 0 .one 0 .nil) (hint (.keep 0 0 1 .nil))
    (.cons 3 0 (.cons 0 1 5 .nil) .nil) (fun _ => true) = false := by decide +kernel
noncomputable def own (p q : Nat) (x : Nat) (k : Blk → Bool) : Bool :=
  step N 11 29 6 8 (.cons p q (.cls 0 dgs all) 0 .nil) (hint (.keep 0 (2 ^ 35 - 1) 2 .nil))
      (.cons 3 0 (.cons 32 2 x .nil) .nil) k
theorem own_ok : own 1 0 (two 1 0) (same (.cons 0 2 (two dm 0) .nil)) = true := by decide +kernel
theorem own_big : own 0 (2 ^ 66 - 1) (two (2 ^ 216) 0) (fun _ => true) = false := by decide +kernel
theorem own_big' : own 0 (2 ^ 35) (two (2 ^ 216) 0) (fun _ => true) = false := by decide +kernel
theorem factor_big' : step N 11 29 6 8 (.cons 0 (2 ^ 67) .one 0 .nil) (hint (.keep 0 0 1 .nil))
    (.cons 3 0 (.cons 0 1 5 .nil) .nil) (fun _ => true) = false := by decide +kernel
/-- 6. heads: digits that the key does not have; a head that is too large; a blade in a lane at the
next step -/
theorem head_wrong : acc (.cons c1 1 5 .nil) (hint (.keep (dh 0 2) (2 ^ 35 - 1) 1 .nil)) = false :=
    by decide +kernel
theorem head_more : acc (.cons c1 1 5 .nil) (hint (.keep (dh 0 3) c1 1 .nil)) = false := by
  decide +kernel
theorem head_big : acc (.cons 0 2 (two 5 7) .nil) (hint (.keep (2 ^ 36) 0 2 .nil)) = false := by
  decide +kernel
theorem blade_lane : acc (.cons 0 1 (r (cd 1) 5) .nil) (hint (.keep 0 0 1 .nil)) = false := by
  decide +kernel
/-- 7. a sum that is not zero; two keys in one place; records left over; no hint -/
theorem not_zero : acc (.cons 0 1 5 .nil) (hint (.zero 1 .nil)) = false := by decide +kernel
theorem other_key : acc (.cons 0 2 (two 5 (r 1 5)) .nil) (hint (.keep 0 0 1 (.cons 1 .nil))) =
    false := by decide +kernel
theorem left_over : acc (.cons 0 2 (two 5 7) .nil) (hint (.keep 0 0 1 .nil)) = false := by
  decide +kernel
theorem left_node : acc (.cons 0 3 (two 5 (two 6 7)) .nil)
    (hint (.node 1 (.keep 0 0 1 .nil) (.keep 0 0 1 .nil))) = false := by decide +kernel
theorem left_node' : acc (.cons 0 3 (two 5 (two 6 7)) .nil)
    (hint (.node 2 (.keep 0 0 1 .nil) (.keep 0 0 1 .nil))) = false := by decide +kernel
theorem no_hint : acc (.cons 0 1 5 .nil) .nil = false := by decide +kernel
/-- 8. a block with more lanes than it says; a digit in a lane when its letter is closed; a digit 6,
7 or 14 -/
theorem block_long : acc (.cons 0 1 (two 5 7) .nil) (hint (.keep 0 0 1 .nil)) = false := by
  decide +kernel
noncomputable def cls0 (b : Blk) (h : Hint) : Bool := step N 11 29 6 8
    (.cons 1 0 (.cls 0 dgs all) 0 .nil) h (.cons 3 0 b .nil) (fun _ => true)
theorem close_right : cls0 (.cons c1 1 5 .nil) (hint (.keep 1 (2 ^ 35 - 1) 1 .nil)) = true := by
  decide +kernel
theorem close_lane : cls0 (.cons 0 1 (r (cd c1) 5) .nil) .nil = false := by decide +kernel
theorem close_six : cls0 (.cons (dh 0 6) 1 5 .nil) .nil = false := by decide +kernel
theorem close_part : cls0 (.cons (dh 0 9) 1 5 .nil) .nil = false := by decide +kernel

/-! ### Wrong lists of letters and digits -/

def rec1 (k v : Nat) : Nat := r k v
def m5 : Nat := 2 ^ 217 - 5
def three (a b c : Nat) : Nat := two a (two b c)
/-- `1 + e_v` times the block with the head `c` and the one value 5 -/
noncomputable def ve (v ls : NL) (c n : Nat) (k : Blk → Bool) : Bool :=
  step N 11 29 6 8 (.cons 1 0 (.vec v ls) 0 .nil) (hint (.keep 0 0 n .nil))
      (.cons 3 0 (.cons c 1 5 .nil) .nil) k
/-- right: 1 + e_0 on e_0 e_1 has three terms -/
theorem right_vec : ve (.cons 0 .nil) (.cons 1 (.cons 0 .nil)) 3 3
    (same (.cons 0 3 (three (r (cd 3) 5) (r (cd 2) m5) (r (Nat.add (cd 1) 1) 5)) .nil)) = true :=
    by decide +kernel
theorem right_all : ve (.cons 0 .nil) all 3 3
    (same (.cons 0 3 (three (r (cd 3) 5) (r (cd 2) m5) (r (Nat.add (cd 1) 1) 5)) .nil)) = true :=
    by decide +kernel
/-- a letter that is missing -/
theorem miss : ve (.cons 0 .nil) (.cons 1 .nil) 3 2 (fun _ => true) = false := by decide +kernel
/-- the same letter twice: two of three terms are gone -/
theorem twice : ve (.cons 0 .nil) (.cons 10 (.cons 10 .nil)) 3 1 (fun _ => true) = false := by
  decide +kernel
/-- a letter 11 -/
theorem letter_11 : ve (.cons 0 .nil) (.cons 11 .nil) 3 1 (fun _ => true) = false := by
  decide +kernel
/-- the other order: other signs -/
theorem order : ve (.cons 0 .nil) (.cons 0 (.cons 1 .nil)) 3 3 (fun _ => true) = false := by
  decide +kernel
/-- a letter that the instruction inserts is missing from the list: its term is gone -/
theorem new_right : ve (.cons 0 .nil) (.cons 1 (.cons 0 .nil)) 2 3 (fun _ => true) = true := by
  decide +kernel
theorem new_miss : ve (.cons 0 .nil) (.cons 1 .nil) 2 2 (fun _ => true) = false := by decide +kernel
theorem open_right : step N 11 29 6 8 (.cons 1 0 (.opn 0 (.cons 5 .nil)) 0 .nil)
    (hint (.keep 0 0 1 .nil)) (.cons 3 0 (.cons 0 1 5 .nil) .nil)
    (same (.cons 0 1 (r (cd 32) 5) .nil)) = true := by decide +kernel
theorem open_miss : step N 11 29 6 8 (.cons 1 0 (.opn 0 .nil) 0 .nil) .nil
    (.cons 3 0 (.cons 0 1 5 .nil) .nil) (fun _ => true) = false := by decide +kernel
theorem close_miss : step N 11 29 6 8 (.cons 1 0 (.cls 0 (.cons 1 .nil) .nil) 0 .nil) .nil
    (.cons 3 0 (.cons c1 1 5 .nil) .nil) (fun _ => true) = false := by decide +kernel
theorem close_miss' : step N 11 29 6 8 (.cons 1 0 (.cls 0 (.cons 9 .nil) .nil) 0 .nil) .nil
    (.cons 3 0 (.cons (Nat.add (dh 0 9) (dh 1 8)) 1 5 .nil) .nil) (fun _ => true) = false :=
    by decide +kernel
/-- digits that do not exist -/
theorem digit_14 : step N 11 29 6 8 (.cons 1 0 (.cls 0 (.cons 14 .nil) all) 0 .nil) .nil
    (.cons 3 0 (.cons (Nat.add (dh 0 14) (dh 5 15)) 1 5 .nil) .nil) (fun _ => true) = false :=
    by decide +kernel
theorem digit_miss : step N 11 29 6 8 (.cons 1 0 (.cls 0 (.cons 2 .nil) all) 0 .nil) .nil
    (.cons 3 0 (.cons c1 1 5 .nil) .nil) (fun _ => true) = false := by decide +kernel
/-- a head above 35 bits -/
theorem start_36 : step N 11 29 6 8 (.cons 1 0 .one 0 .nil) (hint (.keep 0 0 1 .nil))
    (.cons 3 0 (.cons (2 ^ 35) 1 5 .nil) .nil) (fun _ => true) = false := by decide +kernel

/-! A sum of two stored lists, as for a sum over hosts: `2 A - 3 B`. The first theorem is the right
one, the others must be refused. The last two show what the test cannot see: it computes modulo `2 ^
217`. -/

/-- the keys 1, 2 with 5, 7 -/
def A : Blk := .cons 0 2 (two (r 1 5) (r 2 7)) .nil
/-- the keys 2, 3 with 3, 1 -/
def B : Blk := .cons 0 2 (two (r 2 3) (r 3 1)) .nil
def neg (n : Nat) : Nat := Nat.sub (2 ^ 217) n
/-- The array is 1, 2 of `A`, then 2, 3 of `B`. -/
noncomputable def ab (p q : Nat) (g : Reg) (e : Blk) : Bool :=
  test N (.cons 11 29 6 8 (.cons p 0 .one 0 (.cons 0 q .one 1 .nil)) (hint g) .nil)
      (.cons 3 0 A (.cons 3 0 B .nil)) (.last 0 29 6 e)
def one1 : Reg := .keep 0 0 1 .nil
def goodR : Reg := .node 1 one1 (.node 2 (.keep 0 0 1 (.cons 1 .nil)) one1)
def e3 (a b c : Nat) : Blk := .cons 0 1 (r 1 a) (.cons 0 1 (r 2 b) (.cons 0 1 (r 3 c) .nil))

theorem sum_right : ab 2 3 goodR (e3 10 5 (neg 3)) = true := by decide +kernel
/-- a wrong coefficient in the result; a factor changed; a record missing in the result -/
theorem sum_coeff : ab 2 3 goodR (e3 10 6 (neg 3)) = false := by decide +kernel
theorem sum_factor : ab 2 4 goodR (e3 10 5 (neg 3)) = false := by decide +kernel
theorem sum_missing : ab 2 3 goodR (.cons 0 1 (r 1 10) (.cons 0 1 (r 2 5) .nil)) = false := by
  decide +kernel
/-- a record dropped: the last lane has no region; a region ends too early; it is called zero -/
theorem sum_drop : ab 2 3 (.node 1 one1 (.keep 0 0 1 (.cons 1 .nil)))
    (.cons 0 1 (r 1 10) (.cons 0 1 (r 2 5) .nil)) = false := by decide +kernel
theorem sum_early : ab 2 3 (.node 1 one1 (.node 1 one1 one1)) (e3 10 14 (neg 9)) = false := by
  decide +kernel
theorem sum_zero : ab 2 3 (.node 1 one1 (.node 2 (.keep 0 0 1 (.cons 1 .nil)) (.zero 1 .nil)))
    (.cons 0 1 (r 1 10) (.cons 0 1 (r 2 5) .nil)) = false := by decide +kernel
/-- a wrong region: records with two keys are added -/
theorem sum_region : ab 2 3 (.node 2 (.keep 0 0 1 (.cons 1 .nil)) (.node 1 one1 one1))
    (e3 24 (neg 9) (neg 3)) = false := by decide +kernel
/-- an empty hint, an empty result -/
theorem sum_nothing : ab 2 3 (.zero 4 .nil) .nil = false := by decide +kernel
/-- factors out of the range -/
theorem sum_large : ab (2 ^ 66) 3 goodR (e3 (5 * 2 ^ 66) (neg 9) (neg 3)) = false := by
  decide +kernel
/-- a register that does not exist -/
theorem sum_no_reg : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 (.cons 0 3 .one 7 .nil))
    (hint (.keep 0 0 2 .nil)) .nil) (.cons 3 0 A (.cons 3 0 B .nil))
  (.last 0 29 6 (.cons 0 2 (two (r 1 10) (r 2 14)) .nil)) = false := by decide +kernel
theorem sum_no_end_reg : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 .nil) (hint (.keep 0 0 2 .nil))
    .nil) (.cons 3 0 A .nil) (.last 2 29 6 .nil) = false := by decide +kernel

/-! ### Digits: wrong claims about size and degree must be refused. A digit has 31 bits, the claim
is `-2 ^ b ≤ digit < 2 ^ b`. -/

def dd (j : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul 31 j)
/-- the register `x` with one lane and the claims `b0`, `D0`, times `p - q`, with the claims `b`,
`D`, `R` for the result -/
noncomputable def dg (b D R p q b0 D0 x : Nat) (k : Blk → Bool) : Bool :=
  step N 11 b D R (.cons p q .one 0 .nil) (hint (.keep 0 0 1 .nil))
      (.cons b0 D0 (.cons 0 1 x .nil) .nil) k
def yes : Blk → Bool := fun _ => true
/-- size: 5 and -5 need 3 bits, -8 also, 8 does not fit -/
theorem size_ok : dg 3 0 0 1 0 3 0 5 yes = true := by decide +kernel
theorem size_neg : dg 3 0 0 0 1 3 0 5 (same (.cons 0 1 (neg 5) .nil)) = true := by decide +kernel
theorem size_edge : dg 3 0 0 1 0 3 0 (neg 8) yes = true := by decide +kernel
theorem size_edge' : dg 3 0 0 1 0 3 0 8 yes = false := by decide +kernel
theorem size_small : dg 2 0 0 1 0 3 0 5 yes = false := by decide +kernel
theorem size_small' : dg 2 0 0 0 1 3 0 5 yes = false := by decide +kernel
/-- the same in the middle and at the top: `5 d ^ 3 - 7 d ^ 2`, `-5 d ^ 6 + 7` -/
theorem mid_ok : dg 3 3 0 1 0 3 3 (5 * dd 3 - 7 * dd 2) yes = true := by decide +kernel
theorem mid_small : dg 2 3 0 1 0 3 3 (5 * dd 3 - 7 * dd 2) yes = false := by decide +kernel
theorem mid_deg : dg 3 2 0 1 0 3 3 (5 * dd 3 - 7 * dd 2) yes = false := by decide +kernel
theorem top_ok : dg 3 6 0 1 0 3 6 (neg (5 * dd 6) + 7) yes = true := by decide +kernel
theorem top_small : dg 2 6 0 1 0 3 6 (neg (5 * dd 6) + 7) yes = false := by decide +kernel
theorem top_deg : dg 3 5 0 1 0 3 6 (neg (5 * dd 6) + 7) yes = false := by decide +kernel
/-- a digit that is too large is not one more in the next digit: `2 ^ 31 - 1` is not `d - 1` with
degree 0 -/
theorem carry : dg 29 0 0 1 0 29 0 (2 ^ 31 - 1) yes = false := by decide +kernel
theorem carry' : dg 29 0 0 1 0 29 0 (2 ^ 30) yes = false := by decide +kernel
/-- the claims themselves: 30 bits, degree 7, are too much -/
theorem claim_b : dg 30 0 0 1 0 3 0 5 yes = false := by decide +kernel
theorem claim_D : dg 3 7 0 1 0 3 0 5 yes = false := by decide +kernel
/-- room for the sum: `(R + 2) * norm * 2 ^ b0 + 2 ^ b < 2 ^ 31` -/
theorem room_ok : dg 28 0 0 (2 ^ 26) 0 3 0 1 yes = true := by decide +kernel
theorem room_big : dg 29 0 0 (3 * 2 ^ 26) 0 3 0 1 yes = false := by decide +kernel
theorem room_rows : dg 28 0 14 (2 ^ 26) 0 3 0 1 yes = false := by decide +kernel
/-- the degree of the product: factor `4 d - 8` and `8 d - 4 d ^ 2` on degree 5, closed letters on
degree 6 -/
theorem deg_1 : dg 6 6 0 (4 * dd 1) 8 3 5 (5 * dd 5) yes = true := by decide +kernel
theorem deg_2 : dg 6 6 0 (8 * dd 1) (4 * dd 2) 3 5 (5 * dd 5) yes = false := by decide +kernel
theorem deg_2' : dg 6 6 0 (8 * dd 1) (4 * dd 2) 3 4 (5 * dd 4) yes = true := by decide +kernel
noncomputable def cl (D0 x : Nat) : Bool := step N 11 7 6 0 (.cons 1 0 (.cls 0 dgs all) 0 .nil)
    (hint (.keep 0 0 1 .nil)) (.cons 3 D0 (.cons 32 1 x .nil) .nil) yes
/-- `d ^ 6` times `d` would be zero modulo `2 ^ 217` -/
theorem close_deg : cl 6 (dd 6) = false := by decide +kernel
theorem close_deg' : cl 5 (dd 5) = true := by decide +kernel
/-- A closed letter in a register of degree 6: only the blocks with the letter in the blade get one
more power, so only their values must have degree 5. -/
theorem close_claim : cl 6 (dd 5) = true := by decide +kernel
noncomputable def clr (p q D n : Nat) (t : Blk) : Bool := step N 11 29 6 0
    (.cons p q (.cls 0 dgs all) 0 .nil) (hint (.keep 0 0 n .nil)) (.cons 3 D t .nil) yes
theorem close_mixed : clr 1 0 6 2 (.cons (dh 0 1) 1 (dd 6) (.cons 32 1 (dd 5) .nil)) = true := by
  decide +kernel
theorem close_mixed' : clr 1 0 6 2 (.cons (dh 0 1) 1 (dd 5) (.cons 32 1 (dd 6) .nil)) = false := by
  decide +kernel
/-- the same with one bad lane of three, in the middle and at the end, and with a negative value -/
theorem close_lanes : clr 1 0 6 3 (.cons 32 3 (two (r 0 5) (two (r 1 (dd 5)) (r 2 (neg (dd 5)))))
    .nil) = true := by decide +kernel
theorem close_mid : clr 1 0 6 3 (.cons 32 3 (two (r 0 5) (two (r 1 (dd 6)) (r 2 5))) .nil) =
    false := by decide +kernel
theorem close_end : clr 1 0 6 3 (.cons 32 3 (two (r 0 5) (two (r 1 5) (r 2 (neg (dd 6))))) .nil) =
    false := by decide +kernel
/-- with a factor of degree 1, on either side of the difference: degree 4 -/
theorem close_f1 : clr (dd 1) 0 5 1 (.cons 32 1 (dd 4) .nil) = true := by decide +kernel
theorem close_f1' : clr (dd 1) 0 5 1 (.cons 32 1 (dd 5) .nil) = false := by decide +kernel
theorem close_f1r : clr 0 (dd 1) 5 1 (.cons 32 1 (dd 4) .nil) = true := by decide +kernel
theorem close_f1r' : clr 0 (dd 1) 5 1 (.cons 32 1 (dd 5) .nil) = false := by decide +kernel
/-- a factor of degree 2 is refused with every degree: the product with the factor of the letter is
above `2 ^ 66` -/
theorem close_f2 : clr 0 (dd 2) 0 1 (.cons 32 1 5 .nil) = false := by decide +kernel
/-- above the grade nothing is computed and nothing is tested -/
theorem close_grade : step N 0 29 6 0 (.cons 1 0 (.cls 0 dgs all) 0 .nil) .nil
    (.cons 3 6 (.cons 35 1 (dd 6) .nil) .nil) yes = true := by decide +kernel
/-- more rows than claimed -/
def three' : Nat := two 5 (two 5 5)
noncomputable def rw3 (R : Nat) (g : Reg) : Bool := step N 11 5 0 R (.cons 1 0 .one 0 .nil) (hint g)
    (.cons 3 0 (.cons 0 3 three' .nil) .nil) yes
theorem rows_ok : rw3 2 (.keep 0 0 1 (.cons 1 (.cons 1 .nil))) = true := by decide +kernel
theorem rows_many : rw3 1 (.keep 0 0 1 (.cons 1 (.cons 1 .nil))) = false := by decide +kernel
noncomputable def z3 (R : Nat) : Bool := step N 11 5 0 R (.cons 1 0 .one 0 .nil)
    (hint (.zero 1 (.cons 1 (.cons 1 .nil)))) (.cons 3 0 (.cons 0 3 (two 5 (two 2 (neg 7))) .nil)
    .nil) yes
theorem zero_ok : z3 2 = true := by decide +kernel
theorem zero_many : z3 1 = false := by decide +kernel
/-- one bad lane between good ones -/
theorem lane_bad : step N 11 3 0 0 (.cons 1 0 .one 0 .nil) (hint (.keep 0 0 3 .nil))
    (.cons 4 0 (.cons 0 3 (two 5 (two 9 5)) .nil) .nil) yes = false := by decide +kernel
theorem lane_good : step N 11 3 0 0 (.cons 1 0 .one 0 .nil) (hint (.keep 0 0 3 .nil))
    (.cons 4 0 (.cons 0 3 (two 5 (two (neg 7) 5)) .nil) .nil) yes = true := by decide +kernel

/-! ### Row ends, results, monomials -/

/-- The end of the first row is deleted: the two records with the key 2 stay apart. The sum is the
same, but it is not the stored result. -/
def openRow : Reg := .node 1 one1 (.node 2 (.keep 0 0 2 .nil) one1)
theorem row_end : ab 2 3 openRow (e3 10 5 (neg 3)) = false := by decide +kernel
theorem row_end_first : ab 2 3 openRow (e3 10 14 (neg 3)) = false := by decide +kernel
/-- ... also with a wrong coefficient beside it, whatever the result says -/
theorem row_end_open : ab 2 3 openRow (.cons 0 1 (r 1 10) (.cons 0 2 (two (r 2 14) (r 2 (neg 9)))
    (.cons 0 1 (r 3 (neg 3)) .nil))) = true := by decide +kernel
theorem row_end_coeff : ab 2 3 openRow (.cons 0 1 (r 1 10) (.cons 0 2 (two (r 2 14) (r 2 (neg 8)))
    (.cons 0 1 (r 3 (neg 3)) .nil))) = false := by decide +kernel
/-- an empty result for a register that is not empty; a result with one record too many -/
theorem empty_result : ab 2 3 goodR .nil = false := by decide +kernel
theorem more_result : ab 2 3 goodR
    (.cons 0 1 (r 1 10) (.cons 0 1 (r 2 5) (.cons 0 1 (r 3 (neg 3)) (.cons 0 1 (r 4 1) .nil)))) =
    false := by decide +kernel
/-- of two results the second is wrong; the start register is the register 1 -/
theorem second_result : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 .nil) (hint (.keep 0 0 2 .nil))
    .nil) (.cons 3 0 A .nil)
  (.cons 0 29 6 (.cons 0 2 (two (r 1 10) (r 2 14)) .nil) (.last 1 3 0 A)) = true := by
    decide +kernel
theorem second_wrong : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 .nil) (hint (.keep 0 0 2 .nil))
    .nil) (.cons 3 0 A .nil)
  (.cons 0 29 6 (.cons 0 2 (two (r 1 10) (r 2 14)) .nil) (.last 1 3 0 B)) = false := by
    decide +kernel
/-- the claims at the end are the claims of the program and of the start -/
theorem claim_end : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 .nil) (hint (.keep 0 0 2 .nil)) .nil)
    (.cons 3 0 A .nil) (.last 1 2 0 A) = false := by decide +kernel
theorem claim_end' : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 .nil) (hint (.keep 0 0 2 .nil)) .nil)
    (.cons 3 0 A .nil) (.last 1 3 1 A) = false := by decide +kernel
/-- a first register with more than `N` lanes -/
def long : Blk := .cons 0 65 5 .nil
theorem start_long : test N (.cons 11 29 6 8 (.cons 2 0 .one 0 .nil) (hint (.keep 0 0 2 .nil)) .nil)
    (.cons 3 0 A (.cons 3 0 long .nil))
  (.last 1 3 0 A) = false := by decide +kernel

/-! ### First registers -/
theorem good_ok : good N 4 0 A = true := by decide +kernel
theorem good_neg : good N 4 1 (.cons 5 2 (two (r (cd 2) (neg 16)) (15 * 2 ^ 31)) .nil) = true := by
  decide +kernel
theorem good_size : good N 4 0 (.cons 0 1 16 .nil) = false := by decide +kernel
theorem good_size' : good N 4 0 (.cons 0 1 (neg 17) .nil) = false := by decide +kernel
theorem good_deg : good N 4 0 (.cons 0 1 (15 * 2 ^ 31) .nil) = false := by decide +kernel
theorem good_b : good N 30 0 A = false := by decide +kernel
theorem good_D : good N 4 7 A = false := by decide +kernel
theorem good_long : good N 4 0 long = false := by decide +kernel
theorem good_lanes : good N 4 0 (.cons 0 1 (two 5 5) .nil) = false := by decide +kernel
theorem good_head : good N 4 0 (.cons 5 1 (r (cd 1) 5) .nil) = false := by decide +kernel
theorem good_guard : good N 4 0 (.cons 0 1 (r (2 ^ 42) 5) .nil) = false := by decide +kernel
theorem good_guard' : good N 4 0 (.cons 0 1 (r (2 ^ 78) 5) .nil) = false := by decide +kernel
theorem good_code : good N 4 0 (.cons (2 ^ 35) 1 5 .nil) = false := by decide +kernel
theorem good_second : good N 4 0 (.cons 0 1 5 (.cons 0 1 16 .nil)) = false := by decide +kernel

/-! ### Monomials: `x` is the digit at the bits 11-13 of the code, `mon` replaces one `x` by the
variable of the key 1 -/
def x1 : Nat := 2048
noncomputable def mn (i : Ins) (b : Blk) (h : Hint) (e : Blk) : Bool := step N 11 29 6 0
    (.cons 2 0 i 0 .nil) h (.cons 3 0 b .nil) (same e)
def lower : Ins := .mon (Nat.mul 7 x1) (Nat.mul 2 x1) x1 1
def all1 (c n : Nat) : Hint := hint (.keep c (2 ^ 35 - 1) n .nil)
theorem mon_ok : mn lower (.cons (Nat.mul 2 x1) 2 (two (r 3 5) (r 4 7)) .nil) (all1 x1 2)
    (.cons x1 2 (two (r 4 10) (r 5 14)) .nil) = true := by decide +kernel
/-- a block with another digit gives nothing -/
theorem mon_other : mn lower (.cons x1 1 (r 3 5) .nil) .nil .nil = true := by decide +kernel
/-- the digit is in the lane and not in the head: refused, also if the head is not selected -/
theorem mon_lane : mn lower (.cons 0 1 (r (cd (Nat.mul 2 x1)) 5) .nil) .nil .nil = false := by
  decide +kernel
theorem mon_lane' : mn lower (.cons (Nat.mul 2 x1) 1 (r (cd x1) 5) .nil) .nil .nil = false := by
  decide +kernel
/-- more is taken from the head than it has -/
theorem mon_down : mn (.mon 0 0 x1 1) (.cons 0 1 (r 3 5) .nil) (all1 0 1) (.cons 0 1 (r 4 10) .nil)
    = false := by decide +kernel
/-- without a condition: a monomial with a part in the code -/
theorem mon_up : mn (.mon 0 0 0 (Nat.add (cd x1) 1)) (.cons x1 1 (r 3 5) .nil)
    (all1 (Nat.mul 2 x1) 1) (.cons (Nat.mul 2 x1) 1 (r 4 10) .nil) = true := by decide +kernel
/-- a monomial with a guard bit or outside of the key; an exponent that runs into the guard bit -/
theorem mon_guard : mn (.mon 0 0 0 (2 ^ 42)) (.cons 0 1 (r 3 5) .nil) (all1 0 1)
    (.cons 0 1 (r (2 ^ 42 + 3) 10) .nil) = false := by decide +kernel
theorem mon_wide : mn (.mon 0 0 0 (2 ^ 79)) (.cons 0 1 (r 3 5) .nil) (all1 0 1)
    (.cons 0 1 (r 3 10) .nil) = false := by decide +kernel
theorem mon_run : mn (.mon 0 0 0 (2 ^ 41)) (.cons 0 1 (r (2 ^ 41) 5) .nil) (all1 0 1)
    (.cons 0 1 (r (2 ^ 42) 10) .nil) = false := by decide +kernel
theorem mon_code : mn (.mon 0 0 0 (cd (2 ^ 34))) (.cons (2 ^ 34) 1 (r 3 5) .nil)
    (hint (.keep 0 0 1 .nil)) (.cons 0 1 (r (Nat.add 3 (cd (2 ^ 35))) 10) .nil) = false :=
    by decide +kernel

/-! ### The network Two stages change places of the lanes; the switches stand at any place of one
number, here from the bits 5 and 302 on. -/
def ct2 : Nat := Nat.add (Nat.shiftLeft 1 5) (Nat.shiftLeft (Nat.add 1 (Nat.shiftLeft 1 w)) 302)
def four (a b c d : Nat) : Nat := two a (two b (two c d))
/-- the stage with the gap 1 changes the lanes 0 and 1, that with the gap 2 the pairs -/
theorem net_ok : net 4 ct2 (.cons 0 5 (.cons 1 302 .nil)) (four 5 6 7 8) = four 7 8 6 5 := by
  decide +kernel
/-- all other bits of the number are ignored: also those of a lane that the stage does not use -/
theorem net_bits : net 4 (Nat.add ct2 (Nat.shiftLeft 1 (Nat.add 5 w)))
    (.cons 0 5 (.cons 1 302 .nil)) (four 5 6 7 8) = four 7 8 6 5 := by decide +kernel
/-- the places beyond `N` do not change, a gap that is not below `N` does nothing -/
theorem net_far : net 4 (low (Nat.mul 9 w)) (.cons 2 0 (.cons 7 3 .nil)) (four 5 6 7 8) =
    four 5 6 7 8 := by decide +kernel
/-- a step with a network, and with a wrong switch -/
noncomputable def nt (ct : Nat) : Bool := step 4 11 5 0 1 (.cons 1 0 .one 0 .nil)
    (.mk ct (.cons 0 5 .nil) (.keep 0 0 1 (.cons 1 .nil)))
  (.cons 3 0 (.cons 0 1 (r 1 5) (.cons 0 1 (r 1 2) .nil)) .nil) (same (.cons 0 1 (r 1 7) .nil))
theorem nt_ok : nt 0 = true := by decide +kernel
theorem nt_swap : nt 32 = true := by decide +kernel
noncomputable def nt3 (ct : Nat) : Bool := step 4 11 5 0 1 (.cons 1 0 .one 0 .nil)
    (.mk ct (.cons 1 5 .nil) (.node 2 (.keep 0 0 1 (.cons 1 .nil)) (.keep 0 0 1 .nil)))
  (.cons 3 0 (.cons 0 3 (two (r 2 5) (two (r 1 2) (r 1 4))) .nil) .nil)
      (same (.cons 0 1 (r 1 6) (.cons 0 1 (r 2 5) .nil)))
theorem nt3_ok : nt3 32 = true := by decide +kernel
theorem nt3_no : nt3 0 = false := by decide +kernel

/-! ### The pattern of the switches -/
def quot (N e : Nat) : Nat := let g := Nat.shiftLeft w e
  Nat.mul (Nat.div (low (Nat.mul N w)) (low (Nat.mul 2 g))) (Nat.div (low g) (low w))
theorem pat_quot : ∀ j < 8, ∀ e < 10, pat (2 ^ j) e = quot (2 ^ j) e := by decide +kernel

/-! A letter that is in the blade is opened again: the two digits go to the same place, and the key
can run over into the value of the next lane. A lane with the digit 6 at the last index (or 14, with
the 8 in the head) and the value 0 makes `5` of the `4` in the next lane. -/

/-- the lanes: digit 6 at the index 5 with the value 0, then the values 3 and -4 at the same key.
The sum is not zero. -/
def over : Nat := three (r (cd (dh 5 6)) 0) 3 (neg 4)
def zeros : Hint := hint (.node 1 (.zero 1 .nil) (.zero 1 (.cons 1 .nil)))
/-- `opn 5` on the letter `5 + 5` -/
theorem open_again : step N 11 29 6 1 (.cons 1 0 (.opn 5 all) 0 .nil) zeros
    (.cons 3 0 (.cons 1024 3 over .nil) .nil) (same .nil) = false := by decide +kernel
/-- `cls 0` with the digit `8 + 5`: it opens the index 5 -/
def c13 : Nat := Nat.add 1024 (Nat.add (dh 0 13) (dh 5 8))
theorem close_again : step N 11 29 6 1 (.cons 1 0 (.cls 0 dgs all) 0 .nil) zeros
    (.cons 3 0 (.cons c13 3 over .nil) .nil) (same .nil) = false := by decide +kernel
/-- the same letter in the blade does no harm if the closed letter has the digit of a generator, or
if another index is opened -/
theorem open_other : step N 11 29 6 1 (.cons 1 0 (.opn 4 all) 0 .nil) (hint (.keep 0 0 2 .nil))
    (.cons 3 0 (.cons 1024 1 5 .nil) .nil) (fun _ => true) = true := by decide +kernel
theorem close_other : step N 11 29 6 1 (.cons 1 0 (.cls 0 dgs all) 0 .nil) (hint (.keep 0 0 2 .nil))
    (.cons 3 0 (.cons (Nat.add 1024 (dh 0 1)) 1 5 .nil) .nil) (fun _ => true) = true :=
    by decide +kernel

/-! ### Wrong programs: each must be refused. -/

def pr (i : Ins) : Prog := .cons 11 29 6 0 (.cons 1 0 .one 0 (.cons 1 0 i 0 .nil)) .nil .nil
theorem ok_vec : okP (pr (.vec (.cons 0 (.cons 4 (.cons 2 .nil))) .nil)) = true := by decide +kernel
theorem ok_twice : okP (pr (.vec (.cons 0 (.cons 4 (.cons 0 .nil))) .nil)) = false := by
  decide +kernel
theorem ok_five : okP (pr (.vec (.cons 5 .nil) .nil)) = false := by decide +kernel
theorem ok_opn : okP (pr (.opn 5 .nil)) = true := by decide +kernel
theorem ok_opn' : okP (pr (.opn 6 .nil)) = false := by decide +kernel
theorem ok_cls : okP (pr (.cls 0 (.cons 13 (.cons 8 (.cons 5 (.cons 1 .nil)))) .nil)) = true := by
  decide +kernel
theorem ok_digit : ∀ t ∈ [0, 6, 7, 14, 15], okP (pr (.cls 0 (.cons 1 (.cons t .nil)) .nil)) =
    false := by decide +kernel
theorem ok_cls' : okP (pr (.cls 6 .nil .nil)) = false := by decide +kernel
theorem ok_mon : okP (pr (.mon (2 ^ 35 - 1) 0 0 0)) = true := by decide +kernel
theorem ok_mon' : okP (pr (.mon (2 ^ 35) 0 0 0)) = false := by decide +kernel

/-! ### Wrong changes of the layout: each must be refused. `low_bit` and `wide_mask` were accepted
by the first draft. -/

/-- the register `t` in the layout `l` is `a` -/
noncomputable def lay (l : Mv) (t a : Blk) : Bool := relay 64 l t (same a)
noncomputable def any (l : Mv) (t : Blk) : Bool := relay 64 l t fun _ => true
/-- right: the field of three bits from bit 3 moves to bit 0 -/
theorem lay_dn : lay (.dn 56 3 .nil) (.cons 0 1 (r 40 5) .nil) (.cons 0 1 (r 5 5) .nil) = true := by
  decide +kernel
theorem lay_up : lay (.up 7 10 .nil) (.cons 0 1 (r 5 5) .nil) (.cons 0 1 (r 5120 5) .nil) = true :=
    by decide +kernel
/-- right: two fields at the same place are added, 5 + 6 -/
theorem lay_sum : lay (.dn 56 3 (.up 7 0 .nil)) (.cons 0 1 (r 46 5) .nil) (.cons 0 1 (r 11 5) .nil)
    = true := by decide +kernel
/-- right: the head goes into the lanes -/
theorem lay_head : lay (.dn (cd 7) 43 (.up 7 3 .nil)) (.cons 6 2 (two (r 1 5) (r 2 7)) .nil)
    (.cons 0 2 (two (r 14 5) (r 22 7)) .nil) = true := by decide +kernel
/-- right: the blocks turn round -/
theorem lay_two : lay (.up 7 0 .nil) (.cons 0 1 (r 1 5) (.cons 0 1 (r 2 7) .nil))
    (.cons 0 1 (r 2 7) (.cons 0 1 (r 1 5) .nil)) = true := by decide +kernel
/-- right: the highest field below the guard bit -/
theorem lay_top : lay (.up 1 77 .nil) (.cons 0 1 (r 1 5) .nil) (.cons 0 1 (r (2 ^ 77) 5) .nil) =
    true := by decide +kernel
/-- a mask with a bit below the shift: the value 5 would become 5 + 2 ^ 216 -/
theorem low_bit : any (.dn 1 1 .nil) (.cons 0 1 (r 1 5) .nil) = false := by decide +kernel
theorem low_bit' : any (.dn 57 3 .nil) (.cons 0 1 (r 40 5) .nil) = false := by decide +kernel
/-- a mask above the key: the key of the first lane would come from the value of the second -/
theorem wide_mask : any (.dn (2 ^ 79) 79 .nil) (.cons 0 2 (two (r 0 5) (r 0 7)) .nil) = false := by
  decide +kernel
theorem wide_mask' : any (.dn (7 * 2 ^ 78) 78 .nil) (.cons 0 2 (two (r 0 5) (r 0 7)) .nil) =
    false := by decide +kernel
theorem wide_mask'' : any (.up 7 0 (.dn (2 ^ 80) 80 .nil)) (.cons 0 2 (two (r 0 5) (r 0 7)) .nil) =
    false := by decide +kernel
/-- a field that leaves the lane, and a sum of fields that does -/
theorem too_high : any (.up 1 78 .nil) (.cons 0 1 (r 1 5) .nil) = false := by decide +kernel
theorem too_high' : any (.up 1 79 .nil) (.cons 0 2 (two (r 1 5) (r 0 7)) .nil) = false := by
  decide +kernel
theorem sum_high : any (.up 1 77 (.up 2 76 .nil)) (.cons 0 1 (r 3 5) .nil) = false := by
  decide +kernel
/-- more lanes than `N`: the lane 64 would lose its record -/
theorem lay_lanes : any (.up 7 0 .nil) (.cons 0 65 (Nat.shiftLeft 5 (Nat.mul 64 w)) .nil) = false :=
    by decide +kernel
/-- a head above 35 bits -/
theorem lay_head_36 : any (.up 7 0 .nil) (.cons (2 ^ 36) 2 (two (r 0 5) (r 0 7)) .nil) = false := by
  decide +kernel
/-- the guard bit of the exponents may be set by a change of the layout, but the next step refuses
the register -/
theorem lay_guard : any (.up 1 42 .nil) (.cons 0 1 (r 1 5) .nil) = true := by decide +kernel
theorem lay_guard' : relay 64 (.up 1 42 .nil) (.cons 0 1 (r 1 5) .nil)
    (fun t => acc t (hint (.keep 0 0 1 .nil))) = false := by decide +kernel
/-- in a program: the register that is named, the claims go with it -/
def p1 : LP := .rel 0 (.up 7 10 .nil) .nil
theorem prog_right : testT 64 p1 (.cons 3 0 (.cons 0 1 (r 5 5) .nil) .nil)
    (.last 0 3 0 (.cons 0 1 (r 5120 5) .nil)) = true := by decide +kernel
theorem prog_claim : testT 64 p1 (.cons 3 0 (.cons 0 1 (r 5 5) .nil) .nil)
    (.last 0 2 0 (.cons 0 1 (r 5120 5) .nil)) = false := by decide +kernel
theorem prog_value : testT 64 p1 (.cons 3 0 (.cons 0 1 (r 5 5) .nil) .nil)
    (.last 0 3 0 (.cons 0 1 (r 5120 6) .nil)) = false := by decide +kernel
theorem prog_key : testT 64 p1 (.cons 3 0 (.cons 0 1 (r 5 5) .nil) .nil)
    (.last 0 3 0 (.cons 0 1 (r 5121 5) .nil)) = false := by decide +kernel
theorem prog_miss : testT 64 (.rel 1 (.up 7 10 .nil) .nil) (.cons 3 0 (.cons 0 1 (r 5 5) .nil) .nil)
    (.last 0 3 0 (.cons 0 1 (r 5120 5) .nil)) = false := by decide +kernel
/-- the test of the instructions goes through the changes of the layout -/
def bad : Sum := .cons 1 0 (.mon (2 ^ 35) 0 0 0) 0 .nil
def fair : Sum := .cons 1 0 (.mon 7 0 0 0) 0 .nil
theorem ok_right : okL (.rel 0 .nil (.st 11 3 0 1 fair .nil .nil)) = true := by decide +kernel
theorem ok_bad : okL (.rel 0 .nil (.st 11 3 0 1 bad .nil .nil)) = false := by decide +kernel
theorem ok_bad' : okL (.st 11 3 0 1 fair .nil (.rel 0 .nil (.st 11 3 0 1 bad .nil .nil))) = false :=
    by decide +kernel

/-! Right and wrong notes for the change from scalar products to labels. The example has one scalar
product, `G 0 1`, the transfer with one component, `W 2`, and two labels of lines, `0` and `1`. -/

/-- the scalar product `G 0 1` is `1 + 2 x - y`, the component 2 of the transfer has the
coefficients 3 and -1 -/
def nP : Lab.Par where
  G i j := if (i, j) = (0, 1) then [(0, 1), (1, 2), (2, -1)] else []
  W q := if q = 2 then [(0, 3), (1, -1)] else []
  ls := [0, 1]
/-- the same with a scalar product that has the label 15 -/
def nQ : Lab.Par := { nP with G := fun _ _ => [(15, 1)] }
/-- the terms as a sum -/
def nS : List Lab.MT → Sum
  | [] => .nil
  | t :: l => .cons t.c.toNat (-t.c).toNat (.mon t.mask t.val t.dn t.up) t.j (nS l)
/-- one step with the terms `ts`, the new claim and its uses, from the claims `R`: is it accepted -/
def nI (P : Lab.Par) (ts : List Lab.MT) (new : Lab.Cl) (us : List (Lab.Use × Nat)) (R : List Lab.Cl)
    : Bool :=
  (Lab.runClaims P (.st 0 0 0 0 (nS ts) .nil .nil) [.st new us] R).isSome
/-- one change of the layout -/
def nL (m : Mv) (t : Lab.Tag) (c : Lab.Cl) : Bool :=
    (Lab.runClaims nP (.rel 0 m .nil) [t] [c]).isSome
/-- the claim of the first register, and the one after the scalar product -/
def nA : Lab.Cl := .fld 0 [(0, 1)] none .one
def nB : Lab.Cl := .fld 1 [] none .one
/-- the terms of the scalar product, and the records without it -/
def nM : List Lab.MT := [⟨1, 1, 1, 1, 0, 0⟩, ⟨2, 1, 1, 1, 1, 0⟩, ⟨-1, 1, 1, 1, 8, 0⟩]
def nC : List Lab.MT := [⟨1, 1, 0, 0, 0, 0⟩]
def nU : List (Lab.Use × Nat) := [(.mul 1, 0), (.cop 0, 0)]

/-- right: the whole way from the scalar product to the inverse labels of the lines -/
def nProg (ts : List Lab.MT) : LP :=
  .rel 0 (Lab.mvF [(0, 1)] 0 .one) (.st 0 0 0 0 (nS ts) .nil (.rel 0 Lab.mvC (.st 0 0 0 0
    (nS [⟨64, 127, 0, 0, 0, 0⟩, ⟨32, 127, 1, 1, 0, 0⟩, ⟨16, 127, 2, 2, 0, 0⟩, ⟨8, 127, 3, 3, 0, 0⟩,
        ⟨4, 127, 4, 4, 0, 0⟩,
      ⟨2, 127, 5, 5, 0, 0⟩, ⟨1, 127, 6, 6, 0, 0⟩]) .nil
          (.rel 0 Lab.mv5 (.st 0 0 0 0 (nS [⟨1, 0, 0, 0, 33, 0⟩]) .nil .nil)))))
def nTags : List Lab.Tag := [.lay, .st nB nU, .layC, .st (.lab .one) [(.wei, 0)], .lay5,
    .st .fin [(.fin, 0)]]
theorem note_right : ((Lab.runClaims nP (nProg (nM ++ nC)) nTags [.start [(0, 1)] .one]).map
    fun R =>
    (R.head?, R.tail.all Lab.spent)) = some (some .fin, true) := by decide +kernel
/-- the same without the records that do not have the scalar product: they are left over -/
theorem note_left : ((Lab.runClaims nP (nProg nM) (nTags.set 1 (.st nB [(.mul 1, 0)]))
    [.start [(0, 1)] .one]).map fun R =>
    R.tail.all Lab.spent) = some false := by decide +kernel
/-- more notes than steps, fewer notes than steps, notes in another order -/
theorem note_more : Lab.runClaims nP (nProg (nM ++ nC)) (nTags ++ [.lay]) [.start [(0, 1)] .one] =
    none := by decide +kernel
theorem note_less : Lab.runClaims nP (nProg (nM ++ nC)) nTags.dropLast [.start [(0, 1)] .one] =
    none := by decide +kernel
theorem note_order : Lab.runClaims nP (nProg (nM ++ nC)) (nTags.set 0 .layC) [.start [(0, 1)] .one]
    = none := by decide +kernel

/-- the step with the scalar product; then one wrong number in it -/
theorem mul_right : nI nP (nM ++ nC) nB nU [nA] = true := by decide +kernel
theorem mul_sign : nI nP ([⟨1, 1, 1, 1, 0, 0⟩, ⟨2, 1, 1, 1, 1, 0⟩, ⟨1, 1, 1, 1, 8, 0⟩] ++ nC) nB nU
    [nA] = false := by decide +kernel
theorem mul_factor : nI nP ([⟨1, 1, 1, 1, 0, 0⟩, ⟨1, 1, 1, 1, 1, 0⟩, ⟨-1, 1, 1, 1, 8, 0⟩] ++ nC) nB
    nU [nA] = false := by decide +kernel
theorem mul_const : nI nP (nM.tail ++ nC) nB nU [nA] = false := by decide +kernel
theorem mul_label : nI nP ([⟨1, 1, 1, 1, 0, 0⟩, ⟨2, 1, 1, 1, 1, 0⟩, ⟨-1, 1, 1, 1, 64, 0⟩] ++ nC) nB
    nU [nA] = false := by decide +kernel
theorem mul_stay : nI nP ([⟨1, 1, 1, 0, 0, 0⟩, ⟨2, 1, 1, 0, 1, 0⟩, ⟨-1, 1, 1, 0, 8, 0⟩] ++ nC) nB nU
    [nA] = false := by decide +kernel
theorem mul_mask : nI nP ([⟨1, 0, 0, 1, 0, 0⟩, ⟨2, 0, 0, 1, 1, 0⟩, ⟨-1, 0, 0, 1, 8, 0⟩] ++ nC) nB nU
    [nA] = false := by decide +kernel
theorem mul_twice : nI nP (nM ++ nM ++ nC) nB nU [nA] = false := by decide +kernel
/-- the terms name another register than the use; the register is missing -/
theorem mul_reg : nI nP (nM ++ [⟨1, 1, 0, 0, 0, 1⟩]) nB nU [nA, nA] = false := by decide +kernel
theorem mul_none : nI nP (nM ++ nC) nB nU [] = false := by decide +kernel
/-- a term with another instruction, and a factor above 31 bits -/
theorem mul_ins : (Lab.runClaims nP (.st 0 0 0 0 (.cons 1 0 .one 0 .nil) .nil .nil)
    [.st nB [(.all, 0)]] [nB]).isSome = false := by
  decide +kernel
theorem mul_big : nI nP [⟨2 ^ 31, 0, 0, 0, 0, 0⟩] nB [(.all, 0)] [nB] = false := by decide +kernel
/-- a digit that is used twice, a digit that the width does not have, the digit zero as a scalar
product -/
theorem dig_right : nI nP (nM ++ nC) nB nU [.fld 0 [(0, 1)] (some [0, 1]) .one] = true := by
  decide +kernel
theorem dig_twice : nI nP (nC ++ nC) nB [(.cop 0, 0), (.cop 0, 0)] [nA] = false := by decide +kernel
theorem dig_twice' : nI nP (nM ++ nM) nB [(.mul 1, 0), (.mul 1, 0)] [nA] = false := by
  decide +kernel
theorem dig_gone : nI nP (nM ++ nC) nB nU [.fld 0 [(0, 1)] (some [1]) .one] = false := by
  decide +kernel
theorem dig_wide : nI nP [⟨1, 1, 2, 0, 0, 0⟩] (.fld 0 [(0, 1)] (some [2]) .one) [(.cop 2, 0)] [nA] =
    false := by decide +kernel
theorem dig_zero : nI nP [⟨1, 1, 0, 1, 0, 0⟩, ⟨2, 1, 0, 1, 1, 0⟩, ⟨-1, 1, 0, 1, 8, 0⟩] nB
    [(.mul 0, 0)] [nA] = false := by
  decide +kernel
/-- a wrong claim of the new register: the scalar product is still there, the field begins at
another bit -/
theorem claim_right : nI nP [⟨1, 0, 0, 0, 0, 0⟩] nA [(.all, 0)] [nA] = true := by decide +kernel
theorem claim_field : nI nP (nM ++ nC) nA nU [nA] = false := by decide +kernel
theorem claim_bit : nI nP (nM ++ nC) (.fld 0 [] none .one) nU [nA] = false := by decide +kernel
theorem claim_tail : nI nP (nM ++ nC) (.fld 1 [] none (.vec 2)) nU [nA] = false := by decide +kernel
theorem claim_all : nI nP [⟨1, 0, 0, 0, 0, 0⟩] nB [(.all, 0)] [nA] = false := by decide +kernel
theorem claim_dead : nI nP [⟨1, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0⟩] nA [(.all, 0), (.all, 0)] [nA] =
    false := by decide +kernel

/-- the contraction with a component of the transfer: here `G 1 0` and all others are zero, only `G
0 1` has labels -/
def nT : List Lab.MT := [⟨1, 7, 2, 2, 0, 0⟩, ⟨2, 7, 2, 2, 1, 0⟩, ⟨-1, 7, 2, 2, 8, 0⟩]
theorem con_right : nI nP nT (.fld 0 [] none (.vec 0)) [(.con 0, 0)] [.fld 0 [] none (.opn [0, 2])]
    = true := by decide +kernel
theorem con_comp : nI nP nT (.fld 0 [] none (.vec 2)) [(.con 0, 0)] [.fld 0 [] none (.opn [0, 2])] =
    false := by decide +kernel
theorem con_index : nI nP [⟨1, 7, 1, 1, 0, 0⟩, ⟨2, 7, 1, 1, 1, 0⟩, ⟨-1, 7, 1, 1, 8, 0⟩]
    (.fld 0 [] none (.vec 0)) [(.con 0, 0)]
    [.fld 0 [] none (.opn [0, 2])] = false := by decide +kernel
theorem con_gone : nI nP nT (.fld 0 [] none (.vec 0)) [(.con 0, 0)] [.fld 0 [] none (.opn [2])] =
    false := by decide +kernel
theorem con_twice : nI nP (nT ++ nT) (.fld 0 [] none (.vec 0)) [(.con 0, 0), (.con 0, 0)]
    [.fld 0 [] none (.opn [0, 2])] = false := by
  decide +kernel
theorem con_early : nI nP nT (.fld 0 [] none (.vec 0)) [(.con 0, 0)]
    [.fld 0 [(0, 1)] none (.opn [0, 2])] = false := by decide +kernel
theorem con_six : nI nP [] (.fld 0 [] none (.vec 5)) [(.con 5, 0)] [.fld 0 [] none (.opn [5])] =
    false := by decide +kernel
/-- a label above 14 has no field in the key -/
theorem label_high : nI nQ [⟨1, 1, 1, 1, 8 ^ 14, 0⟩] nB [(.mul 1, 0)] [nA] = false := by
  decide +kernel
/-- the contraction in the scalar products is for the component 0 only, and the new register must be
empty at the end -/
def nZ : List Lab.MT := [⟨1, 15 * 2 ^ 15, 2 ^ 15, 2 ^ 15, 0, 0⟩,
    ⟨1, 15 * 2 ^ 15, 2 * 2 ^ 15, 2 * 2 ^ 15, 1, 0⟩,
  ⟨1, 15 * 2 ^ 15, 3 * 2 ^ 15, 3 * 2 ^ 15, 8, 0⟩, ⟨1, 15 * 2 ^ 15, 4 * 2 ^ 15, 4 * 2 ^ 15, 64, 0⟩,
  ⟨1, 15 * 2 ^ 15, 5 * 2 ^ 15, 5 * 2 ^ 15, 512, 0⟩]
theorem zer_right : nI nP nZ .waste [(.zer, 0)] [.start [] (.opn [0, 2])] = true := by
  decide +kernel
theorem zer_other : nI nP nZ .waste [(.zer, 0)] [.start [] (.opn [2])] = false := by decide +kernel
theorem zer_dead : nI nP nZ .dead [(.zer, 0)] [.start [] (.opn [0, 2])] = false := by decide +kernel
theorem zer_part : nI nP nZ.dropLast .waste [(.zer, 0)] [.start [] (.opn [0, 2])] = false := by
  decide +kernel
theorem waste_left : Lab.spent .waste = false := by decide +kernel

/-- the weights of the halves -/
theorem wei_wrong : nI nP ((List.range 7).map fun d => ⟨(2 ^ d : Nat), 127, d, d, 0, 0⟩) (.lab .one)
    [(.wei, 0)] [.cnt .one] = false := by
  decide +kernel
theorem wei_part : nI nP ((List.range 6).map fun d => ⟨(2 ^ (6 - d) : Nat), 127, d, d, 0, 0⟩)
    (.lab .one) [(.wei, 0)] [.cnt .one] = false := by
  decide +kernel
/-- the inverse labels of the lines -/
theorem fin_right : nI nP [⟨12, 0, 0, 0, 32, 0⟩, ⟨-4, 0, 0, 0, 1, 0⟩] .fin [(.fin, 0)]
    [.five (.vec 2)] = true := by decide +kernel
theorem fin_sign : nI nP [⟨12, 0, 0, 0, 32, 0⟩, ⟨4, 0, 0, 0, 1, 0⟩] .fin [(.fin, 0)]
    [.five (.vec 2)] = false := by decide +kernel
theorem fin_four : nI nP [⟨3, 0, 0, 0, 32, 0⟩, ⟨-1, 0, 0, 0, 1, 0⟩] .fin [(.fin, 0)]
    [.five (.vec 2)] = false := by decide +kernel
theorem fin_swap : nI nP [⟨12, 0, 0, 0, 1, 0⟩, ⟨-4, 0, 0, 0, 32, 0⟩] .fin [(.fin, 0)]
    [.five (.vec 2)] = false := by decide +kernel
/-- a label of the transfer that is not among the labels of the lines; a label of a line twice; a
label above 13 -/
theorem fin_other : nI { nP with ls := [0] } [⟨12, 0, 0, 0, 0, 0⟩, ⟨-4, 0, 0, 0, 1, 0⟩] .fin
    [(.fin, 0)] [.five (.vec 2)] = false := by
  decide +kernel
theorem fin_double : nI { nP with ls := [0, 0] } [⟨1, 0, 0, 0, 2, 0⟩] .fin [(.fin, 0)] [.five .one]
    = false := by decide +kernel
theorem fin_high : nI { nP with ls := [14] } [⟨1, 0, 0, 0, 2 ^ 73, 0⟩] .fin [(.fin, 0)] [.five .one]
    = false := by decide +kernel
/-- the inverse labels before the last change of the layout -/
theorem fin_early : nI nP [⟨1, 0, 0, 0, 33, 0⟩] .fin [(.fin, 0)] [.lab .one] = false := by
  decide +kernel

/-- the changes of the layout: the field of another scalar product, another place, a scalar product
twice, four bits -/
theorem lay_one : nL (.up 1 43 .nil) .lay (.start [(0, 1)] .one) = true := by decide +kernel
theorem lay_field : nL (.up 8 40 .nil) .lay (.start [(0, 1)] .one) = false := by decide +kernel
theorem lay_place : nL (.up 1 44 .nil) .lay (.start [(0, 1)] .one) = false := by decide +kernel
theorem lay_lost : nL .nil .lay (.start [(0, 1)] .one) = false := by decide +kernel
theorem lay_double : nL (Lab.mvF [(0, 1), (0, 1)] 0 .one) .lay (.start [(0, 1), (0, 1)] .one) =
    false := by decide +kernel
theorem lay_four : nL (Lab.mvF [(0, 4)] 0 .one) .lay (.start [(0, 4)] .one) = false := by
  decide +kernel
theorem lay_late : nL (Lab.mvF [(14, 1)] 0 .one) .lay (.start [(14, 1)] .one) = false := by
  decide +kernel
/-- the last changes: not with an open index, not with a scalar product, not one in place of the
other -/
theorem lay_cnt : nL Lab.mvC .layC nB = true := by decide +kernel
theorem lay_cnt_open : nL Lab.mvC .layC (.fld 1 [] none (.opn [2])) = false := by decide +kernel
theorem lay_cnt_field : nL Lab.mvC .layC nA = false := by decide +kernel
theorem lay_five : nL Lab.mv5 .lay5 (.lab .one) = true := by decide +kernel
theorem lay_five_open : nL Lab.mv5 .lay5 (.lab (.opn [2])) = false := by decide +kernel
theorem lay_five_early : nL Lab.mv5 .lay5 (.cnt .one) = false := by decide +kernel
theorem lay_five_other : nL Lab.mvC .lay5 (.lab .one) = false := by decide +kernel

/-- the bits that must be zero: a width above 3, a scalar product twice, a scalar product that would
hide a bit of the code. The number 14 only hides the guard bit, which every stored register has
free; the change of the layout refuses it (`lay_late`). -/
theorem bad_right : Lab.okBad [(0, 1), (3, 2)] (.opn [0]) = true := by decide +kernel
theorem bad_four : Lab.okBad [(0, 4)] .one = false := by decide +kernel
theorem bad_twice : Lab.okBad [(0, 1), (0, 1)] .one = false := by decide +kernel
theorem bad_code : Lab.okBad [(20, 1)] .one = false := by decide +kernel
/-- a stored register with the scalar product 1, an exponent above its width, an open index, or
lanes above `N` -/
theorem clean_right : clean 64 (Lab.bad [(0, 1)] .one) (.cons 0 1 (r 1 5) .nil) = true := by
  decide +kernel
theorem clean_other : clean 64 (Lab.bad [(0, 1)] .one) (.cons 0 1 (r 8 5) .nil) = false := by
  decide +kernel
theorem clean_wide : clean 64 (Lab.bad [(0, 1)] .one) (.cons 0 1 (r 2 5) .nil) = false := by
  decide +kernel
theorem clean_second : clean 64 (Lab.bad [(0, 1)] .one) (.cons 0 2 (two (r 1 5) (r 8 5)) .nil) =
    false := by decide +kernel
theorem clean_block : clean 64 (Lab.bad [(0, 1)] .one) (.cons 0 1 (r 1 5) (.cons 0 1 (r 8 5) .nil))
    = false := by decide +kernel
theorem clean_blade : clean 64 (Lab.bad [(0, 1)] .one) (.cons 1 1 (r 1 5) .nil) = false := by
  decide +kernel
theorem clean_index : clean 64 (Lab.bad [(0, 1)] .one) (.cons (2 ^ 15) 1 (r 1 5) .nil) = false := by
  decide +kernel
theorem clean_open : clean 64 (Lab.bad [(0, 1)] (.opn [0])) (.cons (2 ^ 15) 1 (r 1 5) .nil) =
    true := by decide +kernel
theorem clean_lanes : clean 1 (Lab.bad [(0, 1)] .one) (.cons 0 2 (two (r 1 5) (r 8 5)) .nil) =
    false := by decide +kernel

/-! Right and wrong runs of the notes through the parts, and wrong ends. The word has the claims
`eY` and `eX` for its two registers; the program and its notes are made from commands, which name
the registers by their claims. -/

/-- the claims of the closed register and of the register with the open index -/
def eY : Lab.Cl := .start [(0, 1)] .one
def eX : Lab.Cl := .start [] (.opn PackedSound.five)
/-- a command: a change of the layout of a register, or a step -/
inductive EC | lay (c : Lab.Cl) | cnt (c : Lab.Cl) | five (c : Lab.Cl) | st (new : Lab.Cl)
    (us : List (Lab.Use × Lab.Cl))
  | last (is : List Nat)
def eAt (R : List Lab.Cl) (c : Lab.Cl) : Nat := R.findIdx fun x => x = c
/-- the program, the notes and the claims at the end -/
def eMake (P : Lab.Par) : List EC → List Lab.Cl → LP × List Lab.Tag × List Lab.Cl
  | [], R => (.nil, [], R)
  | x :: l, R =>
    let y : (LP → LP) × Lab.Tag := match x with
      | .lay c => ((.rel (eAt R c) (match c with | .start F t => Lab.mvF F 0 t | _ => .nil) ·),
            .lay)
      | .cnt c => ((.rel (eAt R c) Lab.mvC ·), .layC)
      | .five c => ((.rel (eAt R c) Lab.mv5 ·), .lay5)
      | .st new us =>
        let u := us.map fun a => (a.1, eAt R a.2)
        ((.st 0 0 0 0 (nS (match Lab.uses P new u R with | some a => a.1 | none => [])) .nil ·),
            .st new u)
      | .last is =>
        let u := is.map fun i => (Lab.Use.fin, i)
        ((.st 0 0 0 0 (nS (match Lab.uses P .fin u R with | some a => a.1 | none => [])) .nil ·),
            .st .fin u)
    let z := eMake P l (match Lab.runClaims P (y.1 .nil) [y.2] R with | some a => a | none => [])
    (y.1 z.1, y.2 :: z.2.1, z.2.2)
/-- the open index after the first change of the layout, with the components `Q` -/
def eO (Q : List Nat) : Lab.Cl := .fld 0 [] none (.opn Q)
/-- from the exponents of the labels to the last layout -/
def eLab (p : Nat) (t : Lab.Tail) : List EC :=
    [.cnt (.fld p [] none t), .st (.lab t) [(.wei, .cnt t)], .five (.lab t)]
/-- all steps but the last one -/
def eCmds : List EC := [.lay eY, .st nB [(.mul 1, nA), (.cop 0, nA)]] ++ eLab 1 .one ++
  [.lay eX, .st .waste [(.zer, .start [] (.opn [0]))], .st (.fld 0 [] none (.vec 1))
      [(.con 1, eO [1, 2, 3, 4])]] ++ eLab 0 (.vec 1) ++
  [.st (.fld 0 [] none (.vec 2)) [(.con 2, eO [2, 3, 4])]] ++ eLab 0 (.vec 2) ++
  [.st (.fld 0 [] none (.vec 3)) [(.con 3, eO [3, 4])]] ++ eLab 0 (.vec 3) ++
  [.st (.fld 0 [] none (.vec 4)) [(.con 4, eO [4])]] ++ eLab 0 (.vec 4)
def eFin (ts : List Lab.Tail) : EC := .st .fin (ts.map fun t => (.fin, .five t))
def eAll : List Lab.Tail := [.one, .vec 1, .vec 2, .vec 3, .vec 4]
/-- the part with these commands: it starts with the registers 1 and 2 and ends with 3 and, for the
claim `waste`, 4 -/
def ePart (cs : List EC) : PackedSound.LabPart :=
  let z := eMake nP cs [eY, eX]
  ⟨⟨64, z.1, [1, 2], (0, 3), [(eAt z.2.2 .waste, 4)]⟩, [eY, eX], z.2.1⟩
def eP : PackedSound.LabPart := ePart (eCmds ++ [eFin eAll])
/-- the table: the register 4 is `w` -/
def eT (w : Blk) : PackedSound.Table := [(1, 0, .cons 0 1 1 .nil), (5, 0, .cons 0 1 (r 1 5) .nil),
    (5, 0, .cons (2 ^ 15) 1 (r 0 5) .nil),
  (9, 0, .cons 0 1 (r 33 5) .nil), (1, 0, w)]
def eTest (qs : List PackedSound.LabPart) (i j e : Nat) : Bool := PackedSound.okLab nP (eT .nil)
    [(0, 1)] [] qs i j e

/-- right: from the two registers of the word to the labels -/
theorem end_right : eTest [eP] 1 2 3 = true := by decide +kernel
/-- another register at the end, the two first registers exchanged, no part at all, the part twice
-/
theorem end_other : eTest [eP] 1 2 4 = false := by decide +kernel
theorem end_none : eTest [eP] 1 2 5 = false := by decide +kernel
theorem end_swap : eTest [eP] 2 1 3 = false := by decide +kernel
theorem end_empty : eTest [] 1 2 3 = false := by decide +kernel
theorem end_same : eTest [] 1 2 1 = false := by decide +kernel
theorem end_twice : eTest [eP, eP] 1 2 3 = false := by decide +kernel
/-- records in the register that has to be empty -/
theorem end_waste : PackedSound.okLab nP (eT (.cons 0 1 (r 0 5) .nil)) [(0, 1)] [] [eP] 1 2 3 =
    false := by decide +kernel
/-- the register that has to be empty is not named at the end -/
theorem end_hide : eTest [{ eP with part := { eP.part with ends := [] } }] 1 2 3 = false := by
  decide +kernel
/-- the place at the end is another register, or there is none -/
theorem end_place : eTest [{ eP with part := { eP.part with first := (1, 3) } }] 1 2 3 = false := by
  decide +kernel
theorem end_beyond : eTest [{ eP with part := { eP.part with first := (1000, 3) } }] 1 2 3 =
    false := by decide +kernel
/-- a tail is left out of the last sum, or it comes twice -/
theorem end_less : eTest [ePart (eCmds ++ [eFin [.one, .vec 1, .vec 3, .vec 4]])] 1 2 3 = false :=
    by decide +kernel
theorem end_more : eTest [ePart (eCmds ++ [eFin (.vec 2 :: eAll)])] 1 2 3 = false := by
  decide +kernel
/-- the part starts with other registers than its claims say, or with fewer -/
theorem part_start : eTest [{ eP with part := { eP.part with start := [2, 1] } }] 1 2 3 = false :=
    by decide +kernel
theorem part_same : eTest [{ eP with part := { eP.part with start := [1, 1] } }] 1 2 3 = false := by
  decide +kernel
theorem part_few : eTest [{ eP with part := { eP.part with start := [1] } }] 1 2 3 = false := by
  decide +kernel
/-- patterns with more lanes than a key can count -/
theorem part_lanes : eTest [{ eP with part := { eP.part with N := 2 ^ 79 + 1 } }] 1 2 3 = false :=
    by decide +kernel
/-- another width in the claim of the first register, or no claim about its bits -/
theorem word_width : PackedSound.okLab nP (eT .nil) [(0, 2)] [] [eP] 1 2 3 = false := by
  decide +kernel
theorem word_bits : PackedSound.okLab nP (eT .nil) [(0, 4)] [] [eP] 1 2 3 = false := by
  decide +kernel

/-- pieces of a claim: a digit, a component of the transfer; each of them once and only if it is
there -/
def eD (J : List Nat) : Lab.Cl := .fld 0 [(0, 1)] (some J) .one
theorem take_right : PackedSound.takes [1, 1] [eD [1], eD [0]] [(1, nA)] = some [(1, .dead)] := by
  decide +kernel
theorem take_digit : PackedSound.takes [1, 1] [eD [1], eD [1]] [(1, nA)] = none := by decide +kernel
theorem take_wide : PackedSound.takes [1] [eD [2]] [(1, nA)] = none := by decide +kernel
theorem take_all : PackedSound.takes [1, 1] [nA, nA] [(1, nA)] = none := by decide +kernel
theorem take_after : PackedSound.takes [1, 1] [eD [1], nA] [(1, nA)] = none := by decide +kernel
theorem take_comp : PackedSound.takes [1, 1] [eO [1, 2], eO [2]] [(1, eO [1, 2, 3])] = none := by
  decide +kernel
theorem take_comp' : PackedSound.takes [1] [eO [4]] [(1, eO [1, 2, 3])] = none := by decide +kernel
theorem take_field : PackedSound.takes [1] [.fld 1 [(0, 1)] (some [1]) .one] [(1, nA)] = none := by
  decide +kernel
theorem take_tail : PackedSound.takes [1] [.fld 0 [(0, 1)] (some [1]) (.vec 0)] [(1, nA)] = none :=
    by decide +kernel
theorem take_reg : PackedSound.takes [2] [nA] [(1, nA)] = none := by decide +kernel
theorem take_more : PackedSound.takes [1, 1] [nA] [(1, nA)] = none := by decide +kernel
/-- at the end of a part no claim may be left that has a value -/
theorem gather_right : PackedSound.gather [(0, 3)] [nA, .dead] = some [(3, nA)] := by decide +kernel
theorem gather_left : PackedSound.gather [(0, 3)] [nA, nB] = none := by decide +kernel
theorem gather_waste : PackedSound.gather [(0, 3)] [nA, .waste] = none := by decide +kernel
theorem gather_twice : PackedSound.gather [(0, 3), (0, 4)] [nA] = some [(3, nA), (4, .dead)] := by
  decide +kernel
/-- the end of the book: two registers with labels, or something else is left -/
theorem book_two : PackedSound.okEnd (eT .nil) 3 [(3, .fin), (3, .fin)] = false := by decide +kernel
theorem book_left : PackedSound.okEnd (eT .nil) 3 [(3, .fin), (4, nA)] = false := by decide +kernel
theorem book_five : PackedSound.okEnd (eT .nil) 3 [(3, .five .one)] = false := by decide +kernel

/-- the scalar products: symmetric, the square of the external momentum is 1, at most five
generators -/
def eG : List (List (List (Nat × Int))) := [[[(0, 1)], [(1, 1)]], [[(1, 1)], [(2, -2)]]]
theorem gram_right : PackedSound.okGram eG = true := by decide +kernel
theorem gram_symm : PackedSound.okGram [[[(0, 1)], [(1, 1)]], [[(1, 2)], [(2, -2)]]] = false := by
  decide +kernel
theorem gram_one : PackedSound.okGram [[[(0, 2)], [(1, 1)]], [[(1, 1)], [(2, -2)]]] = false := by
  decide +kernel
theorem gram_six : PackedSound.okGram (eG ++ [[], [], [], [[], []]]) = false := by decide +kernel
/-- a sum that is zero, also with a number in several places -/
theorem zero_right : PackedSound.zeroL [(3, 2), (1, 1), (3, -2), (1, -1)] = true := by
  decide +kernel
theorem zero_wrong : PackedSound.zeroL [(3, 2), (1, 1), (3, -1), (1, -1)] = false := by
  decide +kernel
theorem zero_other : PackedSound.zeroL [(3, 1), (1, -1)] = false := by decide +kernel

/-! Right and wrong notes for registers without open indices. The first register has the claim `eY`,
the second one `cZ`; the last step takes the claims by their numbers. -/

def cZ : Lab.Cl := .start [] .one
/-- the steps for the first and for the second register, without the last step -/
def cOne : List EC := [.lay eY, .st nB [(.mul 1, nA), (.cop 0, nA)]] ++ eLab 1 .one
def cTwo : List EC := [.lay cZ] ++ eLab 0 .one
/-- the part with these commands, from the registers `s` with the claims `R` to the register 3 -/
def cPart (cs : List EC) (s : List Nat) (R : List Lab.Cl) : PackedSound.LabPart :=
  let z := eMake nP cs R
  ⟨⟨64, z.1, s, (0, 3), []⟩, R, z.2.1⟩
def cTest (rs : List (Nat × List (Nat × Nat))) (qs : List PackedSound.LabPart) (e : Nat) : Bool :=
    PackedSound.okLabC nP (eT .nil) rs qs e
def cP : PackedSound.LabPart := cPart (cOne ++ [.last [0]]) [1] [eY]
/-- the numbers of the claims `.five .one` before the last step -/
def cEnds : List Nat :=
  let R := (eMake nP (cOne ++ cTwo) [eY, cZ]).2.2
  (List.range R.length).filter fun i => R[i]? = some (.five .one)
def cQ (is : List Nat) : PackedSound.LabPart := cPart (cOne ++ cTwo ++ [.last is]) [1, 2] [eY, cZ]

/-- right: one register, and two registers with one sum at the end -/
theorem closed_right : cTest [(1, [(0, 1)])] [cP] 3 = true := by decide +kernel
theorem closed_ends : cEnds.length = 2 := by decide +kernel
theorem closed_both : cTest [(1, [(0, 1)]), (2, [])] [cQ cEnds] 3 = true := by decide +kernel
/-- one of the two registers is left out of the last sum, or it comes twice -/
theorem closed_first : cTest [(1, [(0, 1)]), (2, [])] [cQ (cEnds.take 1)] 3 = false := by
  decide +kernel
theorem closed_second : cTest [(1, [(0, 1)]), (2, [])] [cQ (cEnds.drop 1)] 3 = false := by
  decide +kernel
theorem closed_double : cTest [(1, [(0, 1)]), (2, [])] [cQ (cEnds ++ cEnds.take 1)] 3 = false := by
  decide +kernel
/-- the notes speak about fewer registers than the word has, or about more -/
theorem closed_more : cTest [(1, [(0, 1)]), (2, [])] [cP] 3 = false := by decide +kernel
theorem closed_same : cTest [(1, [(0, 1)]), (1, [(0, 1)])] [cP] 3 = false := by decide +kernel
theorem closed_less : cTest [(1, [(0, 1)])] [cQ cEnds] 3 = false := by decide +kernel
theorem closed_nothing : cTest [] [cP] 3 = false := by decide +kernel
/-- another register, another width, no claim about the bits, an open index, another end, no part -/
theorem closed_reg : cTest [(2, [(0, 1)])] [cP] 3 = false := by decide +kernel
theorem closed_width : cTest [(1, [(0, 2)])] [cP] 3 = false := by decide +kernel
theorem closed_bits : cTest [(1, [(0, 4)])] [cP] 3 = false := by decide +kernel
theorem closed_open : cTest [(1, [(0, 1)])] [cPart (cOne ++ [.last [0]]) [1]
    [.start [(0, 1)] (.opn PackedSound.five)]] 3 = false := by
  decide +kernel
theorem closed_end : cTest [(1, [(0, 1)])] [cP] 4 = false := by decide +kernel
theorem closed_empty : cTest [(1, [(0, 1)])] [] 3 = false := by decide +kernel
theorem closed_twice : cTest [(1, [(0, 1)])] [cP, cP] 3 = false := by decide +kernel

/-! The rows of a stored target. A row has 14 fields of 4 bits, the exponent of a label plus 6; from
the bit 72 on it has seven coefficients of 24 bits, each plus `2 ^ 23`. `tR` makes a row, `tL` its
lane. -/

/-- the row with the exponents `e`, plus 6, and the coefficients `c`, plus `2 ^ 23` -/
def tR (e c : List Nat) : Nat := e.foldr (fun x s => x + 16 * s) 0 + 2 ^ 72 *
    c.foldr (fun x s => x + 2 ^ 24 * s) 0
/-- the coefficients `c`, and zeros behind them -/
def tC (c : List Int) : List Nat := (List.range 7).map fun i => (c.getD i 0 + 2 ^ 23).toNat
/-- the lane of a record with fields of 5 bits `k` and the value `v` -/
def tK (k : List Nat) (v : Int) : Nat :=
  ((List.range 14).foldr (fun i s => k.getD i 0 * 2 ^ Lab.pos i + s) 0) * 2 ^ V +
      (v % (2 ^ V : Nat)).toNat
/-- the exponents 0 of all labels, and the exponents -6 to 7 -/
def tZ : List Nat := List.replicate 14 6
def tA : List Nat := List.range 14
noncomputable def tL (r : Nat) : Nat := rowLanes 0 .nil [r]
/-- right: the field of a key is 9 minus the exponent, the value is the polynomial in `d - 4` with
digits of 31 bits -/
theorem row_right : tL (tR tZ (tC [5])) = tK (List.replicate 14 9) 5 := by decide +kernel
theorem row_fields : tL (tR tA (tC [5])) = tK ((List.range 14).map (15 - ·)) 5 := by decide +kernel
theorem row_sign : tL (tR tZ (tC [-5])) = tK (List.replicate 14 9) (-5) := by decide +kernel
theorem row_poly : tL (tR tZ (tC [3, -7, 0, 2, 0, 0, -1])) =
    tK (List.replicate 14 9) (3 - 7 * 2 ^ 31 + 2 * 2 ^ 93 - 2 ^ 186) := by decide +kernel
/-- right: the largest and the smallest coefficient -/
theorem row_large : tL (tR tZ (tC [2 ^ 23 - 1])) = tK (List.replicate 14 9) (2 ^ 23 - 1) := by
  decide +kernel
theorem row_small : tL (tR tZ (tC [-2 ^ 23, -2 ^ 23])) = tK (List.replicate 14 9)
    (-2 ^ 23 - 2 ^ 54) := by decide +kernel
/-- right: host and mark of a row do not count, a row 0 gives the lane 0 -/
theorem row_mark : tL (tR tZ (tC [5]) + 2 ^ 56 * 77) = tL (tR tZ (tC [5])) := by decide +kernel
theorem row_zero : tL 0 = 0 := by decide +kernel
/-- wrong: another exponent, two labels exchanged, another sign, another power of `d - 4` -/
theorem row_other : Nat.beq (tL (tR (tZ.set 3 7) (tC [5]))) (tK (List.replicate 14 9) 5) = false :=
    by decide +kernel
theorem row_swap : Nat.beq (tL (tR (tA.set 0 1 |>.set 1 0) (tC [5]))) (tL (tR tA (tC [5]))) =
    false := by decide +kernel
theorem row_minus : Nat.beq (tL (tR tZ (tC [5]))) (tL (tR tZ (tC [-5]))) = false := by
  decide +kernel
theorem row_power : Nat.beq (tL (tR tZ (tC [5]))) (tL (tR tZ (tC [0, 5]))) = false := by
  decide +kernel

def t5 : NL := .cons 4 (.cons 3 (.cons 2 (.cons 1 (.cons 0 .nil))))
def t6 : NL := .cons 5 t5
/-- right: rows in two numbers of the list, with rows 0 between them, keep their places -/
theorem rows_place : rowLanes 6 t6 [tR tZ (tC [5]) + tR tA (tC [7]) * 2 ^ 512, tR tA (tC [1]) *
    2 ^ 256] =
    tL (tR tZ (tC [5])) + tL (tR tA (tC [7])) * 2 ^ (2 * w) + tL (tR tA (tC [1])) * 2 ^ (33 * w) :=
        by decide +kernel
theorem rows_right : okRows 6 34 t6 [tR tZ (tC [5]), tR tA (tC [1]) * 2 ^ 256] = true := by
  decide +kernel
/-- one row too few; too few lanes for the numbers of the list; more rows than lanes -/
theorem rows_few : okRows 6 33 t6 [tR tZ (tC [5]), tR tA (tC [1]) * 2 ^ 256] = false := by
  decide +kernel
theorem rows_lanes : okRows 5 32 t5 [tR tZ (tC [5]), tR tA (tC [1]) * 2 ^ 256] = false := by
  decide +kernel
theorem rows_zeros : okRows 5 1 t5 [5, 0] = false := by decide +kernel
theorem rows_more : okRows 5 33 t5 [5] = false := by decide +kernel
/-- wrong exponents for the spreading: one twice, the last one missing, one too many, none -/
theorem down_right : okRows 5 1 t5 [5] = true := by decide +kernel
theorem down_twice : okRows 5 1 (.cons 4 (.cons 3 (.cons 1 (.cons 1 (.cons 0 .nil))))) [5] =
    false := by decide +kernel
theorem down_last : okRows 5 1 (.cons 4 (.cons 3 (.cons 2 (.cons 1 .nil)))) [5] = false := by
  decide +kernel
theorem down_more : okRows 5 1 t6 [5] = false := by decide +kernel
theorem down_none : okRows 5 1 .nil [5] = false := by decide +kernel
/-- a number of the list with more than 32 rows; more lanes than the joining has rounds -/
theorem chunk_large : okRows 5 32 t5 [2 ^ 8192] = false := by decide +kernel
theorem chunk_second : okRows 6 64 t6 [5, 2 ^ 8192] = false := by decide +kernel
/-- the exponents `p - 1` to 0 -/
def tD (p : Nat) : NL := (List.range p).foldl (fun t e => .cons e t) .nil
theorem down_list : isDown (tD 29) 29 = true := by decide +kernel
theorem rows_rounds : okRows 29 1 (tD 29) [5] = false := by decide +kernel

end QED.FourLoop.LineTrace.PackedTest.Refusals
