/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedHostSums

/-! # Right and wrong sums over a host

The example has two sources, the registers 1 and 2, and a target, the register 3. The program forms
`2 x + y - 5 t`, where `x` is the source 1 divided by the first label. Each wrong program, factor or
list of sources in this file must be refused by `okHost`. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound.HostRefusals
open PackedTest

/-- A term: the factor `p - r`, the shift of the keys, the register. -/
def term (p r s j : ℕ) (tl : PackedTest.Sum) : PackedTest.Sum := .cons p r (.mon 0 0 0 s) j tl
/-- The right sum. -/
def right : PackedTest.Sum := term 2 0 1 0 (term 1 0 0 1 (term 0 5 0 2 .nil))
/-- A part with one step; its result is the register 4. -/
def part (s : PackedTest.Sum) : Part := ⟨64, .st 0 0 0 0 s .nil .nil, [1, 2, 3], (0, 4), []⟩
/-- The sources with their factors. -/
def sources : Sources := [(1, [(1, [2])]), (2, [(0, [1])]), (3, [(0, [-5])])]
/-- The test for one part. -/
def test (s : PackedTest.Sum) (gs : Sources) : Bool := okHost [1, 2, 3] [part s] 4 gs

theorem sum_right : test right sources = true := by decide +kernel
/-- Right: a polynomial with more zeros, and two terms of the same register and shift. -/
theorem sum_zeros :
    test right [(1, [(1, [2, 0, 0, 0])]), (2, [(0, [1])]), (3, [(0, [-5])])] = true := by
  decide +kernel
theorem sum_split : test (term 1 0 1 0 right)
    [(1, [(1, [3])]), (2, [(0, [1])]), (3, [(0, [-5])])] = true := by
  decide +kernel
/-- Right: the factor is `7 + 3 (d - 4)`. -/
theorem sum_linear : test (term (7 + 3 * 2 ^ 31) 0 0 1 .nil) [(2, [(0, [7, 3])])] = true := by
  decide +kernel

/-- A wrong factor, sign, power of `d - 4`, shift or register. -/
theorem sum_factor : test right [(1, [(1, [3])]), (2, [(0, [1])]), (3, [(0, [-5])])] = false := by
  decide +kernel
theorem sum_sign : test right [(1, [(1, [2])]), (2, [(0, [1])]), (3, [(0, [5])])] = false := by
  decide +kernel
theorem sum_power : test right [(1, [(1, [0, 2])]), (2, [(0, [1])]), (3, [(0, [-5])])] = false := by
  decide +kernel
theorem sum_shift : test right [(1, [(8, [2])]), (2, [(0, [1])]), (3, [(0, [-5])])] = false := by
  decide +kernel
theorem sum_other : test right [(1, [(1, [2])]), (1, [(0, [1])]), (3, [(0, [-5])])] = false := by
  decide +kernel
/-- A source that is not in the program, or a term of the program that is not a source. -/
theorem sum_more : test right (sources ++ [(2, [(0, [1])])]) = false := by decide +kernel
theorem sum_less : test right (sources.take 2) = false := by decide +kernel
theorem sum_none : test right [] = false := by decide +kernel
theorem sum_empty : test .nil sources = false := by decide +kernel
/-- Terms with a condition on the keys, or with something taken from the head. -/
theorem term_mask : test (.cons 2 0 (.mon 7 0 0 1) 0 right) (sources ++ sources) = false := by
  decide +kernel
theorem term_value : test (.cons 1 0 (.mon 0 1 0 0) 1 .nil) [(2, [(0, [1])])] = false := by
  decide +kernel
theorem term_head : test (.cons 1 0 (.mon 0 0 1 0) 1 .nil) [(2, [(0, [1])])] = false := by
  decide +kernel
theorem term_one : test (.cons 1 0 .one 1 .nil) [(2, [(0, [1])])] = false := by decide +kernel
/-- A shift with an exponent of 16, or with a bit between the fields. -/
theorem shift_high : test (term 1 0 16 1 .nil) [(2, [(16, [1])])] = false := by decide +kernel
theorem shift_between : test (term 1 0 (2 ^ 42) 1 .nil) [(2, [(2 ^ 42, [1])])] = false := by
  decide +kernel
/-- A register that is not among the tested ones, a result that no part has, too many lanes, a
change of the layout. -/
theorem reg_untested : okHost [1, 2] [part right] 4 sources = false := by decide +kernel
theorem reg_result : okHost [1, 2, 3] [part right] 5 sources = false := by decide +kernel
theorem part_none : okHost [1, 2, 3] [] 4 sources = false := by decide +kernel
theorem part_lanes : okHost [1, 2, 3] [{ part right with N := 2 ^ 79 + 1 }] 4 sources = false := by
  decide +kernel
theorem part_layout : okHost [1, 2, 3] [{ part right with
    prog := .rel 0 .nil (.st 0 0 0 0 right .nil .nil) }] 4 sources = false := by decide +kernel
/-- Two parts: the second one takes the result of the first one twice. -/
def twoParts : List Part := [⟨64, .st 0 0 0 0 (term 1 0 0 0 .nil) .nil .nil, [1], (0, 4), []⟩,
  ⟨64, .st 0 0 0 0 (term 1 0 0 0 (term 1 0 0 0 .nil)) .nil .nil, [4], (0, 5), []⟩]
theorem two_right : okHost [1, 2, 3] twoParts 5 [(1, [(0, [2])])] = true := by decide +kernel
theorem two_once : okHost [1, 2, 3] twoParts 5 [(1, [(0, [1])])] = false := by decide +kernel

end QED.FourLoop.LineTrace.PackedSound.HostRefusals
