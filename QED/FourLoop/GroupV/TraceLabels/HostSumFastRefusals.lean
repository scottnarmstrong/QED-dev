/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostSumFast
public import QED.FourLoop.LineTrace.PackedHostRefusals

/-! # Right and wrong sums over a host for the fast test

The cases of `PackedHostRefusals` once more, now for `okHostFast`: the same ones are accepted and
the same ones are refused. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound.HostRefusals
open PackedTest

/-- The fast test for one part. -/
def fast (s : PackedTest.Sum) (gs : Sources) : Bool := okHostFast [1, 2, 3] [part s] 4 gs

theorem fast_sum_right : fast right sources = true := by decide +kernel
/-- Right: a polynomial with more zeros, and two terms of the same register and shift. -/
theorem fast_sum_zeros :
    fast right [(1, [(1, [2, 0, 0, 0])]), (2, [(0, [1])]), (3, [(0, [-5])])] = true := by
  decide +kernel
theorem fast_sum_split : fast (term 1 0 1 0 right)
    [(1, [(1, [3])]), (2, [(0, [1])]), (3, [(0, [-5])])] = true := by decide +kernel
/-- Right: the factor is `7 + 3 (d - 4)`. -/
theorem fast_sum_linear : fast (term (7 + 3 * 2 ^ 31) 0 0 1 .nil) [(2, [(0, [7, 3])])] = true := by
  decide +kernel

/-- A wrong factor, sign, power of `d - 4`, shift or register. -/
theorem fast_sum_factor : fast right [(1, [(1, [3])]), (2, [(0, [1])]), (3, [(0, [-5])])] =
    false := by decide +kernel
theorem fast_sum_sign : fast right [(1, [(1, [2])]), (2, [(0, [1])]), (3, [(0, [5])])] = false := by
  decide +kernel
theorem fast_sum_power : fast right [(1, [(1, [0, 2])]), (2, [(0, [1])]), (3, [(0, [-5])])] =
    false := by decide +kernel
theorem fast_sum_shift : fast right [(1, [(8, [2])]), (2, [(0, [1])]), (3, [(0, [-5])])] =
    false := by decide +kernel
theorem fast_sum_other : fast right [(1, [(1, [2])]), (1, [(0, [1])]), (3, [(0, [-5])])] =
    false := by decide +kernel
/-- A source that is not in the program, or a term of the program that is not a source. -/
theorem fast_sum_more : fast right (sources ++ [(2, [(0, [1])])]) = false := by decide +kernel
theorem fast_sum_less : fast right (sources.take 2) = false := by decide +kernel
theorem fast_sum_none : fast right [] = false := by decide +kernel
theorem fast_sum_empty : fast .nil sources = false := by decide +kernel
/-- Terms with a condition on the keys, or with something taken from the head. -/
theorem fast_term_mask : fast (.cons 2 0 (.mon 7 0 0 1) 0 right) (sources ++ sources) = false := by
  decide +kernel
theorem fast_term_value : fast (.cons 1 0 (.mon 0 1 0 0) 1 .nil) [(2, [(0, [1])])] = false := by
  decide +kernel
theorem fast_term_head : fast (.cons 1 0 (.mon 0 0 1 0) 1 .nil) [(2, [(0, [1])])] = false := by
  decide +kernel
theorem fast_term_one : fast (.cons 1 0 .one 1 .nil) [(2, [(0, [1])])] = false := by decide +kernel
/-- A shift with an exponent of 16, or with a bit between the fields. -/
theorem fast_shift_high : fast (term 1 0 16 1 .nil) [(2, [(16, [1])])] = false := by decide +kernel
theorem fast_shift_between : fast (term 1 0 (2 ^ 42) 1 .nil) [(2, [(2 ^ 42, [1])])] = false := by
  decide +kernel
/-- A register that is not among the tested ones, a result that no part has, too many lanes, a
change of the layout. -/
theorem fast_reg_untested : okHostFast [1, 2] [part right] 4 sources = false := by decide +kernel
theorem fast_reg_result : okHostFast [1, 2, 3] [part right] 5 sources = false := by decide +kernel
theorem fast_part_none : okHostFast [1, 2, 3] [] 4 sources = false := by decide +kernel
theorem fast_part_lanes : okHostFast [1, 2, 3] [{ part right with N := 2 ^ 79 + 1 }] 4 sources =
    false := by decide +kernel
theorem fast_part_layout : okHostFast [1, 2, 3] [{ part right with
    prog := .rel 0 .nil (.st 0 0 0 0 right .nil .nil) }] 4 sources = false := by decide +kernel
/-- Two parts: the second one takes the result of the first one twice. -/
theorem fast_two_right : okHostFast [1, 2, 3] twoParts 5 [(1, [(0, [2])])] = true := by
  decide +kernel
theorem fast_two_once : okHostFast [1, 2, 3] twoParts 5 [(1, [(0, [1])])] = false := by
  decide +kernel

end QED.FourLoop.LineTrace.PackedSound.HostRefusals
