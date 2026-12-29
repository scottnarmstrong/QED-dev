/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.FactorRegister
public import QED.FourLoop.GroupV.TraceLabels.HostListRefusals

/-! # Right and wrong numbers for the register of a run

`okRun` compares the number of a register with the coefficients of a run. A wrong number, exponent,
coefficient or factor must be refused, and terms that do not fit into a lane as well. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound.RunRefusals
open PackedTest.Lab (pos)

/-- The digits `k` belong to the first field, the digits `c` to the next two. -/
def K : List ℕ := [2 ^ pos 0]
def J : List ℕ := [2 ^ pos 1, 2 ^ pos 2]
/-- The lane with the fields `a`, `b`, `c` and the value `v`. -/
def lane (a b c : ℕ) (v : ℤ) : ℕ :=
  (a * 2 ^ pos 0 + b * 2 ^ pos 1 + c * 2 ^ pos 2) * 2 ^ 217 + (v % 2 ^ 217).toNat
/-- Three terms: `3 - d` and `2` with the first digit 1, and `5 d ^ 2` with the first digit 0. -/
def run : Target := [(1, [(0x21, [3, -1]), (0, [2])]), (0, [(0x10, [0, 0, 5])])]
/-- The lanes one after the other, the last term first. The digit sums are 4, 1 and 1, so the
factors are `2`, `2 ^ 4` and `2 ^ 4`. -/
def number (x y z : ℕ) : ℕ := z + y * 2 ^ 296 + x * 2 ^ 592
def first : ℕ := lane 1 1 2 (2 * (-1 - 2 ^ 31))
def second : ℕ := lane 1 0 0 (2 ^ 4 * 2)
def third : ℕ := lane 0 0 1 (2 ^ 4 * 5 * (4 + 2 ^ 31) ^ 2)

theorem right : okRun 5 K J run (number first second third) = true := by decide +kernel
/-- Another number, another order, a term too few, a term twice. -/
theorem number_other : okRun 5 K J run (number first second third + 1) = false := by decide +kernel
theorem number_order : okRun 5 K J run (number second first third) = false := by decide +kernel
theorem number_less : okRun 5 K J run (number 0 second third) = false := by decide +kernel
theorem number_twice : okRun 5 K J (run ++ [(0, [(0x10, [0, 0, 5])])]) (number first second third) =
    false := by decide +kernel
/-- The sign of a term, and an exponent of it. -/
theorem lane_sign : okRun 5 K J run (number (lane 1 1 2 (2 * (1 + 2 ^ 31))) second third) =
    false := by decide +kernel
theorem lane_field : okRun 5 K J run (number (lane 1 2 1 (2 * (-1 - 2 ^ 31))) second third) =
    false := by decide +kernel
/-- Another factor for all terms, and one that is too small for the digits of the first term. -/
theorem factor_other : okRun 6 K J run (number first second third) = false := by decide +kernel
theorem factor_small : okRun 3 K J [(1, [(0x21, [0])])] (lane 1 1 2 0) = false := by decide +kernel
theorem factor_least : okRun 4 K J [(1, [(0x21, [0])])] (lane 1 1 2 0) = true := by decide +kernel
/-- The places of the digits are exchanged. -/
theorem places_other : okRun 5 K J.reverse run (number first second third) = false := by
  decide +kernel
/-- The largest coefficient, one that is too large, and one that the factor makes too large. -/
theorem size_right : okRun 0 K J [(0, [(0, [2 ^ 29])])] (lane 0 0 0 (2 ^ 29)) = true := by
  decide +kernel
theorem size_wrong : okRun 0 K J [(0, [(0, [2 ^ 29 + 1])])] (lane 0 0 0 (2 ^ 29 + 1)) = false := by
  decide +kernel
theorem size_factor : okRun 1 K J [(0, [(0, [2 ^ 29])])] (lane 0 0 0 (2 ^ 30)) = false := by
  decide +kernel
/-- Seven coefficients, and eight, which are too many also if they are 0. -/
theorem degree_right : okRun 0 K J [(0, [(0, [0, 0, 0, 0, 0, 0, 0])])] (lane 0 0 0 0) = true := by
  decide +kernel
theorem degree_wrong : okRun 0 K J [(0, [(0, [0, 0, 0, 0, 0, 0, 0, 0])])] (lane 0 0 0 0) =
    false := by decide +kernel

/-- The layout with the variables `K` in the key and `P` in the numbers. -/
def layout (K : List (ℕ × ℕ)) (P : List (ℕ × ℕ × ℕ)) : Lay :=
  { K, P, a := 0, n := 0, W := 0, N := 0 }
theorem layout_right : decide (okLay (layout [(1, 2)] [(14, 0, 0), (3, 1, 0)])) = true := by
  decide +kernel
/-- A variable twice, one behind the last field; the variables 0 and 1 would share a field. -/
theorem layout_twice : decide (okLay (layout [(1, 2)] [(3, 0, 0), (1, 1, 0)])) = false := by
  decide +kernel
theorem layout_behind : decide (okLay (layout [(1, 2)] [(15, 0, 0)])) = false := by decide +kernel
theorem layout_zero : decide (okLay (layout [(1, 2)] [(0, 0, 0)])) = false := by decide +kernel

end QED.FourLoop.LineTrace.PackedSound.RunRefusals
