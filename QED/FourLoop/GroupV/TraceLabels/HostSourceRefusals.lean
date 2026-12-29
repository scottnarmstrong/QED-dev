/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.ListText
public import QED.FourLoop.GroupV.TraceLabels.HostSources
public import QED.FourLoop.GroupV.TraceLabels.HostGroupRefusals
public import QED.FourLoop.LineTrace.PackedHostRefusals

/-! # Right and wrong stored lists of a host

`sameT` compares the computed list of a group with the stored one, `okScale` a register with the
register divided by the common divisor of its numbers. Another label, coefficient or number of
entries, and another divisor, shift or register must be refused. -/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.LineTrace.PackedSound.Groups.SourceRefusals
open Refusals (two small one)

/-! ### Merging -/

theorem merge_right : mergeL [(two 5 6, [1]), (two 7 6, [2])] [(two 6 6, [3]), (two 7 6, [0, 1])] =
    [(two 5 6, [1]), (two 6 6, [3]), (two 7 6, [2, 1])] := by decide +kernel
theorem merge_rounds : mergeAll 1 [[(two 7 6, [1])], [(two 6 6, [1])], [(two 5 6, [1])]] =
    [(two 5 6, [1]), (two 6 6, [1]), (two 7 6, [1])] := by decide +kernel
/-- The product of the three small factors, times `-1`. -/
def product : LabelList := [(two 5 6, [6]), (two 6 6, [3, 3]), (two 5 7, [-6]), (two 6 7, [-3, -3])]
/-- The list computed without merging is the same one here. -/
theorem table_right : (one (-1) (-1) [0, 1, 2]).table small = product := by decide +kernel

/-! ### The computed and the stored list -/

/-- The test for the group with one term and the coefficient `-1`. -/
def test (A : LabelList) : Bool := sameT ((one (-1) (-1) [0, 1, 2]).merged small) A
theorem list_right : test product = true := by decide +kernel
/-- Another coefficient, sign, label, order; an entry too few, too many, twice. -/
theorem list_coefficient : test (product.set 1 (two 6 6, [3, 4])) = false := by decide +kernel
theorem list_sign : test (product.set 3 (two 6 7, [3, 3])) = false := by decide +kernel
theorem list_label : test (product.set 0 (two 4 6, [6])) = false := by decide +kernel
theorem list_order : test product.reverse = false := by decide +kernel
theorem list_first : test product.tail = false := by decide +kernel
theorem list_last : test product.dropLast = false := by decide +kernel
theorem list_more : test (product ++ [(two 8 6, [1])]) = false := by decide +kernel
theorem list_twice : test (product ++ [(two 6 7, [-3, -3])]) = false := by decide +kernel
theorem list_none : test [] = false := by decide +kernel
/-- The integer of the term, and the group for another small factor. -/
theorem term_integer : sameT ((one (-1) 1 [0, 1, 2]).merged small) product = false := by
  decide +kernel
theorem term_factor : sameT ((one (-1) (-1) [0, 1]).merged small) product = false := by
  decide +kernel
/-- An entry without a value is left out in the computed list only. -/
theorem zero_left : sameT [(two 5 6, [0, 0]), (two 6 6, [1])] [(two 6 6, [1])] = true := by
  decide +kernel
theorem zero_kept : sameT [(two 6 6, [1])] [(two 5 6, [0]), (two 6 6, [1])] = false := by
  decide +kernel

/-! ### The divided register -/

open HostRefusals (term) in
/-- A part with one step from the register 1; its result is the register 4. -/
def part (s : PackedTest.Sum) : Part := ⟨64, .st 0 0 0 0 s .nil .nil, [1], (0, 4), []⟩
open HostRefusals (term)
theorem scale_right : okScale 1 4 6 (part (term 6 0 0 0 .nil)) = true := by decide +kernel
theorem scale_minus : okScale 1 4 (-6) (part (term 0 6 0 0 .nil)) = true := by decide +kernel
/-- Another divisor, another sign, a power of `d - 4`, a shift of the labels. -/
theorem scale_other : okScale 1 4 5 (part (term 6 0 0 0 .nil)) = false := by decide +kernel
theorem scale_sign : okScale 1 4 (-6) (part (term 6 0 0 0 .nil)) = false := by decide +kernel
theorem scale_power : okScale 1 4 6 (part (term (6 + 2 ^ 31) 0 0 0 .nil)) = false := by
  decide +kernel
theorem scale_shift : okScale 1 4 6 (part (term 6 0 1 0 .nil)) = false := by decide +kernel
/-- Two terms, no term, the registers exchanged, a register that is not there. -/
theorem scale_two : okScale 1 4 6 (part (term 6 0 0 0 (term 1 0 1 0 .nil))) = false := by
  decide +kernel
theorem scale_none : okScale 1 4 6 (part .nil) = false := by decide +kernel
theorem scale_exchanged : okScale 4 1 6 (part (term 6 0 0 0 .nil)) = false := by decide +kernel
theorem scale_missing : okScale 1 5 6 (part (term 6 0 0 0 .nil)) = false := by decide +kernel

/-! ### The reader for lists -/

/-- An example with a positive, a negative and a zero coefficient. -/
label_list read "28823037615171174:4,-2 7:0
  9:-1"
theorem read_right : read = [(28823037615171174, [4, -2]), (7, [0]), (9, [-1])] := rfl
/-- The name of a list without entries. -/
label_list readNone " "
theorem read_none : readNone = [] := rfl

end QED.FourLoop.LineTrace.PackedSound.Groups.SourceRefusals
