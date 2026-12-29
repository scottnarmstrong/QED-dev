/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostLists
public import QED.FourLoop.GroupV.TraceLabels.HostTerms

/-! # Right and wrong lists of labels with coefficients

A label has 14 digits to the base 16, the exponents plus 6. Each wrong entry for the register of a
list (`okEntries`), and each wrong shift or factor of a source (`okList`, `okShift`) in this file
must be refused. -/

@[expose] public section

namespace QED.FourLoop.LineTrace.PackedSound.ListRefusals

/-- The label with the exponents `e`, plus 6. -/
def label (e : List ℕ) : ℕ := e.foldr (fun x s => x + 16 * s) 0
/-- All exponents 0, and all common exponents 9. -/
def zeros : List ℕ := List.replicate 14 6
def nines : List ℕ := List.replicate 14 9
/-- The test for one entry. -/
def test (e : List ℕ) (c : List ℤ) : Bool := okEntries nines 8 2 [(label e, c)]

theorem entry_right : test zeros [5, -7, 256] = true := by decide +kernel
/-- The value of the first record: the key has 9 in each field. -/
theorem entry_number : listNo nines [(label zeros, [5])] =
    (List.range 14).foldr (fun i s => 9 * 2 ^ PackedTest.Lab.pos i + s) 0 * 2 ^ 217 + 5 := by
  decide +kernel
/-- Right: the exponent 9; wrong: a coefficient above 8 bits, of both signs, and a degree
above 2. -/
theorem entry_low : test (zeros.set 3 15) [5] = true := by decide +kernel
theorem entry_size : test zeros [5, 257] = false := by decide +kernel
theorem entry_minus : test zeros [5, -257] = false := by decide +kernel
theorem entry_degree : test zeros [5, 0, 0, 1] = false := by decide +kernel
/-- A field that would be negative, and one above 15. -/
theorem field_low : okEntries (nines.set 3 8) 8 2 [(label (zeros.set 3 15), [5])] = false := by
  decide +kernel
theorem field_high : okEntries (nines.set 3 16) 8 2 [(label zeros, [5])] = false := by
  decide +kernel
/-- The wrong entry stands behind a right one. -/
theorem entry_second : okEntries nines 8 2 [(label zeros, [5]), (label zeros, [257])] = false := by
  decide +kernel

/-- The shift of a source: with the exponents of its monomial it gives 9 in each field. -/
def shift (e : List ℕ) : ℕ :=
  (List.range 14).foldr (fun i s => e.getD i 0 * 2 ^ PackedTest.Lab.pos i + s) 0
theorem shift_right : okShift (shift (List.replicate 14 7)) (fun _ => 2) = true := by decide +kernel
theorem shift_wrong : okShift (shift ((List.replicate 14 7).set 5 6)) (fun _ => 2) = false := by
  decide +kernel
theorem shift_monomial : okShift (shift (List.replicate 14 7)) (fun i => if i = 13 then 1 else 2) =
    false := by decide +kernel

/-- The factor of a source from a list: the shifts are 15 minus the digits minus the common
exponents, the polynomials are multiplied by the factor. -/
def factor (c : ℤ) (A L : List (ℕ × List ℤ)) : Bool := okList (fun _ => 4) c A L
theorem list_right : factor 3 [(label zeros, [5, -1])] [(shift (List.replicate 14 5), [15, -3])] =
    true := by decide +kernel
theorem list_factor_wrong : factor 2 [(label zeros, [5, -1])]
    [(shift (List.replicate 14 5), [15, -3])] = false := by decide +kernel
theorem list_shift : factor 3 [(label zeros, [5, -1])]
    [(shift ((List.replicate 14 5).set 0 4), [15, -3])] = false := by decide +kernel
theorem list_label : factor 3 [(label (zeros.set 0 7), [5, -1])]
    [(shift (List.replicate 14 5), [15, -3])] = false := by decide +kernel
theorem list_less : factor 3 [(label zeros, [5]), (label zeros, [5])]
    [(shift (List.replicate 14 5), [15])] = false := by decide +kernel
theorem list_more : factor 3 [(label zeros, [5])]
    [(shift (List.replicate 14 5), [15]), (shift (List.replicate 14 5), [15])] = false := by
  decide +kernel

end QED.FourLoop.LineTrace.PackedSound.ListRefusals
