/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.HostGroups
public import QED.FourLoop.GroupV.TraceLabels.HostListRefusals

/-! # Right and wrong groups of terms

The terms of a host with the same largest factor are a group. A group with a wrong small factor,
coefficient or largest factor, a product with exponents outside the digits, a wrong note for the
products, and blocks that lose or repeat a term must be refused. The small tables are examples; only
the tests are looked at, not the values of the factors. -/

@[expose] public section

open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.LineTrace.PackedSound.Groups.Refusals
open ListRefusals (label zeros shift)

/-! ### Lists of labels -/

/-- The label with the first two exponents `a - 6` and `b - 6`, the others 0. -/
def two (a b : ℕ) : ℕ := label ((zeros.set 0 a).set 1 b)
theorem fit_right : digitsFit (two 7 5) (two 8 5) = true := by decide +kernel
theorem fit_low : digitsFit (two 0 6) (two 5 6) = false := by decide +kernel
theorem fit_high : digitsFit (two 15 6) (two 7 6) = false := by decide +kernel
theorem prod_low : okProd [[(two 0 6, [1])], [(two 6 6, [1]), (two 5 6, [1])]] = false := by
  decide +kernel
/-- The wrong exponent comes only with the third factor. -/
theorem prod_third : okProd [[(two 10 6, [1])], [(two 10 6, [1])], [(two 10 6, [1])]] = false := by
  decide +kernel
theorem norm_right : norm [(two 7 6, [1]), (two 6 6, [2]), (two 7 6, [0, 3])] =
    [(two 6 6, [2]), (two 7 6, [1, 3])] := by decide +kernel
theorem norm_zero : norm [(two 7 6, [1, 2]), (two 7 6, [-1, -2])] = [] := by decide +kernel

/-! ### A group -/

/-- Three small factors. -/
def small : List SmallFactor := [
  ⟨.mass [1, 1] 0, 1 / 2, [(two 7 6, [1, 1]), (two 6 6, [2])]⟩,
  ⟨.mass [2, 2] 0, 1 / 2, [(two 6 7, [1]), (two 6 6, [-1])]⟩,
  ⟨.mass [3, 3] 0, 1 / 2, [(two 5 6, [3])]⟩]
/-- The largest factor. -/
def large : ReadingFactor := .vertex true [0, 0] 1 1 2
/-- The term with the coefficient `c`, the integer `o` and the small factors `js`. -/
def term (c : ℚ) (o : ℤ) (js : List ℕ) : GroupTerm :=
  ⟨(c, [large, .mass [1, 1] 0, .mass [2, 2] 0, .mass [3, 3] 0]), o, js⟩
/-- A group with one term. -/
def one (c : ℚ) (o : ℤ) (js : List ℕ) : Group := ⟨large, 8, [term c o js]⟩

theorem group_right : (one (-1) (-1) [0, 1, 2]).ok small = true := by decide +kernel
theorem group_order : (one (-1) (-1) [2, 0, 1]).ok small = true := by decide +kernel
/-- Another small factor, one too few, one too many, one that is not in the list. -/
theorem factor_other : (one (-1) (-1) [0, 1, 1]).ok small = false := by decide +kernel
theorem factor_less : (one (-1) (-1) [0, 1]).ok small = false := by decide +kernel
theorem factor_more : (one (-1) (-1) [0, 1, 2, 2]).ok small = false := by decide +kernel
theorem factor_unknown : (one (-1) (-1) [0, 1, 9]).ok small = false := by decide +kernel
/-- Another coefficient, another integer, another factor of the list. -/
theorem coeff_sign : (one 1 (-1) [0, 1, 2]).ok small = false := by decide +kernel
theorem coeff_two : (one (-2) (-1) [0, 1, 2]).ok small = false := by decide +kernel
theorem integer_sign : (one (-1) 1 [0, 1, 2]).ok small = false := by decide +kernel
theorem group_factor : Group.ok small ⟨large, 4, [term (-1) (-1) [0, 1, 2]]⟩ = false := by
  decide +kernel
/-- Another largest factor: other places of the unit points, the charge reading. -/
theorem large_places : Group.ok small ⟨.vertex true [0, 0] 1 2 1, 8, [term (-1) (-1) [0, 1, 2]]⟩ =
    false := by decide +kernel
theorem large_charge : Group.ok small
    ⟨.vertex false [0, 0] 1 1 2, 8, [term (-1) (-1) [0, 1, 2]]⟩ = false := by decide +kernel
/-- The wrong term stands behind a right one. -/
theorem group_second : Group.ok small
    ⟨large, 8, [term (-1) (-1) [0, 1, 2], term (-1) 1 [0, 1, 2]]⟩ = false := by decide +kernel

/-! ### The note of a group -/

/-- The common exponents. -/
def common : ℕ → ℕ := fun _ => 4
/-- The shift for the label `two a b`: 15 minus the digit minus the common exponent. -/
def move (a b : ℕ) : ℕ := shift (((List.replicate 14 5).set 0 (11 - a)).set 1 (11 - b))
/-- The products `-(z (1 + x) + 2) (w - 1) 3 / z`, with rising labels. -/
def note : List (ℕ × List ℤ) :=
  [(move 5 6, [6]), (move 6 6, [3, 3]), (move 5 7, [-6]), (move 6 7, [-3, -3])]
/-- The note fits to the group `g`. -/
def fits (g : Group) (L : List (ℕ × List ℤ)) : Bool := okList common 1 (g.table small) L
theorem note_right : fits (one (-1) (-1) [0, 1, 2]) note = true := by decide +kernel
/-- One product less, another coefficient, another order, another sign, the term twice. -/
theorem note_less : fits (one (-1) (-1) [0, 1, 2]) note.dropLast = false := by decide +kernel
theorem note_coeff : fits (one (-1) (-1) [0, 1, 2]) (note.set 1 (move 6 6, [3, 2])) = false := by
  decide +kernel
theorem note_order : fits (one (-1) (-1) [0, 1, 2]) note.reverse = false := by decide +kernel
theorem note_sign : fits (one 1 1 [0, 1, 2]) note = false := by decide +kernel
theorem note_twice : fits ⟨large, 8, [term (-1) (-1) [0, 1, 2], term (-1) (-1) [0, 1, 2]]⟩ note =
    false := by decide +kernel

/-! ### The terms of a host -/

/-- Another term. -/
def other : ReadingTerm := (3, [.vertex true [1, 2, 1, 2] 2 0 0])
/-- The blocks have exactly the terms `C`. -/
def all (C : List ReadingTerm) (bs : List Block) : Bool := decide (C.Perm (bs.flatMap Block.terms))
/-- The term of the group. -/
def first : ReadingTerm := (term (-1) (-1) [0, 1, 2]).κ
theorem terms_right : all [other, first] [.group (one (-1) (-1) [0, 1, 2]), .word other] =
    true := by decide +kernel
/-- A term is lost, a term comes twice, a coefficient is another one. -/
theorem terms_lost : all [other, first] [.group (one (-1) (-1) [0, 1, 2])] = false := by
  decide +kernel
theorem terms_word : all [other, first] [.word other] = false := by decide +kernel
theorem terms_twice : all [other, first]
    [.group (one (-1) (-1) [0, 1, 2]), .word other, .word first] = false := by decide +kernel
theorem terms_coeff : all [other, first] [.group (one (-2) (-2) [0, 1, 2]), .word other] =
    false := by decide +kernel

end QED.FourLoop.LineTrace.PackedSound.Groups.Refusals
