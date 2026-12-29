/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Host1.Sum

/-!
# Wrong inputs for a host with products

The group 222 of the host 1, its line 0 and the sum of the host as an example. Another small factor,
another line of the group, another divisor of a register and exchanged notes must be refused.
-/

@[expose] public section

set_option Elab.async false

open QED.FourLoop.LineTrace (scaleL)
open QED.FourLoop.LineTrace.PackedSound QED.FourLoop.LineTrace.PackedSound.Groups
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels

namespace QED.FourLoop.GroupV.OtherFive.Host1.Refusals

/-! ### The list of the group -/

/-- The test of the stored list `A` for the group `g` and the small factors `sm`. -/
noncomputable abbrev list (sm : List SmallFactor) (g : Groups.Group) (A : LabelList) : Bool :=
  sameT (g.merged sm) A
/-- The small factors, but the factor 0 with the list of another one. -/
noncomputable def exchanged : List SmallFactor := small.modify 0 fun s => { s with A := small207 }

theorem list_right : list small group222 table222 = true := by decide +kernel
/-- Another small factor, a product left out; the list without its first entry, doubled, with one
unit more in all labels. -/
theorem list_factor : list exchanged group222 table222 = false := by decide +kernel
theorem list_product : list small { group222 with ts := group222.ts.tail } table222 = false := by
  decide +kernel
theorem list_shorter : list small group222 table222.tail = false := by decide +kernel
theorem list_double : list small group222 (table222.map fun e => (e.1, scaleL 2 e.2)) = false := by
  decide +kernel
theorem list_label : list small group222 (table222.map fun e => (e.1 + 1, e.2)) = false := by
  decide +kernel
/-- The small factors in the right and in another order. -/
theorem group_right : group222.ok small = true := by decide +kernel
theorem group_order : group222.ok small.reverse = false := by decide +kernel

/-! ### The note of a line -/

/-- The exponents of the line 0 of the group, and of the line 1. -/
def line0 : List ℕ := [0, 1, 1, 1, 0, 0, 2, 2, 2, 2, 3, 0, 0, 0]
def line1 : List ℕ := [0, 1, 1, 1, 0, 0, 2, 2, 2, 3, 2, 0, 0, 0]
/-- The test of the note `L` with the exponents `M`, the factor `o` and the divisor `a`. -/
noncomputable abbrev note (M : List ℕ) (o a : ℤ) (L : LabelList) : Bool :=
  okList (fun i => M.getD i 0) o table222 (L.map fun e => (e.1, scaleL a e.2))

theorem note_right : note line0 2 1 note222_0 = true := by decide +kernel
/-- The note or the exponents of the line 1, another divisor, another sign, an entry left out. -/
theorem note_other : note line0 2 1 note222_1 = false := by decide +kernel
theorem note_line : note line1 2 1 note222_0 = false := by decide +kernel
theorem note_divisor : note line0 2 2 note222_0 = false := by decide +kernel
theorem note_sign : note line0 (-2) 1 note222_0 = false := by decide +kernel
theorem note_shorter : note line0 2 1 note222_0.tail = false := by decide +kernel

/-! ### The divided register -/

/-- The step that divides the register of the line 0 by 128. -/
noncomputable def step : Part := long222_0.parts.headD ⟨0, .nil, [], (0, 0), []⟩

theorem divisor_right : okScale 1 0 128 step = true := by decide +kernel
/-- Another divisor or sign, the registers exchanged, the register itself. -/
theorem divisor_double : okScale 1 0 256 step = false := by decide +kernel
theorem divisor_half : okScale 1 0 64 step = false := by decide +kernel
theorem divisor_sign : okScale 1 0 (-128) step = false := by decide +kernel
theorem registers_exchanged : okScale 0 1 128 step = false := by decide +kernel
theorem register_itself : okScale 0 0 128 step = false := by decide +kernel

/-! ### The sum -/

/-- The test of the notes with other sources and the target. -/
noncomputable abbrev notes (gs : Sources) : Bool :=
  okHost (102 :: List.range 102) sum.parts 103 (gs ++ [(102, [(0, [-4])])])

theorem notes_right : notes sources = true := by decide +kernel
/-- The notes of two lines are exchanged, the first source is left out. -/
theorem notes_exchanged :
    notes ((sources.set 37 (37, note222_1)).set 38 (38, note222_0)) = false := by decide +kernel
theorem source_out : notes sources.tail = false := by decide +kernel

end QED.FourLoop.GroupV.OtherFive.Host1.Refusals
