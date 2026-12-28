/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Labels
public import QED.FourLoop.LoopD.NumD.Bounds.All

/-!
# The bounds and the decay of the functions

* `lab_bound`: **the bound of each single label** at `d = 4` for `x ≥ 1`, by
  `expB κ * x ^ (-expPw κ)`;
* `side_decays`: **the decay of each single label** for `x → ∞`, with the fractions in `decay`.
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Families
open QED.FourLoop.Passage.Leg

noncomputable section

/-- The labels with their bounds and exponents. -/
def table : List (ℕ × (ℕ × ℕ) × ℕ × ℕ) := Bounds.funs ++ Bounds.two

theorem table_ok : LabFuns table := by
  refine (Bounds.funs_ok.labFuns fun u hu => convLab_spec ?_).append Bounds.two_ok
  have h : (Bounds.funs.all fun u => convSet.has u.1) = true := by decide +kernel
  exact convSet_all.convLab _ (List.all_eq_true.1 h u hu)

/-- The table has an entry for each single label. -/
theorem table_has (i : Fin N) (hi : i ≠ lim) : hasEntry (label i) table = true := by
  have h : ∀ i : Fin N, i ≠ lim → hasEntry (label i) table = true := by decide +kernel
  exact h i hi

/-- The constants of the bounds. -/
def expB (κ : ℕ) : ℚ := ((entry κ table).1.1 : ℚ)

/-- The powers of the bounds. -/
def expPw (κ : ℕ) : ℕ := (entry κ table).1.2

/-- **The bound of each single label.** -/
theorem lab_bound (i : Fin N) (hi : i ≠ lim) :
    LabBound (label i) (expB (label i)) (expPw (label i)) := by
  rw [expB, Rat.cast_natCast]
  exact (table_ok.entry (table_has i hi)).1

/-- The exponents of the decay, as fractions; that of `lim` belongs to the combination. -/
def decay : List (ℕ × ℕ) := [
  (3, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4),
  (7, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4),
  (11, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4),
  (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (7, 4), (7, 4),
  (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4),
  (7, 4), (7, 4), (3, 4), (7, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4),
  (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (11, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4),
  (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (3, 4), (7, 4),
  (7, 4), (7, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4),
  (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (11, 4), (3, 4), (3, 4), (3, 4),
  (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4),
  (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (7, 4), (7, 4),
  (3, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4),
  (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (3, 4),
  (7, 4), (3, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4),
  (7, 4), (3, 4), (7, 4), (3, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (7, 4), (7, 4), (3, 4),
  (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (7, 4), (3, 4), (3, 4), (7, 4), (7, 4), (7, 4),
  (7, 4), (3, 4), (7, 4), (7, 4), (7, 4), (7, 4), (3, 4), (7, 4), (7, 4), (3, 4), (7, 4), (7, 4),
  (7, 4), (7, 4), (7, 4), (7, 4), (3, 4), (3, 4), (3, 4), (7, 4), (3, 4), (7, 4), (7, 4), (7, 4),
  (3, 4), (7, 4), (7, 4), (3, 4), (7, 4), (7, 4), (3, 4), (7, 4), (7, 4), (3, 4), (7, 4), (3, 4),
  (7, 4), (11, 4), (3, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (3, 4), (7, 4), (7, 4), (7, 4),
  (3, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4),
  (11, 4), (7, 4), (3, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (7, 4), (3, 4), (7, 4), (7, 4),
  (7, 4), (7, 4), (7, 4), (7, 4), (3, 4), (7, 4), (3, 4), (7, 4), (7, 4), (7, 4), (3, 4), (7, 4),
  (11, 4), (11, 4), (7, 4), (11, 4), (7, 4), (11, 4), (7, 4), (11, 4), (7, 4), (7, 4), (3, 4)]

theorem decay_pos (i : Fin N) : 0 < (Stored.decOf decay i 0).2 := by
  have h : ∀ i : Fin N, Nat.blt 0 (Stored.decOf decay i 0).2 = true := by decide +kernel
  exact Nat.le_of_ble_eq_true (h i)

theorem decay_eq (i : Fin N) (hi : i ≠ lim) :
    Stored.decOf decay i 0 = (entry (label i) table).2 := by
  have h : ∀ i : Fin N, i ≠ lim → Stored.decOf decay i 0 = (entry (label i) table).2 := by
    decide +kernel
  exact h i hi

/-- **The decay of each single label.** -/
theorem side_decays (i : Fin N) (hi : i ≠ lim) :
    SideDecays (one (label i)) (Stored.decOf decay i 0) := by
  rw [decay_eq i hi]
  exact (table_ok.entry (table_has i hi)).2.side

end

end QED.FourLoop.LoopD.NumD

end
