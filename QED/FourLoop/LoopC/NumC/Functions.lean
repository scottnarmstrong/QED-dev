/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Labels
public import QED.FourLoop.LoopC.NumC.Bounds.All
public import QED.FourLoop.LoopC.NumC.Bounds.Extra

/-!
# The bounds and the decay of the functions

* `exp_by`: **the bound of each function** for `x ≥ 1`, by `expB κ * x ^ (-expPw κ)`;
* `decay_by`: **the decay of each function** for `x → ∞`, with the fractions in `decay`;
* `further_labels`: the table `Bounds.extra` belongs to the further functions.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Families
open QED.FourLoop.Passage.Leg

noncomputable section

/-- The labels with their bounds. -/
def table : List (ℕ × ℕ × ℕ) := boundsOf Bounds.funs

/-- The labels with the exponents of their decay. -/
def rows : List (ℕ × ℕ × ℕ) := decaysOf Bounds.funs

theorem table_length : table.length = N := by
  decide +kernel

/-- The table has the labels of the functions. -/
theorem label_eq (i : Fin N) : labelAt table i = label i := by
  have h : ∀ i : Fin N, Nat.beq (labelAt table i) (label i) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (h i)

/-- The constants of the bounds. -/
def expB : ℕ → ℚ := lookB table

/-- The powers of the bounds. -/
def expPw : ℕ → ℕ := lookPw table

/-- **The bound of each function.** -/
theorem exp_by (i : Fin N) : BoundFor (label i) (expB (label i)) (expPw (label i)) :=
  label_eq i ▸ Bounds.funs_ok.boundFor (i.2.trans_eq table_length.symm)

theorem rows_labels : rows.map Prod.fst = labels := by
  decide +kernel

/-- The exponents of the decay, as fractions. -/
def decay : List (ℕ × ℕ) := rows.map Prod.snd

theorem decay_pos (i : Fin N) : 0 < (Stored.decOf decay i 0).2 :=
  decOf_pos (by decide +kernel) (i.2.trans_eq (by decide +kernel))

/-- **The decay of each function.** -/
theorem decay_by (i : Fin N) :
    DecayFor (label i) ((Stored.decOf decay i 0).1 / (Stored.decOf decay i 0).2) :=
  Bounds.funs_ok.decayFor rows_labels (i.2.trans_eq labels_length.symm)

/-- The further functions with their bounds and exponents, proved in `Bounds.extra_ok`. -/
theorem further_labels : Bounds.extra.map Prod.fst = further := by
  decide +kernel

end

end QED.FourLoop.LoopC.NumC

end
