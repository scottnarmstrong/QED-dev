/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabFunTable
public import QED.FourLoop.LoopB.Slopes

/-!
# The decay of the derivative of a combination

`slopeTest T S pq` looks up each label of `slopeSide S` in the table `T` and compares its exponent
with `pq`; the coefficients must not contain the first variable.

* `sideDecays_slope`: **if the test succeeds, `slopeSide S` decays like `x ^ (-(p / q))`**.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumberB

open QED.Algebra.RowCert (Poly Side)
open QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.Families

/-- Each label of the derivative has an entry in the table with at least the exponent `pq`. -/
def slopeTest (T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)) (S : Side) (pq : ℕ × ℕ) : Bool :=
  Nat.blt 0 pq.2 && (slopeSide S).all fun u => hasEntry u.1 T && Nat.blt 0 (entry u.1 T).2.2 &&
    u.2.all fun t => Nat.beq t.1 0 && Nat.ble (pq.1 * (entry u.1 T).2.2) ((entry u.1 T).2.1 * pq.2)

/-- **The decay of the derivative** from the decays of its labels in a table. -/
theorem sideDecays_slope {T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)} {S : Side} {pq : ℕ × ℕ}
    (hT : LabFuns T) (h : slopeTest T S pq = true) : SideDecays (slopeSide S) pq := by
  rw [slopeTest, Bool.and_eq_true, List.all_eq_true] at h
  have hq : (0 : ℝ) < pq.2 := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  refine .of_labels (θ := fun κ => ((entry κ T).2.1 / (entry κ T).2.2 : ℝ)) (fun u hu => ?_)
    fun u hu t ht _ => ?_
  · have h1 := h.2 u hu
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    exact (hT.entry h1.1.1).2
  · have h1 := h.2 u hu
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 t ht
    rw [Bool.and_eq_true] at h2
    have h3 : (0 : ℝ) < (entry u.1 T).2.2 := by exact_mod_cast Nat.le_of_ble_eq_true h1.1.2
    have h4 : (pq.1 * (entry u.1 T).2.2 : ℝ) ≤ (entry u.1 T).2.1 * pq.2 := by
      exact_mod_cast Nat.le_of_ble_eq_true h2.2
    rw [Nat.eq_of_beq_eq_true h2.1, Nat.cast_zero, add_zero]
    exact (div_le_div_iff₀ hq h3).2 h4

end QED.FourLoop.LoopB.NumberB

end
