/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FeedEndDigits
public import QED.Build478.RowEndsOrdinaryDigitSlices

/-! # Singular endpoint digits on consecutive columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- Select the multiplier for one column of an oriented block. -/
def singularColumn (j : ℕ) (e : Side × Block) : Side × Block :=
  (e.1, {e.2 with L := ordinaryColumn e.2.L j})

/-- Selecting one multiplier preserves its polynomial in every order. -/
private theorem column_u (L : LegData) (j t b : ℕ) :
    (ordinaryColumn L j).u 0 t b = L.u j t b := by
  unfold LegData.u legPol
  rw [wide_get, wide_get]
  rfl

/-- Selecting one multiplier preserves its value. -/
private theorem column_val (L : LegData) (s a j b : ℕ) (z : ℝ) :
    (ordinaryColumn L j).val s a 0 b z = L.val s a j b z := by
  unfold LegData.val
  rw [show (ordinaryColumn L j).es = L.es from rfl]
  simp only [column_u]

/-- The selected multiplier has the original value on any of the oriented cuts. -/
theorem singularColumn_mu (j : ℕ) (e : Side × Block) (x : ℝ) (b : ℕ) :
    endMu (singularColumn j e) x 0 b = endMu e x j b := by
  obtain ⟨s, B⟩ := e
  cases s <;> simp only [singularColumn, endMu, Block.mu, Block.nu, column_val] <;> rfl

/-- Check a digit by reducing only the packed multipliers for its column. -/
def singularColumnDigit (S : List Col) (es : List (Side × Block)) (P X Y M D q : ℕ)
    (digit : ℕ → ℤ) (j : ℕ) : Bool :=
  endDigitsTest [S.getD j default] (es.map (singularColumn j)) P X Y M D 1 q
    (fun _ => digit j)

/-- Check consecutive normalized singular digits. -/
def singularEndRange (S : List Col) (es : List (Side × Block)) (P X Y M D q : ℕ)
    (digit : ℕ → ℤ) (a n : ℕ) : Bool :=
  (List.range' a n).all (singularColumnDigit S es P X Y M D q digit)

/-- Passing checks on adjacent ranges give a passing check on their union. -/
theorem singularEndRange_append {S : List Col} {es : List (Side × Block)} {P X Y M D q : ℕ}
    {digit : ℕ → ℤ} {a n m : ℕ}
    (h : singularEndRange S es P X Y M D q digit a n = true)
    (h' : singularEndRange S es P X Y M D q digit (a + n) m = true) :
    singularEndRange S es P X Y M D q digit a (n + m) = true := by
  unfold singularEndRange at *
  rw [← List.range'_append_1, List.all_append, h, h']
  rfl

/-- Passing the range test identifies each signed normalized value at the cut. -/
theorem singularEndRange_sound {S : List Col} {es : List (Side × Block)} {P X Y M D N q : ℕ}
    {digit : ℕ → ℤ} (h : singularEndRange S es P X Y M D q digit 0 N = true)
    (hX : 0 < X) (hY : 0 < Y) (hq : 0 < q)
    (hd : ∀ j : Fin N, ∀ l ∈ (S.getD j default).e, l.length ≤ D + 1) (j : Fin N) :
    (es.map fun e => e.1.sgn * rowE S (endMu e (X / Y)) (X / Y) j 0).sum =
      (digit j : ℝ) / q := by
  rw [singularEndRange, ← List.range_eq_range'] at h
  have hp := List.all_eq_true.mp h j (List.mem_range.mpr j.isLt)
  unfold singularColumnDigit at hp
  have hd' (i : Fin 1) : ∀ l ∈ ([S.getD j default].getD i default).e, l.length ≤ D + 1 := by
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hd j
  have hval := endDigits_sound hp hX hY hq hd' (0 : Fin 1)
  rw [List.map_map] at hval
  refine Eq.trans ?_ hval
  congr 1
  apply List.map_congr_left
  intro e _
  change e.1.sgn * rowE S (endMu e (X / Y)) (X / Y) j 0 =
    e.1.sgn * rowE [S.getD j default] (endMu (singularColumn j e) (X / Y)) (X / Y) 0 0
  congr 1
  simp only [rowE, List.getD_cons_zero, singularColumn_mu]

end

end QED.FourLoop.GroupV.LegsGraded.Feed478
