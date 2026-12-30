/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.FastTree
public import QED.Algebra.RatCert.LimitRowInverse

/-! # Checking an entire modular inverse in groups of rows -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RatCert.Replay
open Polynomial

noncomputable section

/-- A single table of sparse numerator rows and a packed modular inverse. -/
structure Det where
  s : InverseSizes
  z : Nat
  inv : List Nat
  table : List (List LimitRow)

namespace Det

def row (d : Det) (i : Nat) : LimitRow :=
  ((d.table.getD (i >>> 4) []).getD (i &&& 15) ⟨0,0,0,1,0⟩)

def inverse (d : Det) : Nat → Nat := storedRow (d.s.s * d.s.N) d.inv

def Fits (d : Det) : Prop :=
  (checkInverseSizes d.s && decide (1 < d.s.q) && checkInverseLanes d.s d.inverse) = true

def Checked (d : Det) (a n : Nat) : Prop :=
  checkLimitRows d.s d.inverse d.z d.row a n = true

def Between (d : Det) (a n : Nat) : Prop :=
  ∀ i, a ≤ i → i < a+n → checkLimitRow d.s d.inverse d.z i (d.row i) = true

def Bad (d : Det) (r : LimitRow) : Prop := checkLimitRow d.s d.inverse d.z 0 r = false

/-- The determinant of the numerator matrix is nonzero as a polynomial. -/
def Valid (d : Det) : Prop :=
  (Matrix.of fun i k : Fin d.s.N => (d.row i).numerator k).det ≠ 0

theorem of_checked (d : Det) (a n : Nat) (h : d.Checked a n) : d.Between a n :=
  checkLimitRow_of_rows h

theorem join (d : Det) (a n m : Nat) (h : d.Between a n) (g : d.Between (a+n) m) :
    d.Between a (n+m) := by
  intro i hi hj
  rcases lt_or_ge i (a+n) with he|he
  · exact h i hi he
  · exact g i he (by omega)

theorem sound (d : Det) (h : d.Fits) (u : d.Between 0 d.s.N) : d.Valid := by
  simp only [Fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact det_numerator_ne_zero h.1.1 h.1.2 h.2 (z₀ := d.z) (r := d.row)
    fun i hi => u i (Nat.zero_le _) (by simpa)

end Det

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
