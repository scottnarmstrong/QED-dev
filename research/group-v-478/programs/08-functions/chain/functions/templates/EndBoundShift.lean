/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndExplicit
public import @@NS@@.EndShifts
public import QED.FourLoop.Ends.NumShift

/-!
# Explicit bounds of @@WSHIFT@@ with a numerator from shifted families

The labels of these functions have only massive lines with the external momentum. Their certificates
need the other choice of the loop momenta of `shiftSecs`.

* `numBnd_of_shift`: **the bound from the check** of such a certificate;
* @@list@@: the bounds of the @@WSHIFT@@.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.Algebra.CompactCert (dgt)

namespace @@NS@@

/-- The check of a certificate `e` for the function `i` with the numerator `b`, in the family `k` of
the list `secs'`, whose lines and whose numerator are those of the function after the shift `s`. -/
def numShiftRow (secs' : List Sec) (i k b : ℕ) (s : List ℤ) (e : FastLab NumOne) : Bool :=
  let S := (⟨4, -1, 0, secs'⟩ : Prob).sec k
@@if squares@@
  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i @@NF@@ && fnConv i && Nat.blt b 14 &&
    Nat.beq (dgt (fnKey i) b) 5 && Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 && noSquare i &&
@@else@@
  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i @@NF@@ && fnConv i && Nat.blt b 14 &&
    Nat.beq (dgt (fnKey i) b) 5 && Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 &&
@@fi@@
    ((List.range 14).all fun a => Nat.beq (dgt (fnKey i) a) (dgt e.key a)) &&
    decide (e.bs = [b]) && moveOk (fnSec i) S 4 (fnKey i) s && numMove (fnSec i) S 4 b s &&
    oneOkF ⟨4, -1, 0, secs'⟩ 14 k 1 1000 e

/-- The numerator of a label is the variable with the digit `5`. -/
theorem b_some {i b : ℕ} (hi : i < @@NF@@) (hb : b < 14) (h : dgt (fnKey i) b = 5) {R : ℕ} {e : Lab}
    (hl : Ends.labOk (fnSec i) 4 R (fnKey i) e = true) : e.b = some b := by
  have hc := fnSec_card hi
  have hN : (fnSec i).N ≤ b := by
    by_contra hN
    have h1 := (checked_line hl ⟨b, not_le.1 hN⟩).1
    simp only [h] at h1
    omega
  have hs : (fnSec i).N + (b - (fnSec i).N) = b := Nat.add_sub_cancel' hN
  have hM : b - (fnSec i).N < (fnSec i).M := by omega
  simp only [Ends.labOk, Bool.and_eq_true] at hl
  have h2 := hl.1.2
  cases he : e.b with
  | none =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.2 _ hM
    rw [hs, h] at h3
    omega
  | some b' =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.1.1.1.1.1.2 _ hM
    rw [hs, h] at h3
    cases h4 : Nat.beq b b' with
    | false => simp [h4] at h3
    | true => rw [Nat.eq_of_beq_eq_true h4]

/-- **The bound of a function with a numerator** from a certificate for a shifted family. -/
theorem numBnd_of_shift {secs' : List Sec} {i k : ℕ} (b : ℕ) (s : List ℤ) (e : FastLab NumOne)
    (hs : (⟨4, -1, 0, secs'⟩ : Prob).Shell k 0 1) (h : numShiftRow secs' i k b s e = true) :
    NumBnd i e.B := by
  simp only [numShiftRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
@@if squares@@
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, hb⟩, h2⟩, h3⟩, h4⟩, hs'⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi hs'
@@else@@
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, hb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.lab
@@fi@@
  intro t ht
  exact (abs_fnT_le_fnL i t).trans (abs_le_of_shift 4 (hosts ++ endHosts) secs' _ k 14 1 1
    (fnRank i) (fnKey i) l b 1 1000 s e (fam_fn hi) hs h3 h4 h0 h5 hl (b_some hi hb h2 hl) h6 h7 h8
    (by norm_num) (by norm_num) h9 (fnL i) f.lim t ht)

@@theorems@@end @@NS@@
