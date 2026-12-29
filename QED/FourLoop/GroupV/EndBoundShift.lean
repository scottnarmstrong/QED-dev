/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.EndExplicit
public import QED.FourLoop.GroupV.EndShifts
public import QED.FourLoop.Ends.NumShift

/-!
# Explicit bounds of two functions with a numerator from shifted families

The labels of these functions have only massive lines with the external momentum. Their certificates
need the other choice of the loop momenta of `shiftSecs`.

* `numBnd_of_shift`: **the bound from the check** of such a certificate;
* `bnd417`, `bnd431`: the bounds of the two functions.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.Algebra.CompactCert (dgt)

namespace QED.FourLoop.GroupV

/-- The check of a certificate `e` for the function `i` with the numerator `b`, in the family `k` of
the list `secs'`, whose lines and whose numerator are those of the function after the shift `s`. -/
def numShiftRow (secs' : List Sec) (i k b : ℕ) (s : List ℤ) (e : FastLab NumOne) : Bool :=
  let S := (⟨4, -1, 0, secs'⟩ : Prob).sec k
  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i 434 && fnConv i && Nat.blt b 14 &&
    Nat.beq (dgt (fnKey i) b) 5 && Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 &&
    ((List.range 14).all fun a => Nat.beq (dgt (fnKey i) a) (dgt e.key a)) &&
    decide (e.bs = [b]) && moveOk (fnSec i) S 4 (fnKey i) s && numMove (fnSec i) S 4 b s &&
    oneOkF ⟨4, -1, 0, secs'⟩ 14 k 1 1000 e

/-- The numerator of a label is the variable with the digit `5`. -/
theorem b_some {i b : ℕ} (hi : i < 434) (hb : b < 14) (h : dgt (fnKey i) b = 5) {R : ℕ} {e : Lab}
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, hb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.lab
  intro t ht
  exact (abs_fnT_le_fnL i t).trans (abs_le_of_shift 4 (hosts ++ endHosts) secs' _ k 14 1 1
    (fnRank i) (fnKey i) l b 1 1000 s e (fam_fn hi) hs h3 h4 h0 h5 hl (b_some hi hb h2 hl) h6 h7 h8
    (by norm_num) (by norm_num) h9 (fnL i) f.lim t ht)

/-- The bound of the function 417. -/
theorem bnd417 : NumBnd 417 3606 :=
  numBnd_of_shift 11 [-1, 0, -1, 0]
    ⟨0x866588768876666, [4, 5, 6, 8, 9, 10], [11], 0, 3606, [(18447025552981229569, 17184),
    (1208925819896108446449664, 21281), (1208944266358702884323329, 21520),
    (1208944266358707179290624, 21537)], [ ⟨⟨[0, 0, 3, 0, 0, 3], 0, [], [[0, 1, -1, 1]], [0, 0, 0,
    0, 0, 0], [6, 6, 6, 6, 6, 6], [(2, 3, [1, 3]), (5, 3, [1, 3])]⟩, [⟨[], [(10, 17184), (11,
    21281), (11, 21520), (32, 21537)], 64, 302848, [21, 54, 53, 21, 53, 54]⟩], ⟨.mono, .const 2,
    .const 1⟩, [0]⟩]⟩
    (shellShift (⟨8, by decide⟩ : Fin 10)) (by decide +kernel)

/-- The bound of the function 431. -/
theorem bnd431 : NumBnd 431 1380 :=
  numBnd_of_shift 11 [-1, 0, -1, 0]
    ⟨0x966588696876666, [4, 5, 7, 9, 10], [11], 0, 1380, [(281479271743489, 12816),
    (18446744078004584449, 16912), (18447025548686327809, 17168), (18447025552981229569, 17184),
    (18447025552981295104, 17185)], [ ⟨⟨[0, 0, 0, 0, 3], 0, [], [[0, 1, -1, 1]], [0, 0, 0, 0, 0],
    [5, 5, 5, 5, 5], [(4, 2, [1])]⟩, [⟨[], [(8, 12816), (8, 16912), (8, 17184), (40, 17185)], 64,
    358399, [24, 56, 64, 56, 56]⟩, ⟨[], [(26, 12816), (4, 16912), (4, 17168), (4, 17184), (26,
    17185)], 64, 299897, [38, 60, 60, 60, 38]⟩, ⟨[], [(4, 12816), (26, 16912), (4, 17168), (4,
    17184), (26, 17185)], 64, 299897, [38, 60, 60, 38, 60]⟩], ⟨.mono, .const 2, .const 1⟩, [0, 1,
    2]⟩]⟩
    (shellShift (⟨9, by decide⟩ : Fin 10)) (by decide +kernel)

end QED.FourLoop.GroupV
