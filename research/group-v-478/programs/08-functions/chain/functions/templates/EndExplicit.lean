/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndTableShell
public import @@NS@@.EndTableEdge
public import QED.FourLoop.Ends.Explicit
public import QED.FourLoop.Ends.HalfPower
@@if squares@@
public import QED.FourLoop.Ends.NumShell
public import QED.FourLoop.Ends.SquareExplicit
public import QED.FourLoop.Ends.SquareRegions
@@else@@
public import QED.FourLoop.Ends.NumShell
@@fi@@

/-!
# From certificates to explicit bounds of the functions of @@NAME@@

* `ShellBnd i B`: `|fnT i t| ≤ B` for all `t ≥ 0`;
* `EdgeBnd i B`: `t |fnT i t| ≤ B` for `0 < t ≤ 1`, and `|fnT i t| ≤ B` for `t ≥ 1`;
* `NumBnd i B`: `|fnT i t| ≤ B max(1, |1 - t|)` for all `t ≥ 0`;
* `shellBnd_of_row`, `edgeBnd_of_row`, `numBnd_of_row`: **the bounds from the checks** of the
  certificates, which are in other files;
* `FnBnd i B`: one form for the three kinds, with the powers `edgePow i` and `numPow i` of `t`;
  `FnBnd.near`, `FnBnd.le_on`, `FnBnd.far` are the bounds on `(0, 1]`, on `[1, T]` and on `[1, ∞)`.
-/

@[expose] public section

open Filter Topology Set QED.DimReg QED.DimReg.GaussCert QED.FourLoop.Ends
open QED.Algebra.CompactCert (dgt)

namespace @@NS@@

/-- The bound for a function without a numerator that converges on the mass shell. -/
def ShellBnd (i B : ℕ) : Prop := ∀ t : ℝ, 0 ≤ t → |fnT i t| ≤ B

/-- The bounds for a function that does not converge on the mass shell. -/
def EdgeBnd (i B : ℕ) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ 1 → t * |fnT i t| ≤ B) ∧ ∀ t : ℝ, 1 ≤ t → |fnT i t| ≤ B

/-- The bound for a function with a numerator. -/
def NumBnd (i B : ℕ) : Prop := ∀ t : ℝ, 0 ≤ t → |fnT i t| ≤ B * max 1 |1 - t|
@@if squares@@

/-- The bound for a function with a squared numerator. -/
def SquareBnd (i B : ℕ) : Prop := ∀ t : ℝ, 0 ≤ t → |fnT i t| ≤ B * max 1 |1 - t| ^ 2
@@fi@@

/-- The factor of a function is at most one. -/
theorem abs_half_le (i : ℕ) : |half i| ≤ 1 := by
  unfold half
@@if squares@@
  cases Nat.blt (fnKey i / 16 ^ 14) 17 <;> cases noSquare i <;> norm_num [abs_of_pos]
@@else@@
  cases Nat.blt (fnKey i / 16 ^ 14) 17 <;> norm_num [abs_of_pos]
@@fi@@

/-- The function is at most the limit of its label. -/
theorem abs_fnT_le_fnL (i : ℕ) (t : ℝ) : |fnT i t| ≤ |fnL i t| := by
  rw [fnT_eq_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_half_le i)

@@if squares@@
/-- The label of the function has no numerator. -/
def noNum (i : ℕ) : Bool := (List.range 14).all fun a => Nat.ble 6 (dgt (fnKey i) a)

/-- A label without a numerator has no squared numerator. -/
theorem noSquare_of_noNum {i : ℕ} (h : noNum i = true) : noSquare i = true := by
  simp only [noNum, noSquare, List.all_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h ⊢
  exact fun a ha => Bool.eq_false_iff.2 fun h1 => by
    have := h a ha
    have := Nat.eq_of_beq_eq_true h1
    omega

@@else@@
/-- The label of the function has no numerator. -/
def noNum (i : ℕ) : Bool := (List.range 14).all fun a => !Nat.beq (dgt (fnKey i) a) 5

@@fi@@
/-- The family of a function has fourteen variables. -/
theorem fnSec_card {i : ℕ} (hi : i < @@NF@@) : (fnSec i).N + (fnSec i).M = 14 := (fam_fn hi).hK

/-- The check of a label without a numerator has no number of a numerator. -/
theorem b_none {i : ℕ} (hi : i < @@NF@@) (h : noNum i = true) {R : ℕ} {e : Lab}
    (hl : Ends.labOk (fnSec i) 4 R (fnKey i) e = true) : e.b = none := by
  cases hb : e.b with
  | none => rfl
  | some b =>
    exfalso
    simp only [Ends.labOk, numOk, hb, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hl
    obtain ⟨⟨-, ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩⟩, -⟩ := hl
    have h4 := h3 (b - (fnSec i).N) (by omega)
    rw [Nat.add_sub_cancel' h1] at h4
    have h5 := List.all_eq_true.1 h b (List.mem_range.2 (by rw [← fnSec_card hi]; exact h2))
    rw [h4] at h5
    simp at h5

@@if squares@@
/-- A label that passes the check for a squared numerator has the digit `4`. -/
theorem noSquare_of_squareOk {i : ℕ} (hi : i < @@NF@@) {R : ℕ} {e : Lab}
    (hl : squareOk (fnSec i) 4 R (fnKey i) e = true) : noSquare i = false := by
  rw [Bool.eq_false_iff]
  intro h
  cases hb : e.b with
  | none => simp [squareOk, hb] at hl
  | some b =>
    simp only [squareOk, squareLines, hb, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hl
    obtain ⟨⟨⟨⟨-, ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hl
    have h4 := h3 (b - (fnSec i).N) (by omega)
    rw [Nat.add_sub_cancel' h1] at h4
    have h5 := List.all_eq_true.1 h b (List.mem_range.2 (by rw [← fnSec_card hi]; exact h2))
    rw [h4] at h5
    simp at h5

/-- A label that passes the check for at most one numerator has no digit `4`. -/
theorem noSquare_of_labOk {i : ℕ} (hi : i < @@NF@@) {R : ℕ} {e : Lab}
    (hl : Ends.labOk (fnSec i) 4 R (fnKey i) e = true) : noSquare i = true := by
  simp only [noSquare, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro a ha
  refine Bool.eq_false_iff.2 fun h => ?_
  replace h := Nat.eq_of_beq_eq_true h
  by_cases hN : a < (fnSec i).N
  · have h1 := (checked_line hl ⟨a, hN⟩).1
    simp only [h] at h1
    omega
  have hM : a - (fnSec i).N < (fnSec i).M := by have := fnSec_card hi; omega
  have hs : (fnSec i).N + (a - (fnSec i).N) = a := Nat.add_sub_cancel' (not_lt.1 hN)
  simp only [Ends.labOk, Bool.and_eq_true] at hl
  have h2 := hl.1.2
  cases he : e.b with
  | none =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.2 _ hM
    rw [hs, h] at h3
    omega
  | some b =>
    simp only [numOk, he, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq] at h2
    have h3 := h2.1.1.1.1.1.2 _ hM
    rw [hs, h] at h3
    cases h4 : Nat.beq a b <;> simp [h4] at h3

/-- The check of a function without a squared numerator is the one for at most one numerator. -/
theorem ShellFn.labOk_of_noSquare {i : ℕ} (f : ShellFn i) (hi : i < @@NF@@) (h : noSquare i = true) :
    ∃ e : Lab, Ends.labOk (fnSec i) 4 (fnRank i) (fnKey i) e = true := by
  obtain ⟨e, he | he⟩ := f.lab
  · exact ⟨e, he⟩
  · exact absurd h (by rw [noSquare_of_squareOk hi he]; decide)

/-- The check of a function with a squared numerator is the one for a squared numerator. -/
theorem ShellFn.squareOk_of_square {i : ℕ} (f : ShellFn i) (hi : i < @@NF@@)
    (h : noSquare i = false) :
    ∃ e : Lab, squareOk (fnSec i) 4 (fnRank i) (fnKey i) e = true := by
  obtain ⟨e, he | he⟩ := f.lab
  · exact absurd (noSquare_of_labOk hi he) (by rw [h]; decide)
  · exact ⟨e, he⟩

/-- The check of a certificate `e` for the function `i`, in the family `k` of the list `secs'`,
@@else@@
/-- The check of a certificate `e` for the function `i`, in the family `k` of the list `secs'`,
@@fi@@
whose lines are those of the family of the function after the shift `s`. -/
def shellBndRow (secs' : List Sec) (i k : ℕ) (s : List ℤ) (e : FastLab Unit) : Bool :=
  let S := (⟨4, -1, 0, secs'⟩ : Prob).sec k
  Nat.beq (e.key / 16 ^ 14) k && Nat.blt i @@NF@@ && fnConv i && noNum i &&
    Nat.beq (fnSec i).N S.N && Nat.beq (S.N + S.M) 14 &&
    ((List.range 14).all fun a => Nat.beq (dgt (fnKey i) a) (dgt e.key a)) &&
    moveOk (fnSec i) S 4 (fnKey i) s && plainF ⟨4, -1, 0, secs'⟩ 14 k 1 1000 e

/-- **The bound on the mass shell** from a certificate. -/
theorem shellBnd_of_row {secs' : List Sec} {i k : ℕ} (s : List ℤ) (e : FastLab Unit)
    (hs : (⟨4, -1, 0, secs'⟩ : Prob).Shell k 0 1)
    (h : shellBndRow secs' i k s e = true) : ShellBnd i e.B := by
  simp only [shellBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range] at h
@@if squares@@
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi (noSquare_of_noNum h2)
@@else@@
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hi⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.lab
@@fi@@
  intro t ht
  obtain ⟨h8, h9⟩ := le_of_shift (fam_fn hi) hl (b_none hi h2 hl) hs h3 h4 h0 h5 h6
    (by norm_num) one_pos (by norm_num) h7 f.lim ht
  exact (abs_fnT_le_fnL i t).trans (by rwa [abs_of_nonneg h8])

/-- The check of a certificate for a function that does not converge on the mass shell: the powers
of the electrons `a` and `b` are lowered by one half. -/
def edgeBndRow (i a b : ℕ) (e : FastLab Unit) : Bool :=
  Nat.blt i @@NF@@ && !fnConv i && Nat.beq e.key (fnKey i) &&
    pairOk probAllShell 14 (e.key / 16 ^ 14) 1 1000 e a b

/-- **The bound near the mass shell** from a certificate. -/
theorem edgeBnd_of_row {i : ℕ} (a b : ℕ) (e : FastLab Unit) (h : edgeBndRow i a b e = true) :
    EdgeBnd i e.B := by
  simp only [edgeBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := edgeFn hi h1
  obtain ⟨den, es, hl⟩ := f.edge
  have fam := fam_fn hi
  obtain ⟨h4, h5⟩ := antitone_edge 4 _ _ 14 1 _ _ den es fam hl (fnL i) f.lim
  have h6 (t : ℝ) (h7 : 0 < t) (h8 : t ≤ 1) : t * fnL i t ≤ e.B := by
    rw [← h2] at fam hl
    refine mul_le_of_half 4 _ _ 14 1 _ den es 1 1000 e a b fam ?_ (by norm_num) (by norm_num) h3
      (fnL i) ?_ t h7 h8
    · rw [h2]
      rw [h2] at hl
      exact hl
    · rw [h2]
      exact f.lim
  refine ⟨fun t h7 h8 => ?_, fun t h7 => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (abs_fnT_le_fnL i t) h7.le).trans ?_
    rw [abs_of_nonneg (h5 t h7)]
    exact h6 t h7 h8
  · have h8 := one_pos.trans_le h7
    refine (abs_fnT_le_fnL i t).trans ?_
    rw [abs_of_nonneg (h5 t h8)]
    refine (h4 (mem_Ioi.2 one_pos) (mem_Ioi.2 h8) h7).trans ?_
    simpa using h6 1 one_pos le_rfl

@@if squares@@
/-- The check of a certificate for a function with a numerator. -/
def numBndRow (i : ℕ) (e : FastLab NumOne) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && noSquare i &&
    oneOkF probAllShell 14 (e.key / 16 ^ 14) 1 1000 e

/-- **The bound of a function with a numerator** from a certificate. -/
theorem numBnd_of_row {i : ℕ} (e : FastLab NumOne) (h : numBndRow i e = true) : NumBnd i e.B := by
  simp only [numBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, h4⟩, h3⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi h4
  intro t ht
  have fam := fam_fn hi
  refine (abs_fnT_le_fnL i t).trans ?_
  refine abs_le_shell 4 (hosts ++ endHosts) (e.key / 16 ^ 14) 14 1 (fnRank i) l 1 1000 e ?_ ?_
    (by norm_num) (by norm_num) h3 (fnL i) ?_ t ht
  · rw [h2]
    exact fam
  · rw [h2]
    exact hl
  · rw [h2]
    exact f.lim

/-- The check of a certificate for a function with a numerator, by the pairings alone. -/
def oneBndRow (i : ℕ) (e : FastLab PAlt) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && noSquare i &&
    oneBoundOk probAllShell 14 (e.key / 16 ^ 14) 1 1000 e

/-- **The bound of a function with a numerator** from a certificate by the pairings alone. -/
theorem oneBnd_of_row {i : ℕ} (e : FastLab PAlt) (h : oneBndRow i e = true) : NumBnd i e.B := by
  simp only [oneBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, h4⟩, h3⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.labOk_of_noSquare hi h4
  intro t ht
  have fam := fam_fn hi
  refine (abs_fnT_le_fnL i t).trans ?_
  refine abs_le_one_of_pairings 4 (hosts ++ endHosts) (e.key / 16 ^ 14) 14 1 (fnRank i) l 1 1000 e ?_ ?_
    (by norm_num) (by norm_num) h3 (fnL i) ?_ t ht
  · rw [h2]
    exact fam
  · rw [h2]
    exact hl
  · rw [h2]
    exact f.lim

/-- The check of a certificate for a function with a squared numerator. -/
def squareBndRow (i : ℕ) (e : FastLab NumSquare) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && !noSquare i &&
    squareBoundOk probAllShell 14 (e.key / 16 ^ 14) 1 1000 e

/-- **The bound of a function with a squared numerator** from a certificate. -/
theorem squareBnd_of_row {i : ℕ} (e : FastLab NumSquare) (h : squareBndRow i e = true) :
    SquareBnd i e.B := by
  simp only [squareBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, h4⟩, h3⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.squareOk_of_square hi h4
  intro t ht
  have fam := fam_fn hi
  refine (abs_fnT_le_fnL i t).trans ?_
  refine abs_le_square 4 (hosts ++ endHosts) (e.key / 16 ^ 14) 14 1 (fnRank i) l 1 1000 e ?_ ?_
    (by norm_num) (by norm_num) h3 (fnL i) ?_ t ht
  · rw [h2]
    exact fam
  · rw [h2]
    exact hl
  · rw [h2]
    exact f.lim

/-- The check of a certificate for a function with a squared numerator without its regions, with the
numbers `vs` of the regions. -/
def squareBndFrame (i : ℕ) (e : FastLab NumSquare) (vs : List ℕ) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) && !noSquare i &&
    squareFrameOk probAllShell 14 (e.key / 16 ^ 14) e vs

/-- The check of a region `r` of a certificate, with its number `v`. -/
def squareBndRegion (e : FastLab NumSquare) (r : FastReg NumSquare) (v : ℕ) : Bool :=
  squareRegionOk probAllShell (e.key / 16 ^ 14) 1 1000 e r v

/-- **The bound of a function with a squared numerator** from a certificate, region by region. -/
theorem squareBnd_of_regions {i : ℕ} (e : FastLab NumSquare) (vs : List ℕ)
    (h : squareBndFrame i e vs = true)
    (hr : List.Forall₂ (fun r v => squareBndRegion e r v = true) e.rs vs) : SquareBnd i e.B := by
  rw [squareBndFrame, Bool.and_eq_true] at h
  refine squareBnd_of_row e ?_
  rw [squareBndRow, Bool.and_eq_true]
  exact ⟨h.1, squareBoundOk_of_regions h.2 hr⟩

@@else@@
/-- The check of a certificate for a function with a numerator. -/
def numBndRow (i : ℕ) (e : FastLab NumOne) : Bool :=
  Nat.blt i @@NF@@ && fnConv i && Nat.beq e.key (fnKey i) &&
    oneOkF probAllShell 14 (e.key / 16 ^ 14) 1 1000 e

/-- **The bound of a function with a numerator** from a certificate. -/
theorem numBnd_of_row {i : ℕ} (e : FastLab NumOne) (h : numBndRow i e = true) : NumBnd i e.B := by
  simp only [numBndRow, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := h
  have f := shellFn hi h1
  obtain ⟨l, hl⟩ := f.lab
  intro t ht
  have fam := fam_fn hi
  refine (abs_fnT_le_fnL i t).trans ?_
  refine abs_le_shell 4 (hosts ++ endHosts) (e.key / 16 ^ 14) 14 1 (fnRank i) l 1 1000 e ?_ ?_
    (by norm_num) (by norm_num) h3 (fnL i) ?_ t ht
  · rw [h2]
    exact fam
  · rw [h2]
    exact hl
  · rw [h2]
    exact f.lim

@@fi@@
/-! ### One form for all functions -/

/-- The power of `t` in the bound for `t ≤ 1`: one for a function that does not converge on the mass
shell. -/
def edgePow (i : ℕ) : ℕ := bif fnConv i then 0 else 1

@@if squares@@
/-- The power of `t` in the bound for `t ≥ 1`: one for a function with a numerator, two for a
function with a squared numerator. -/
def numPow (i : ℕ) : ℕ := bif noNum i then 0 else bif noSquare i then 1 else 2
@@else@@
/-- The power of `t` in the bound for `t ≥ 1`: one for a function with a numerator. -/
def numPow (i : ℕ) : ℕ := bif noNum i then 0 else 1
@@fi@@

/-- The bound `B` of the function `i` for all `t > 0`. -/
structure FnBnd (i B : ℕ) : Prop where
  near : ∀ t : ℝ, 0 < t → t ≤ 1 → t ^ edgePow i * |fnT i t| ≤ B
  far : ∀ t : ℝ, 1 ≤ t → |fnT i t| ≤ B * t ^ numPow i

variable {i B : ℕ}

/-- A bound may be multiplied by a power of `t` for `t ≥ 1`. -/
theorem le_mul_pow (B n : ℕ) {t : ℝ} (ht : 1 ≤ t) : (B : ℝ) ≤ B * t ^ n :=
  le_mul_of_one_le_right (Nat.cast_nonneg B) (one_le_pow₀ ht)

/-- The bound on the mass shell in the common form. -/
theorem ShellBnd.fnBnd (h : ShellBnd i B) : FnBnd i B where
  near t h0 h1 := (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans (h t h0.le)
  far t ht := (h t (zero_le_one.trans ht)).trans (le_mul_pow B _ ht)

/-- The bound near the mass shell in the common form. -/
theorem EdgeBnd.fnBnd (h : EdgeBnd i B) (hi : fnConv i = false) : FnBnd i B where
  near t h0 h1 := by
    rw [edgePow, hi, Bool.cond_false, pow_one]
    exact h.1 t h0 h1
  far t ht := (h.2 t ht).trans (le_mul_pow B _ ht)

@@if squares@@
/-- The bound of a function with a numerator in the common form. -/
theorem NumBnd.fnBnd (h : NumBnd i B) (hi : noNum i = false) (hs : noSquare i = true) :
    FnBnd i B where
  near t h0 h1 := by
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans
      ((h t h0.le).trans ?_)
    rw [max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
  far t ht := by
    rw [numPow, hi, hs, Bool.cond_false, Bool.cond_true, pow_one]
    exact (h t (zero_le_one.trans ht)).trans (mul_le_mul_of_nonneg_left
      (max_le ht (abs_le.2 ⟨by linarith, by linarith⟩)) (Nat.cast_nonneg B))

/-- The bound of a function with a squared numerator in the common form. -/
theorem SquareBnd.fnBnd (h : SquareBnd i B) (hs : noSquare i = false) : FnBnd i B where
  near t h0 h1 := by
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans
      ((h t h0.le).trans ?_)
    rw [max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), one_pow, mul_one]
  far t ht := by
    have hn : noNum i = false := by
      cases hn : noNum i with
      | false => rfl
      | true => rw [noSquare_of_noNum hn] at hs; exact absurd hs (by decide)
    rw [numPow, hn, hs, Bool.cond_false, Bool.cond_false]
    exact (h t (zero_le_one.trans ht)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
        (max_le ht (abs_le.2 ⟨by linarith, by linarith⟩)) 2) (Nat.cast_nonneg B))

@@else@@
/-- The bound of a function with a numerator in the common form. -/
theorem NumBnd.fnBnd (h : NumBnd i B) (hi : noNum i = false) : FnBnd i B where
  near t h0 h1 := by
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1)).trans
      ((h t h0.le).trans ?_)
    rw [max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
  far t ht := by
    rw [numPow, hi, Bool.cond_false, pow_one]
    exact (h t (zero_le_one.trans ht)).trans (mul_le_mul_of_nonneg_left
      (max_le ht (abs_le.2 ⟨by linarith, by linarith⟩)) (Nat.cast_nonneg B))

@@fi@@
/-- **The bound on a finite interval** `[1, T]`. -/
theorem FnBnd.le_on (h : FnBnd i B) {t T : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ T) :
    |fnT i t| ≤ B * T ^ numPow i :=
  (h.far t h1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1) h2 _)
    (Nat.cast_nonneg B))

end @@NS@@
