/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedTest

/-!
# The test of a relation with its own columns

The expressions of a solution have many columns, but the relations of a group use only some of
them. So a test puts the entries of the expressions into places which belong to the group, and the
numbers of the kernel stay short. All expressions of a group are brought to one denominator, so
that a relation is a sum of these numbers with its own coefficients. This file has what such a test
needs besides the expressions, which are in `SolvedSigned.lean`.

* `digZ`: a polynomial from the digits of two numbers, its positive and its negative part;
* `keyed`: a number with a key, which does not change its value;
* `Form.at`, `Cmb.at`: a form and a combination with the columns at their places;
* `Cmb.sum_eq_zero_at`: a combination vanishes if its value at the places is zero.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

/-! ### Polynomials from two numbers -/

/-- The polynomial whose positive and negative parts have the digits of `p` and of `n`. -/
def digZ (B d p n : ℕ) : List ℤ :=
  (List.range d).map fun a => (slot B p a : ℤ) - (slot B n a : ℤ)

/-- The number with `d` digits `2 ^ h - 1`. -/
def digMask (B h d : ℕ) : ℕ := Nat.mul (Nat.pred (Nat.pow 2 h)) (onesN B d)

/-- The test that the digits of `v` are among those of the number `M`. -/
def inMask (M v : ℕ) : Bool := Nat.beq (Nat.land v M) v

/-- The sum of the digits, by one remainder. -/
def digSum (B v : ℕ) : ℕ := Nat.mod v (Nat.pred (Nat.pow 2 B))

/-- The test that `d` digits below `2 ^ h` have a sum below `2 ^ B - 1`. -/
def sumFits (B h d : ℕ) : Bool :=
  and (Nat.ble h B) (Nat.blt (Nat.mul d (Nat.pow 2 h)) (Nat.pred (Nat.pow 2 B)))

variable {N B d h E M : ℕ} {κ ι : ℕ → ℕ}

theorem inMask_spec {v : ℕ} (hs : sumFits B h d = true) (hv : inMask (digMask B h d) v = true) :
    (∀ k, slot B v k < 2 ^ h) ∧ ∑ k ∈ range d, slot B v k * (2 ^ B) ^ k = v ∧
      ∑ k ∈ range d, slot B v k = digSum B v := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hs
  have h1 : h ≤ B := Nat.le_of_ble_eq_true h1
  have h2 : d * 2 ^ h < 2 ^ B - 1 := Nat.blt_eq.mp h2
  obtain ⟨h3, h4⟩ := digsOk_spec h1 hv
  refine ⟨h3, h4, ?_⟩
  have h5 : ∑ k ∈ range d, slot B v k ≤ d * 2 ^ h := by
    calc _ ≤ ∑ _k ∈ range d, 2 ^ h := Finset.sum_le_sum fun k _ => (h3 k).le
      _ = _ := by simp
  refine (QED.Algebra.RowCert.sum_slot_mod ?_ (h5.trans_lt h2)).symm
  rw [← h4]
  exact (slot_of_sum d (fun k _ => (h3 k).trans_le (Nat.pow_le_pow_right two_pos h1)) rfl).1

theorem evZ_digZ {p n : ℕ} (hs : sumFits B h d = true) (hp : inMask (digMask B h d) p = true)
    (hn : inMask (digMask B h d) n = true) :
    evZ ((2 ^ B : ℕ) : ℤ) (digZ B d p n) = (p : ℤ) - n := by
  rw [digZ, evZ_map_range]
  have h1 := (inMask_spec hs hp).2.1
  have h2 := (inMask_spec hs hn).2.1
  conv_rhs => rw [← h1, ← h2]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem absSum_range_le (f : ℕ → ℤ) (g : ℕ → ℕ) (n : ℕ) (hf : ∀ a, (f a).natAbs ≤ g a) :
    absSum ((List.range n).map f) ≤ ∑ a ∈ range n, g a := by
  rw [absSum_eq, List.length_map, List.length_range]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  exact hf k

theorem absSum_digZ {p n : ℕ} (hs : sumFits B h d = true) (hp : inMask (digMask B h d) p = true)
    (hn : inMask (digMask B h d) n = true) :
    absSum (digZ B d p n) ≤ digSum B p + digSum B n := by
  rw [← (inMask_spec hs hp).2.2, ← (inMask_spec hs hn).2.2, ← Finset.sum_add_distrib]
  exact absSum_range_le _ _ _ fun a => by omega

theorem length_digZ (p n : ℕ) : (digZ B d p n).length = d := by simp [digZ]

/-- The entry `c` of a table that is one number, with 16 bits for each entry. -/
def dig16 (a c : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 16 c)) 65536

/-! ### Keys

The kernel keeps the values which it has found. Expressions that differ only in a large number
have the same key there, so that many of them make the search slow. For this reason the tests of
an entry have the number of its column as an argument, which does not change their value. -/

/-- The number `v`, written with the key `c`. -/
def keyed (c v : ℕ) : ℕ := Nat.add (Nat.mul c 0) v

theorem keyed_eq (c v : ℕ) : keyed c v = v := by simp [keyed]

/-! ### Columns at their places -/

/-- The columns of a form at their places. -/
def Form.at (κ : ℕ → ℕ) (f : Form) : Form := f.map fun u => (κ u.1, u.2)

theorem Form.sum_at {R : Type*} [CommRing R] (φ : List ℤ → R) (W : ℕ → R) (κ : ℕ → ℕ) (f : Form) :
    (f.at κ).sum φ W = f.sum φ fun c => W (κ c) := by
  rw [Form.at, Form.sum, List.map_map]
  rfl

theorem Form.abs_eq (f : Form) : f.abs = (f.map fun u => absSum u.2).sum := by
  induction f with
  | nil => rfl
  | cons u f ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem Form.abs_at (κ : ℕ → ℕ) (f : Form) : (f.at κ).abs = f.abs := by
  rw [Form.abs_eq, Form.abs_eq, Form.at, List.map_map]
  rfl

/-- The columns of a combination at their places. -/
def Cmb.at (κ : ℕ → ℕ) (c : Cmb) : Cmb := c.map fun q => (q.1, q.2.at κ)

theorem Cmb.abs_at (κ : ℕ → ℕ) (c : Cmb) : (c.at κ).abs = c.abs := by
  induction c with
  | nil => rfl
  | cons q c ih =>
    change absSum q.1 * (q.2.at κ).abs + (Cmb.at κ c).abs = absSum q.1 * q.2.abs + Cmb.abs c
    rw [ih, Form.abs_at]

/-- `ι` gives back every column of the combination. -/
def Cmb.back (κ ι : ℕ → ℕ) (c : Cmb) : Bool :=
  c.all fun q => q.2.all fun u => Nat.beq (ι (κ u.1)) u.1

theorem Cmb.sum_at {R : Type*} [CommRing R] {κ ι : ℕ → ℕ} {c : Cmb}
    (h : ∀ q ∈ c, ∀ u ∈ q.2, ι (κ u.1) = u.1) (φ : List ℤ → R) (V : ℕ → R) :
    (c.at κ).sum φ (fun j => V (ι j)) = c.sum φ V := by
  rw [Cmb.sum, Cmb.at, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  change φ q.1 * (q.2.at κ).sum φ _ = _
  rw [Form.sum_at]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun u hu => ?_))
  dsimp only
  rw [h q hq u hu]

theorem Cmb.fits_at {D : ℕ} {κ : ℕ → ℕ} {c : Cmb} (h : c.fits D = true) :
    (c.at κ).fits D = true := by
  simp only [Cmb.fits, Cmb.at, Form.at, List.all_map, List.all_eq_true, Function.comp_apply,
    Bool.and_eq_true] at h ⊢
  exact h

/-- The value of a combination with the columns at the places `κ`. -/
def Cmb.ev (X E : ℕ) (κ : ℕ → ℕ) (c : Cmb) : ℤ :=
  List.rec 0 (fun q _ ih => Int.add (Int.mul (evZ (Int.ofNat X) q.1)
    (List.rec 0 (fun u _ iu => Int.add (Int.mul (evZ (Int.ofNat X) u.2)
      (Int.ofNat (Nat.pow 2 (Nat.mul E (κ u.1))))) iu) q.2)) ih) c

theorem Cmb.ev_eq (X E : ℕ) (κ : ℕ → ℕ) (c : Cmb) :
    c.ev X E κ = c.sum (evZ X) fun j => ((2 : ℤ) ^ E) ^ κ j := by
  have h1 (f : Form) : (List.rec 0 (fun u _ iu => Int.add (Int.mul (evZ (Int.ofNat X) u.2)
      (Int.ofNat (Nat.pow 2 (Nat.mul E (κ u.1))))) iu) f : ℤ) =
        f.sum (evZ X) fun j => ((2 : ℤ) ^ E) ^ κ j := by
    induction f with
    | nil => rfl
    | cons u f ih =>
      rw [Form.sum, List.map_cons, List.sum_cons]
      refine congrArg₂ (· + ·) (congrArg _ ?_) ih
      change ((2 ^ (E * κ u.1) : ℕ) : ℤ) = _
      push_cast
      rw [pow_mul]
  induction c with
  | nil => rfl
  | cons q c ih =>
    rw [Cmb.sum, List.map_cons, List.sum_cons]
    exact congrArg₂ (· + ·) (congrArg _ (h1 q.2)) ih

/-- **A combination vanishes** if its value with the columns at the places `κ` is zero. -/
theorem Cmb.sum_eq_zero_at {B D : ℕ} {c : Cmb} (hb : ∀ q ∈ c, ∀ u ∈ q.2, ι (κ u.1) = u.1)
    (hf : c.fits D = true) (ha : c.abs < 2 ^ B)
    (h : c.sum (evZ ((2 ^ B : ℕ) : ℤ)) (fun j => ((2 : ℤ) ^ (B * D)) ^ κ j) = 0) (x : ℝ)
    (V : ℕ → ℝ) : c.sum (fun l => evp l x) V = 0 := by
  have h1 : (c.at κ).valZ ((2 ^ B : ℕ) : ℤ) (B * D) = 0 := by
    rw [Cmb.valZ_eq, Cmb.sum, Cmb.at, List.map_map, ← h, Cmb.sum]
    exact congrArg List.sum (List.map_congr_left fun q _ =>
      congrArg _ (Form.sum_at _ _ κ q.2))
  have h2 := Cmb.sum_eq_zero
    (fun j => (Cmb.absSum_col_le _ j).trans_lt ((Cmb.abs_at κ _).trans_lt ha))
    (Cmb.length_col_le (Cmb.fits_at hf)) h1 x fun j => V (ι j)
  rwa [Cmb.sum_at hb] at h2

end

end QED.FourLoop.LoopB.Passage
