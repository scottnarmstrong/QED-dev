/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import QED.Algebra.RowCert.LabelNullTerm
public import QED.FourLoop.LoopB.ExtraRows

/-!
# Elimination with packed forms

A linear form in the first `N` columns with polynomials in `x` as coefficients is stored as one
natural number: the coefficient of `x ^ a` in the column `i` is the digit `D * i + a` in the base
`2 ^ B`, plus `2 ^ c`. A combination of such forms, with polynomials as multipliers, is one identity
of integers with one product for each form. So a further function that is a combination of the first
`N` functions costs one product where it is used, and not one for each of its coefficients.

* `Lay`, `Lay.of`, `Lay.ok`: the layout of the digits and its test;
* `Lay.form`: the form which is stored as a number;
* `PRow`, `PRow.form`: a row: one further column with its coefficient, and a stored form;
* `cancel`: the test that the further columns cancel;
* `packOk`, `packOk_sound`: **the test that a multiple of a row is a combination** of a sparse form
  and of rows;
* `packNum`: the stored number of such a row, if it is not written in the text;
* `PStep`, `packStepsOk`: the steps of an elimination, each from one form and earlier rows, and
  their test;
* `stepBad`: the zeros of the factors of the steps, a finite set;
* `steps_vanish`: **the rows of all steps tend to zero** if the sparse forms do.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset Filter Topology Matrix
open QED.Algebra.RowCert (sum_map_range sum_slot sideVal)
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg
open QED.FourLoop.SetThree.Num (toFour Small)
open QED.FourLoop.LoopB.Families (slopeSide seedsOk)

noncomputable section

/-! ### The layout -/

/-- **The layout of a stored form**: `N` columns with `D` digits each in the base `2 ^ B`, of which
the first `d` are in use. The number `b` has the digit `2 ^ c` at the places in use, and the mask
`M` the digit `2 ^ (c + 1) - 1`. -/
structure Lay where
  B : ℕ
  D : ℕ
  N : ℕ
  d : ℕ
  c : ℕ
  b : ℕ
  M : ℕ

/-- **The test of the layout**, once for all rows. -/
def Lay.ok (Y : Lay) : Bool :=
  Nat.ble Y.d Y.D && (Nat.blt Y.b (Nat.pow (Nat.pow 2 Y.B) (Nat.mul Y.D Y.N)) &&
    (Nat.blt Y.M (Nat.pow (Nat.pow 2 Y.B) (Nat.mul Y.D Y.N)) &&
      (List.range (Nat.mul Y.D Y.N)).all fun k => bif Nat.blt (Nat.mod k Y.D) Y.d then
        Nat.beq (slot Y.B Y.b k) (Nat.pow 2 Y.c) &&
          Nat.beq (Nat.succ (slot Y.B Y.M k)) (Nat.pow 2 (Nat.succ Y.c))
      else Nat.beq (slot Y.B Y.b k) 0 && Nat.beq (slot Y.B Y.M k) 0))

/-- The number with the digit `1` at the places in use. -/
def Lay.ones (B D N d : ℕ) : ℕ :=
  Nat.mul (Nat.div (Nat.pred (Nat.pow 2 (Nat.mul B d))) (Nat.pred (Nat.pow 2 B)))
    (Nat.div (Nat.pred (Nat.pow 2 (Nat.mul B (Nat.mul D N)))) (Nat.pred (Nat.pow 2 (Nat.mul B D))))

/-- The layout with these numbers. -/
def Lay.of (B D N d c : ℕ) : Lay :=
  ⟨B, D, N, d, c, Nat.mul (Lay.ones B D N d) (Nat.pow 2 c),
    Nat.mul (Lay.ones B D N d) (Nat.pred (Nat.pow 2 (Nat.succ c)))⟩

/-- The coefficient of `x ^ a` in the column `i`. -/
def Lay.dig (Y : Lay) (m i a : ℕ) : ℤ := (slot Y.B m (Y.D * i + a) : ℤ) - 2 ^ Y.c

/-- The coefficient of the column `i`. -/
def Lay.poly (Y : Lay) (m i : ℕ) : List ℤ := (List.range Y.d).map (Y.dig m i)

/-- **The form which is stored as `m`.** -/
def Lay.form (Y : Lay) (m : ℕ) : Form := (List.range Y.N).map fun i => (i, Y.poly m i)

/-- The number `m` has digits in the places of the layout only. -/
def Lay.fit (Y : Lay) (m : ℕ) : Bool := Nat.beq (Nat.land m Y.M) m

/-- The number `m` as an integer with signed digits. -/
def Lay.val (Y : Lay) (m : ℕ) : ℤ := Int.sub (Int.ofNat m) (Int.ofNat Y.b)

theorem evZ_map_range (X : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    evZ X ((List.range n).map f) = ∑ a ∈ range n, f a * X ^ a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, evZ_cons, ih, sum_range_succ',
      mul_sum, pow_zero, mul_one, add_comm]
    exact congrArg (· + f 0) (sum_congr rfl fun a _ => by
      simp only [Function.comp_apply]
      ring)

theorem sum_range_mul_add (F : ℕ → ℤ) (D : ℕ) : ∀ n,
    ∑ k ∈ range (D * n), F k = ∑ i ∈ range n, ∑ a ∈ range D, F (D * i + a)
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, sum_range_add, sum_range_mul_add F D n, sum_range_succ]

variable {Y : Lay} {m : ℕ}

/-- The digits of the layout and of a number that fits. -/
theorem Lay.digits (h : Y.ok = true) (hm : Y.fit m = true) :
    Y.d ≤ Y.D ∧ (Y.val m = ∑ i ∈ range Y.N, ∑ a ∈ range Y.d,
      Y.dig m i a * ((2 ^ Y.B : ℕ) : ℤ) ^ (Y.D * i + a)) ∧
        ∀ i < Y.N, ∀ a < Y.d, (Y.dig m i a).natAbs ≤ 2 ^ Y.c := by
  simp only [Lay.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 : Y.d ≤ Y.D := Nat.le_of_ble_eq_true h1
  have h2 : Y.b < (2 ^ Y.B) ^ (Y.D * Y.N) := Nat.blt_eq.mp h2
  have h3 : Y.M < (2 ^ Y.B) ^ (Y.D * Y.N) := Nat.blt_eq.mp h3
  have hm : m &&& Y.M = m := Nat.eq_of_beq_eq_true hm
  have hle (k : ℕ) : slot Y.B m k ≤ slot Y.B Y.M k := by
    conv_lhs => rw [← hm, QED.Algebra.RowCert.slot_land]
    exact Nat.and_le_right
  have hlt : m < (2 ^ Y.B) ^ (Y.D * Y.N) := (hm ▸ Nat.and_le_right).trans_lt h3
  have hk {i a : ℕ} (hi : i < Y.N) (ha : a < Y.D) :
      Y.D * i + a < Y.D * Y.N ∧ (Y.D * i + a) % Y.D = a := by
    refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩
    calc Y.D * i + a < Y.D * (i + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ Y.D * Y.N := Nat.mul_le_mul_left _ hi
  have use {i a : ℕ} (hi : i < Y.N) (ha : a < Y.d) :
      slot Y.B Y.b (Y.D * i + a) = 2 ^ Y.c ∧ slot Y.B Y.M (Y.D * i + a) + 1 = 2 ^ (Y.c + 1) := by
    obtain ⟨h5, h6⟩ := hk hi (ha.trans_le h1)
    have h7 := h4 _ h5
    have h8 : Nat.blt (Nat.mod (Y.D * i + a) Y.D) Y.d = true :=
      Nat.blt_eq.mpr (h6.trans_lt ha)
    rw [h8, Bool.cond_true, Bool.and_eq_true] at h7
    exact ⟨Nat.eq_of_beq_eq_true h7.1, Nat.eq_of_beq_eq_true h7.2⟩
  have not {i a : ℕ} (hi : i < Y.N) (ha : a < Y.D) (ha' : Y.d ≤ a) :
      slot Y.B Y.b (Y.D * i + a) = 0 ∧ slot Y.B m (Y.D * i + a) = 0 := by
    obtain ⟨h5, h6⟩ := hk hi ha
    have h7 := h4 _ h5
    have h8 : Nat.blt (Nat.mod (Y.D * i + a) Y.D) Y.d = false :=
      Bool.eq_false_iff.2 fun h => absurd (Nat.blt_eq.mp h) (not_lt.2 (ha'.trans_eq h6.symm))
    rw [h8, Bool.cond_false, Bool.and_eq_true] at h7
    exact ⟨Nat.eq_of_beq_eq_true h7.1,
      Nat.le_zero.1 ((hle _).trans (Nat.eq_of_beq_eq_true h7.2).le)⟩
  refine ⟨h1, ?_, fun i hi a ha => ?_⟩
  · have e (v : ℕ) (hv : v < (2 ^ Y.B) ^ (Y.D * Y.N)) : (v : ℤ) =
        ∑ k ∈ range (Y.D * Y.N), (slot Y.B v k : ℤ) * ((2 ^ Y.B : ℕ) : ℤ) ^ k := by
      have := sum_slot Y.B v (Y.D * Y.N)
      rw [Nat.mod_eq_of_lt hv] at this
      conv_lhs => rw [← this]
      push_cast
      rfl
    change (m : ℤ) - (Y.b : ℤ) = _
    rw [e m hlt, e Y.b h2, ← sum_sub_distrib, sum_range_mul_add]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
    have h5 : ∑ a ∈ range r, ((slot Y.B m (Y.D * i + (Y.d + a)) : ℤ) *
        ((2 ^ Y.B : ℕ) : ℤ) ^ (Y.D * i + (Y.d + a)) - (slot Y.B Y.b (Y.D * i + (Y.d + a)) : ℤ) *
          ((2 ^ Y.B : ℕ) : ℤ) ^ (Y.D * i + (Y.d + a))) = 0 := sum_eq_zero fun a ha => by
      have := mem_range.1 ha
      obtain ⟨h6, h7⟩ := not hi (a := Y.d + a) (by omega) (by omega)
      rw [h6, h7]
      simp
    conv_lhs => rw [hr, sum_range_add]
    rw [← hr, h5, add_zero]
    refine sum_congr rfl fun a ha => ?_
    rw [(use hi (mem_range.1 ha)).1, Lay.dig]
    push_cast
    ring
  · obtain ⟨-, h6⟩ := use hi ha
    have h7 := hle (Y.D * i + a)
    have h8 : 2 ^ (Y.c + 1) = 2 * 2 ^ Y.c := by rw [pow_succ, mul_comm]
    rw [Lay.dig]
    have h9 : ((2 : ℤ) ^ Y.c) = ((2 ^ Y.c : ℕ) : ℤ) := by push_cast; rfl
    rw [h9]
    omega

/-- **The number of a form is its value** at `x = 2 ^ B`, with `2 ^ (B * D * i)` for the column
`i`. -/
theorem Lay.valZ_form (h : Y.ok = true) (hm : Y.fit m = true) :
    (Y.form m).valZ ((2 ^ Y.B : ℕ) : ℤ) (Y.B * Y.D) = Y.val m := by
  rw [Form.valZ_eq, Form.sum, Lay.form, List.map_map, sum_map_range, (Lay.digits h hm).2.1]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Lay.poly]
  rw [evZ_map_range, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc]
  refine congrArg _ ?_
  push_cast
  ring

theorem absSum_map_range (f : ℕ → ℤ) (C n : ℕ) (h : ∀ a < n, (f a).natAbs ≤ C) :
    absSum ((List.range n).map f) ≤ n * C := by
  induction n generalizing f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, absSum_cons, Nat.succ_mul, add_comm]
    exact Nat.add_le_add (ih _ fun a ha => h _ (by omega)) (h 0 (Nat.succ_pos n))

/-- The columns of a stored form are bounded, each for itself. -/
theorem Lay.absSum_col (h : Y.ok = true) (hm : Y.fit m = true) (j : ℕ) :
    absSum ((Y.form m).col j) ≤ Y.d * 2 ^ Y.c := by
  have key : ∀ l : List ℕ, l.Nodup → (∀ i ∈ l, i < Y.N) →
      absSum (Form.col (l.map fun i => (i, Y.poly m i)) j) ≤
        if j ∈ l then Y.d * 2 ^ Y.c else 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ => Nat.zero_le _
    | cons i l ih =>
      intro h1 h2
      obtain ⟨h3, h4⟩ := List.nodup_cons.1 h1
      have h5 := ih h4 fun i hi => h2 i (List.mem_cons_of_mem _ hi)
      change absSum (if i = j then addL (Y.poly m i) (Form.col (l.map _) j) else
        Form.col (l.map _) j) ≤ _
      by_cases hj : i = j
      · subst hj
        rw [ite_eq_right h3] at h5
        rw [ite_eq_left rfl, ite_eq_left List.mem_cons_self]
        have h6 := absSum_map_range (Y.dig m i) (2 ^ Y.c) Y.d
          ((Lay.digits h hm).2.2 i (h2 i List.mem_cons_self))
        exact (absSum_addL_le _ _).trans (Nat.add_le_add h6 h5)
      · rw [ite_eq_right hj]
        refine h5.trans ?_
        split_ifs with h6 h7
        · exact le_rfl
        · exact absurd (List.mem_cons_of_mem _ h6) h7
        · exact Nat.zero_le _
        · exact le_rfl
  refine (key _ List.nodup_range fun i hi => List.mem_range.1 hi).trans ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-! ### The test -/

/-- **A row**: the column `col` with the coefficient `a`, and the form which is stored as `m`. -/
structure PRow where
  col : ℕ
  a : List ℤ
  m : ℕ

/-- The row as a form. -/
def PRow.form (Y : Lay) (r : PRow) : Form := (r.col, r.a) :: Y.form r.m

/-- The value at `X` of the positive part of a polynomial. -/
def evP (X : ℕ) (l : List ℤ) : ℕ :=
  List.rec 0 (fun c _ ih => Nat.add (Int.toNat c) (Nat.mul X ih)) l

/-- The value at `X` of the negative part of a polynomial, without the sign. -/
def evM (X : ℕ) (l : List ℤ) : ℕ :=
  List.rec 0 (fun c _ ih => Nat.add (Int.toNat (Int.neg c)) (Nat.mul X ih)) l

theorem evP_sub_evM (X : ℕ) (l : List ℤ) : (evP X l : ℤ) - evM X l = evZ X l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change ((c.toNat + X * evP X l : ℕ) : ℤ) - ((-c).toNat + X * evM X l : ℕ) = _
    rw [evZ_cons, ← ih]
    have := Int.toNat_sub_toNat_neg c
    push_cast at this ⊢
    linear_combination this

/-- The sum of `v` of the multipliers times `w` of the rows. -/
def sumN (v : List ℤ → ℕ) (w : PRow → ℕ) (u : List (List ℤ × PRow)) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.mul (v q.1) (w q.2)) ih) u

/-- The sum of `v` of the multipliers. -/
def sumV (v : List ℤ → ℕ) (u : List (List ℤ × PRow)) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (v q.1) ih) u

/-- **The sum of the multipliers times the stored numbers**, with one product of natural numbers for
each sign of a multiplier. -/
def packVal (Y : Lay) (X : ℕ) (u : List (List ℤ × PRow)) : ℤ :=
  Int.sub (Int.subNatNat (sumN (evP X) PRow.m u) (sumN (evM X) PRow.m u))
    (Int.mul (Int.subNatNat (sumV (evP X) u) (sumV (evM X) u)) (Int.ofNat Y.b))

theorem packVal_eq (X : ℕ) (u : List (List ℤ × PRow)) :
    packVal Y X u = (u.map fun q => evZ X q.1 * Y.val q.2.m).sum := by
  change Int.subNatNat _ _ - Int.subNatNat _ _ * (Y.b : ℤ) = _
  rw [Int.subNatNat_eq_coe, Int.subNatNat_eq_coe]
  induction u with
  | nil => simp [sumN, sumV]
  | cons q u ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← evP_sub_evM]
    change ((evP X q.1 * q.2.m + sumN (evP X) PRow.m u : ℕ) : ℤ) -
      (evM X q.1 * q.2.m + sumN (evM X) PRow.m u : ℕ) - (((evP X q.1 + sumV (evP X) u : ℕ) : ℤ) -
        (evM X q.1 + sumV (evM X) u : ℕ)) * Y.b = _ * ((q.2.m : ℤ) - (Y.b : ℤ)) + _
    push_cast
    ring

/-- The sum of the absolute values of the coefficients of the multipliers. -/
def mulAbs (u : List (List ℤ × PRow)) : ℕ := List.rec 0 (fun q _ ih => Nat.add (absSum q.1) ih) u

/-- The part of a form in the first `N` columns. -/
def lowPart (N : ℕ) (f : Form) : Form := f.filter fun q => Nat.blt q.1 N

/-- The part of a form in the other columns. -/
def highPart (N : ℕ) (f : Form) : Form := f.filter fun q => !Nat.blt q.1 N

/-- A term `m * a` of the column `col`. -/
structure PTerm where
  m : List ℤ
  col : ℕ
  a : List ℤ

/-- `k` for the first term of the column `c` in the list, and for the rest of the list. -/
def pick (c : ℕ) (w : List PTerm) : (PTerm → List PTerm → Bool) → Bool :=
  List.rec (motive := fun _ => (PTerm → List PTerm → Bool) → Bool) (fun _ => false)
    (fun t w ih k => bif Nat.beq t.col c then k t w else ih fun t' w' => k t' (t :: w')) w

/-- **The test that `L` times the form `f` and the terms `w` cancel**, with one term for each entry
of `f`. -/
def cancel (L : List ℤ) (f : Form) : List PTerm → Bool :=
  List.rec (motive := fun _ => List PTerm → Bool) (fun w => w.isEmpty)
    (fun q _ ih w => pick q.1 w fun t w' =>
      and (zeroL (addL (mulL L q.2) (mulL t.m t.a))) (ih w')) f

/-- The further columns of the row `r` with the factor `-g`, and of the rows `u`. -/
def further (r : PRow) (g : List ℤ) (u : List (List ℤ × PRow)) : List PTerm :=
  ⟨scaleL (-1) g, r.col, r.a⟩ :: u.map fun q => ⟨q.1, q.2.col, q.2.a⟩

/-- The sum of `v` of the coefficients times `2 ^ (E * j)` for the column `j`. -/
def shiftSum (v : List ℤ → ℕ) (E : ℕ) (f : Form) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.shiftLeft (v q.2) (Nat.mul E q.1)) ih) f

/-- The value of `L` times the part of `f` in the first columns. -/
def lowVal (Y : Lay) (X : ℕ) (L : List ℤ) (f : Form) : ℤ :=
  Int.mul (evZ (Int.ofNat X) L)
    (Int.subNatNat (shiftSum (evP X) (Nat.mul Y.B Y.D) (lowPart Y.N f))
      (shiftSum (evM X) (Nat.mul Y.B Y.D) (lowPart Y.N f)))

/-- **The test that `g` times the row `r` is `L` times the relation `f` plus the combination `u` of
rows.** The columns from `N` on have to cancel. The stored numbers have to fit. -/
def packOk (Y : Lay) (r : PRow) (g L : List ℤ) (f : Form) (u : List (List ℤ × PRow)) : Bool :=
  and (cancel L (highPart Y.N f) (further r g u))
    (and (Cmb.fits Y.D [(L, lowPart Y.N f)]) (and (Nat.ble (Nat.add g.length Y.d) Y.D)
      (and (u.all fun q => Nat.ble (Nat.add q.1.length Y.d) Y.D)
        (and (Nat.blt (Nat.add (Cmb.abs [(L, lowPart Y.N f)])
            (Nat.mul (Nat.add (mulAbs u) (absSum g)) (Nat.mul Y.d (Nat.pow 2 Y.c))))
              (Nat.pow 2 Y.B))
          (Int.beq' (Int.add (lowVal Y (Nat.pow 2 Y.B) L f) (packVal Y (Nat.pow 2 Y.B) u))
            (Int.mul (evZ (Int.ofNat (Nat.pow 2 Y.B)) g) (Y.val r.m)))))))

/-- **The number which `packOk` expects for a row.** A row can be defined with it, so that only the
multipliers are stored. -/
def packNum (Y : Lay) (g L : List ℤ) (f : Form) (u : List (List ℤ × PRow)) : ℕ :=
  Int.toNat (Int.add (Int.ofNat Y.b) (Int.ediv (Int.add (lowVal Y (Nat.pow 2 Y.B) L f)
    (packVal Y (Nat.pow 2 Y.B) u)) (evZ (Int.ofNat (Nat.pow 2 Y.B)) g)))

/-- The sum of the terms. -/
def termSum (x : ℝ) (V : ℕ → ℝ) (w : List PTerm) : ℝ :=
  (w.map fun t => evp t.m x * (evp t.a x * V t.col)).sum

theorem pick_sound {c : ℕ} (x : ℝ) (V : ℕ → ℝ) : ∀ {w : List PTerm}
    {k : PTerm → List PTerm → Bool}, pick c w k = true → ∃ t w', k t w' = true ∧ t.col = c ∧
      termSum x V w = evp t.m x * (evp t.a x * V c) + termSum x V w'
  | [], _, h => by exact absurd h Bool.false_ne_true
  | t :: w, k, h => by
    change (bif Nat.beq t.col c then k t w else pick c w fun t' w' => k t' (t :: w')) = true at h
    cases h1 : Nat.beq t.col c with
    | true =>
      rw [h1, Bool.cond_true] at h
      have h2 := Nat.eq_of_beq_eq_true h1
      exact ⟨t, w, h, h2, by rw [termSum, List.map_cons, List.sum_cons, h2, termSum]⟩
    | false =>
      rw [h1, Bool.cond_false] at h
      obtain ⟨t', w', h2, h3, h4⟩ := pick_sound x V h
      refine ⟨t', t :: w', h2, h3, ?_⟩
      rw [termSum, List.map_cons, List.sum_cons, ← termSum, h4, termSum, termSum, List.map_cons,
        List.sum_cons]
      ring

theorem cancel_sound {L : List ℤ} (x : ℝ) (V : ℕ → ℝ) : ∀ {f : Form} {w : List PTerm},
    cancel L f w = true → evp L x * f.sum (fun l => evp l x) V + termSum x V w = 0
  | [], [], _ => by simp [Form.sum, termSum]
  | [], _ :: _, h => by exact absurd h Bool.false_ne_true
  | q :: f, w, h => by
    obtain ⟨t, w', h1, h2, h3⟩ := pick_sound x V h
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h1
    have h6 := cancel_sound x V h5
    have h7 : evp L x * evp q.2 x + evp t.m x * evp t.a x = 0 := by
      rw [← evp_mulL, ← evp_mulL, ← evp_addL, evp_of_zeroL h4]
    rw [h3, Form.sum, List.map_cons, List.sum_cons]
    rw [Form.sum] at h6
    linear_combination h6 + V q.1 * h7

theorem lowVal_eq (X : ℕ) (L : List ℤ) (f : Form) :
    lowVal Y X L f = Cmb.valZ X (Y.B * Y.D) [(L, lowPart Y.N f)] := by
  have h (f : Form) : ((shiftSum (evP X) (Y.B * Y.D) f : ℕ) : ℤ) - shiftSum (evM X) (Y.B * Y.D) f =
      Form.valZ X (Y.B * Y.D) f := by
    induction f with
    | nil => rfl
    | cons q f ih =>
      change (((evP X q.2) <<< (Y.B * Y.D * q.1) + shiftSum (evP X) (Y.B * Y.D) f : ℕ) : ℤ) -
        ((evM X q.2) <<< (Y.B * Y.D * q.1) + shiftSum (evM X) (Y.B * Y.D) f : ℕ) =
          evZ X q.2 * ((2 ^ (Y.B * Y.D * q.1) : ℕ) : ℤ) + Form.valZ X (Y.B * Y.D) f
      rw [← ih, ← evP_sub_evM, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      push_cast
      ring
  change evZ X L * Int.subNatNat _ _ = evZ X L * Form.valZ X (Y.B * Y.D) (lowPart Y.N f) + 0
  rw [Int.subNatNat_eq_coe, add_zero]
  exact congrArg _ (h _)

/-- A combination with small columns whose value is zero vanishes. -/
theorem Cmb.sum_eq_zero {B D : ℕ} {c : Cmb} (hs : ∀ j, absSum (c.col j) < 2 ^ B)
    (hl : ∀ j, (c.col j).length ≤ D) (h : c.valZ ((2 ^ B : ℕ) : ℤ) (B * D) = 0) (x : ℝ)
    (V : ℕ → ℝ) : c.sum (fun l => evp l x) V = 0 := by
  obtain ⟨M, hM⟩ := c.exists_lt
  rw [Cmb.valZ_eq, Cmb.sum_eq (isEval_evZ _) hM] at h
  have h4 := digits_zero (Y := 2 ^ (B * D)) (by positivity) M
    (fun j => evZ ((2 ^ B : ℕ) : ℤ) (c.col j)) (fun j => ?_) h
  · rw [Cmb.sum_eq (isEval_evp x) hM]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [evp_of_zeroL (zeroL_of_evZ (hs j) (h4 j (Finset.mem_range.1 hj))), zero_mul]
  · have h5 := abs_evZ_lt (hs j)
    have h6 : (((2 ^ B : ℕ) : ℤ)) ^ (c.col j).length ≤ 2 ^ (B * D) := by
      rw [pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (hl j)
    change |evZ ((2 ^ B : ℕ) : ℤ) (c.col j)| < 2 ^ (B * D)
    linarith

/-- The stored forms of a combination. -/
def stored (Y : Lay) (r : PRow) (g : List ℤ) (u : List (List ℤ × PRow)) : Cmb :=
  (scaleL (-1) g, Y.form r.m) :: u.map fun q => (q.1, Y.form q.2.m)

theorem Cmb.valZ_append (X : ℤ) (E : ℕ) (c c' : Cmb) :
    Cmb.valZ X E (c ++ c') = c.valZ X E + c'.valZ X E := by
  induction c with
  | nil => exact (Int.zero_add _).symm
  | cons q c ih =>
    change evZ X q.1 * Form.valZ X E q.2 + Cmb.valZ X E (c ++ c') =
      evZ X q.1 * Form.valZ X E q.2 + Cmb.valZ X E c + _
    rw [ih, add_assoc]

theorem Cmb.sum_append {R : Type*} [CommRing R] (φ : List ℤ → R) (V : ℕ → R) (c c' : Cmb) :
    Cmb.sum φ V (c ++ c') = c.sum φ V + c'.sum φ V := by
  rw [Cmb.sum, List.map_append, List.sum_append, Cmb.sum, Cmb.sum]

/-- A bound for one column of a combination, from the columns of its forms. -/
theorem Cmb.absSum_col_le_sum (c : Cmb) (j : ℕ) :
    absSum (c.col j) ≤ (c.map fun q => absSum q.1 * absSum (Form.col q.2 j)).sum := by
  induction c with
  | nil => exact le_rfl
  | cons q c ih =>
    rw [List.map_cons, List.sum_cons]
    exact (absSum_addL_le _ _).trans (Nat.add_le_add (absSum_mulL_le _ _) ih)

theorem Cmb.sum_map_le_abs (c : Cmb) (j : ℕ) :
    (c.map fun q => absSum q.1 * absSum (Form.col q.2 j)).sum ≤ c.abs := by
  induction c with
  | nil => exact le_rfl
  | cons q c ih =>
    rw [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Form.absSum_col_le _ j)) ih

theorem sum_low_high (N : ℕ) (f : Form) (x : ℝ) (V : ℕ → ℝ) :
    f.sum (fun l => evp l x) V = (lowPart N f).sum (fun l => evp l x) V +
      (highPart N f).sum (fun l => evp l x) V := by
  induction f with
  | nil => simp [lowPart, highPart, Form.sum]
  | cons q f ih =>
    simp only [Form.sum, lowPart, highPart, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    cases Nat.blt q.1 N <;> simp [ih] <;> ring

theorem Lay.length_form {q : ℕ × List ℤ} (hq : q ∈ Y.form m) : q.2.length = Y.d := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
  simp [Lay.poly]

variable {r : PRow} {g L : List ℤ} {f : Form} {u : List (List ℤ × PRow)}

theorem absSum_neg (g : List ℤ) : absSum (scaleL (-1) g) = absSum g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    change Int.natAbs (-1 * c) + absSum (scaleL (-1) g) = Int.natAbs c + absSum g
    rw [ih, neg_one_mul, Int.natAbs_neg]

theorem length_neg (g : List ℤ) : (scaleL (-1) g).length = g.length := by
  induction g with
  | nil => rfl
  | cons c g ih => exact congrArg Nat.succ ih

theorem evZ_neg (X : ℤ) (g : List ℤ) : evZ X (scaleL (-1) g) = -evZ X g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    change evZ X (-1 * c :: scaleL (-1) g) = _
    rw [evZ_cons, evZ_cons, ih]
    ring

theorem stored_abs (h : Y.ok = true) (hr : Y.fit r.m = true) (hu : ∀ q ∈ u, Y.fit q.2.m = true)
    (j : ℕ) : ((stored Y r g u).map fun q => absSum q.1 * absSum (Form.col q.2 j)).sum ≤
      (mulAbs u + absSum g) * (Y.d * 2 ^ Y.c) := by
  have h1 : ((u.map fun q => (q.1, Y.form q.2.m)).map
      fun q => absSum q.1 * absSum (Form.col q.2 j)).sum ≤ mulAbs u * (Y.d * 2 ^ Y.c) := by
    induction u with
    | nil => exact Nat.zero_le _
    | cons q u ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons]
      change _ ≤ (absSum q.1 + mulAbs u) * _
      rw [Nat.add_mul]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (Lay.absSum_col h (hu q List.mem_cons_self) j))
        (ih fun q hq => hu q (List.mem_cons_of_mem _ hq))
  rw [stored, List.map_cons, List.sum_cons, Nat.add_mul, add_comm]
  dsimp only
  rw [absSum_neg]
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ (Lay.absSum_col h hr j))

theorem stored_valZ (h : Y.ok = true) (hr : Y.fit r.m = true)
    (hu : ∀ q ∈ u, Y.fit q.2.m = true) :
    (stored Y r g u).valZ ((2 ^ Y.B : ℕ) : ℤ) (Y.B * Y.D) =
      packVal Y (2 ^ Y.B) u - evZ ((2 ^ Y.B : ℕ) : ℤ) g * Y.val r.m := by
  have h1 : Cmb.valZ ((2 ^ Y.B : ℕ) : ℤ) (Y.B * Y.D) (u.map fun q => (q.1, Y.form q.2.m)) =
      packVal Y (2 ^ Y.B) u := by
    rw [packVal_eq, Cmb.valZ_eq, Cmb.sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    rw [Function.comp_apply, ← Lay.valZ_form h (hu q hq), Form.valZ_eq]
  change evZ _ (scaleL (-1) g) * Form.valZ _ _ (Y.form r.m) + Cmb.valZ _ _ (u.map _) = _
  rw [h1, Lay.valZ_form h hr, evZ_neg]
  ring

/-- **A row that passes the test is this combination** up to the factor `g`, for every `x` and
all values of the columns. -/
theorem packOk_sound (hY : Y.ok = true) (hr : Y.fit r.m = true) (hu : ∀ q ∈ u, Y.fit q.2.m = true)
    (h : packOk Y r g L f u = true) (x : ℝ) (V : ℕ → ℝ) :
    evp g x * (r.form Y).sum (fun l => evp l x) V = evp L x * f.sum (fun l => evp l x) V +
      (u.map fun q => evp q.1 x * (q.2.form Y).sum (fun l => evp l x) V).sum := by
  simp only [packOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1 := cancel_sound x V h1
  have h3 : g.length + Y.d ≤ Y.D := Nat.le_of_ble_eq_true h3
  have h5 : Cmb.abs [(L, lowPart Y.N f)] + (mulAbs u + absSum g) * (Y.d * 2 ^ Y.c) < 2 ^ Y.B :=
    Nat.blt_eq.mp h5
  have h6 : lowVal Y (2 ^ Y.B) L f + packVal Y (2 ^ Y.B) u =
      evZ ((2 ^ Y.B : ℕ) : ℤ) g * Y.val r.m := (Int.beq'_eq _ _).mp h6
  rw [lowVal_eq] at h6
  have hfit : Cmb.fits Y.D (stored Y r g u) = true := by
    rw [stored, Cmb.fits, List.all_cons, Bool.and_eq_true, List.all_map]
    refine ⟨?_, List.all_eq_true.2 fun q hq => ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le (by rw [length_neg]; omega),
        List.all_eq_true.2 fun p hp => Nat.ble_eq_true_of_le ?_⟩
      rw [Lay.length_form hp, length_neg]
      exact h3
    · have h7 : q.1.length + Y.d ≤ Y.D := Nat.le_of_ble_eq_true (List.all_eq_true.1 h4 q hq)
      rw [Function.comp_apply, Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le (by change q.1.length ≤ Y.D; omega),
        List.all_eq_true.2 fun p hp => Nat.ble_eq_true_of_le ?_⟩
      rw [Lay.length_form hp]
      exact h7
  have hz := Cmb.sum_eq_zero (B := Y.B) (D := Y.D)
    (c := [(L, lowPart Y.N f)] ++ stored Y r g u) (fun j => ?_) (Cmb.length_col_le ?_) ?_ x V
  · have e3 : evp (scaleL (-1) g) x = -evp g x := by
      rw [evp_scaleL]
      push_cast
      ring
    rw [Cmb.sum_append, stored, Cmb.sum, Cmb.sum] at hz
    rw [termSum, further] at h1
    rw [sum_low_high Y.N f]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, e3, List.map_nil,
      List.sum_nil, add_zero] at hz h1
    simp only [PRow.form, Form.sum, List.map_cons, List.sum_cons, mul_add] at hz h1 ⊢
    rw [List.sum_map_add]
    linarith
  · refine (Cmb.absSum_col_le_sum _ j).trans_lt ?_
    rw [List.map_append, List.sum_append]
    exact (Nat.add_le_add (Cmb.sum_map_le_abs _ j) (stored_abs hY hr hu j)).trans_lt h5
  · rw [Cmb.fits, List.all_append, Bool.and_eq_true]
    exact ⟨h2, hfit⟩
  · rw [Cmb.valZ_append, stored_valZ hY hr hu, ← h6]
    ring

/-! ### The steps of an elimination -/

variable {bad : Finset ℝ}

/-- A list of coefficients as a polynomial. -/
def listPoly : List ℤ → Polynomial ℝ
  | [] => 0
  | c :: l => .C (c : ℝ) + .X * listPoly l

theorem eval_listPoly (l : List ℤ) (x : ℝ) : (listPoly l).eval x = evp l x := by
  induction l with
  | nil => simp [listPoly, evp]
  | cons c l ih => simp [listPoly, ih, evp]

theorem listPoly_ne {l : List ℤ} (h : zeroL l = false) : listPoly l ≠ 0 := by
  induction l with
  | nil => exact absurd h (by decide)
  | cons c l ih =>
    intro h0
    have h1 : (c : ℝ) = 0 := by simpa [listPoly] using congrArg (fun p => p.coeff 0) h0
    have h2 : listPoly l = 0 := by
      rw [listPoly, h1, Polynomial.C_0, zero_add] at h0
      exact (mul_eq_zero.1 h0).resolve_left Polynomial.X_ne_zero
    obtain rfl : c = 0 := by exact_mod_cast h1
    refine ih ?_ h2
    cases h3 : zeroL l with
    | false => rfl
    | true => exact absurd h (by rw [Bool.not_eq_false]; exact h3)

/-- **A row derived from a form and from earlier rows**, from the identity between them. The factor
`g` has no zeros outside `bad`. -/
theorem PRow.vanishes_of_eq {V : ℝ → ℝ → ℕ → ℝ}
    (hg : ∀ x : ℝ, 0 < x → x ∉ bad → evp g x ≠ 0)
    (h : ∀ (x : ℝ) (V : ℕ → ℝ), evp g x * (r.form Y).sum (fun l => evp l x) V =
      evp L x * f.sum (fun l => evp l x) V +
        (u.map fun q => evp q.1 x * (q.2.form Y).sum (fun l => evp l x) V).sum)
    (hf : f.Vanishes bad V) (hv : ∀ q ∈ u, (q.2.form Y).Vanishes bad V) :
    (r.form Y).Vanishes bad V := by
  have h1 : Small bad (fun d x => evp L x * f.sum (fun l => evp l x) (V d x) +
      (u.map fun q => evp q.1 x * (q.2.form Y).sum (fun l => evp l x) (V d x)).sum) := by
    intro x₀ h0 h1
    have h2 := (small_mul (continuous_evp L) hf x₀ h0 h1).add
      (QED.FourLoop.SetThree.Num.Small.list_sum
        (fun q hq => small_mul (continuous_evp q.1) (hv q hq)) x₀ h0 h1)
    rwa [add_zero] at h2
  intro x₀ h0 h2
  have h3 := (((continuous_evp g).tendsto x₀).inv₀ (hg x₀ h0 h2)).comp
    (tendsto_snd (f := toFour)) |>.mul (h1 x₀ h0 h2)
  rw [mul_zero] at h3
  have h4 : ∀ᶠ p : ℝ × ℝ in toFour ×ˢ 𝓝 x₀, evp g p.2 ≠ 0 :=
    (tendsto_snd (f := toFour)).eventually
      ((continuous_evp g).continuousAt.eventually_ne (hg x₀ h0 h2))
  refine h3.congr' ?_
  filter_upwards [h4] with p hp
  simp only [Function.comp_apply]
  rw [← h p.2 (V p.1 p.2), inv_mul_cancel_left₀ hp]

/-- **A step of the elimination**: `g` times the row is `L` times the form `f` plus the combination
`u` of rows of earlier steps, which have the numbers `v`. -/
structure PStep where
  row : PRow
  g : List ℤ
  L : List ℤ
  f : Form
  u : List (List ℤ × PRow)
  v : List ℕ

/-- The equality of two lists of integers. -/
def sameL (l : List ℤ) : List ℤ → Bool :=
  List.rec (fun l' => l'.isEmpty) (fun c _ ih l' =>
    List.rec (motive := fun _ => Bool) false (fun c' l' _ => and (Int.beq' c c') (ih l')) l') l

/-- The equality of two rows. -/
def PRow.same (r r' : PRow) : Bool :=
  and (Nat.beq r.col r'.col) (and (Nat.beq r.m r'.m) (sameL r.a r'.a))

/-- The rows of the combination `u` are those of the steps `v`, which are before the step `k`. -/
def sameRows (s : ℕ → PStep) (k : ℕ) (u : List (List ℤ × PRow)) : List ℕ → Bool :=
  List.rec (fun v => v.isEmpty) (fun q _ ih v =>
    List.rec (motive := fun _ => Bool) false (fun i v _ =>
      and (Nat.blt i k) (and (PRow.same q.2 (s i).row) (ih v))) v) u

theorem sameL_eq : ∀ {l l' : List ℤ}, sameL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by exact absurd h Bool.false_ne_true
  | _ :: _, [], h => by exact absurd h Bool.false_ne_true
  | c :: l, c' :: l', h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rw [(Int.beq'_eq _ _).mp h1, sameL_eq h2]

theorem PRow.same_eq {r r' : PRow} (h : r.same r' = true) : r = r' := by
  simp only [PRow.same, Bool.and_eq_true] at h
  obtain ⟨c, a, m⟩ := r
  obtain ⟨c', a', m'⟩ := r'
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : c = c' := Nat.eq_of_beq_eq_true h1
  obtain rfl : m = m' := Nat.eq_of_beq_eq_true h2
  obtain rfl : a = a' := sameL_eq h3
  rfl

theorem sameRows_get {s : ℕ → PStep} {k : ℕ} : ∀ {u : List (List ℤ × PRow)} {v : List ℕ},
    sameRows s k u v = true → ∀ q ∈ u, ∃ i < k, q.2 = (s i).row
  | [], _, _, _, hq => absurd hq List.not_mem_nil
  | _ :: _, [], h, _, _ => by exact absurd h Bool.false_ne_true
  | _ :: _, _ :: _, h, q', hq => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    obtain rfl | hq := List.mem_cons.1 hq
    · exact ⟨_, Nat.blt_eq.mp h1, PRow.same_eq h2⟩
    · exact sameRows_get h3 q' hq

/-- The test of the step `k`. The parts of the step are inserted as they are written, so that the
kernel finds the values again which it has computed for `packNum`. -/
def packStepOk (Y : Lay) (s : ℕ → PStep) (k : ℕ) : Bool :=
  PStep.rec (motive := fun _ => Bool) (fun r g L f u v => and (Y.fit r.m) (and (!zeroL g)
    (and (sameRows s k u v) (packOk Y r g L f u)))) (s k)

/-- The test of `n` steps from the step `a` on. -/
def packStepsOk (Y : Lay) (s : ℕ → PStep) (a n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => and (packStepOk Y s a) (ih (Nat.succ a))) n a

theorem packStepsOk_get {s : ℕ → PStep} : ∀ {n a : ℕ}, packStepsOk Y s a n = true →
    ∀ k, a ≤ k → k < a + n → packStepOk Y s k = true
  | 0, _, _, _, h1, h2 => absurd h2 (not_lt.2 h1)
  | n + 1, a, h, k, h1, h2 => by
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    obtain rfl | h1 := h1.eq_or_lt
    · exact h3
    · exact packStepsOk_get h4 k h1 (by omega)

/-- **The zeros of the factors** of the first `n` steps. -/
def stepBad (s : ℕ → PStep) (n : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range n).biUnion fun k => (listPoly (s k).g).roots.toFinset

theorem factor_ne {s : ℕ → PStep} {n k : ℕ} (hb : stepBad s n ⊆ bad) (hk : k < n)
    (h : zeroL (s k).g = false) {x : ℝ} (hx : x ∉ bad) : evp (s k).g x ≠ 0 := by
  classical
  intro h0
  refine hx (hb ?_)
  rw [stepBad, Finset.mem_biUnion]
  refine ⟨k, Finset.mem_range.2 hk, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (listPoly_ne h), Polynomial.IsRoot,
    eval_listPoly, h0]

/-- **The rows of all steps tend to zero** outside `bad` if the forms of the steps do. The set `bad`
contains the zeros of the factors of the steps, whether they are positive or not. -/
theorem steps_vanish {V : ℝ → ℝ → ℕ → ℝ} (hY : Y.ok = true) {s : ℕ → PStep} {n : ℕ}
    (hb : stepBad s n ⊆ bad) (hf : ∀ k < n, (s k).f.Vanishes bad V)
    (h : ∀ k < n, packStepOk Y s k = true) :
    ∀ k < n, ((s k).row.form Y).Vanishes bad V := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 := h k hk
    change (and (Y.fit (s k).row.m) (and (!zeroL (s k).g) (and (sameRows s k (s k).u (s k).v)
      (packOk Y (s k).row (s k).g (s k).L (s k).f (s k).u)))) = true at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨h1, h2, h3, h5⟩ := h1
    refine PRow.vanishes_of_eq (fun x _ hx => factor_ne hb hk (by simpa using h2) hx)
      (packOk_sound hY h1 (fun q hq => ?_) h5) (hf k hk) fun q hq => ?_
    · obtain ⟨i, hi, e⟩ := sameRows_get h3 q hq
      rw [e]
      exact ((Bool.and_eq_true _ _).mp (h i (hi.trans hk))).1
    · obtain ⟨i, hi, e⟩ := sameRows_get h3 q hq
      rw [e]
      exact ih i hi (hi.trans hk)

/-! ### Properties of the numbers in an interval -/

/-- The property `p` for the numbers from `a` to `b - 1`. -/
def Range (p : ℕ → Prop) (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → p k

theorem Range.one {p : ℕ → Prop} {a : ℕ} (h : p a) : Range p a (Nat.succ a) := fun k h1 h2 => by
  obtain rfl : k = a := by omega
  exact h

theorem Range.append {p : ℕ → Prop} {a b c : ℕ} (h : Range p a b) (h' : Range p b c) :
    Range p a c := fun k h1 h2 => (lt_or_ge k b).elim (h k h1) fun h3 => h' k h3 h2

theorem Range.of_steps {s : ℕ → PStep} {a n b : ℕ} (h : packStepsOk Y s a n = true)
    (e : Nat.beq (Nat.add a n) b = true) : Range (fun k => packStepOk Y s k = true) a b :=
  Nat.eq_of_beq_eq_true e ▸ packStepsOk_get h

end

end QED.FourLoop.LoopB.Passage
