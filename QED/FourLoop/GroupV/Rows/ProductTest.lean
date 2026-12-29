/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.NumberedLists
public import QED.FourLoop.LoopB.FormTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A sum of products of polynomials and linear forms is zero: a fast test

A linear form has polynomials with integer coefficients as its coefficients, and it is stored with
the numbers of its columns. Many identities between polynomials are tested at once as one identity
between forms, in which the number of the identity is the column.

* `Accumulator`, `addProduct`, `finalTest`: a sum of products is computed with three numbers, a
  bound and the two parts of its value at `X = 2 ^ B + 1`, with `(X ^ D) ^ j` for the column `j`.
  Both are odd: numbers with many zeros at the end are slow in the kernel, because they agree in
  their last digits;
* `products_eq_zero`: if the bound is smaller than `X` and the two parts agree, the sum is zero;
* `Proves`: what a computation with accumulators proves, also with a common factor of the products
  (`scaled`); `Proves.sum_eq_zero`: the sum of the products is zero;
* `formPart`, `productsPart`: the polynomials of one column of a form and of a sum of products;
* `matchingProducts`: the products of a stored column with the forms of the same number.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage.Packed (scaleL addL evp_addL evp_scaleL)
open QED.Algebra.RowCert (posI negI)
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-- One more product, if the form is not empty. -/
def consNonempty (m : List ℤ) (f : Form) (c : Cmb) : Cmb := List.rec c (fun _ _ _ => (m, f) :: c) f

/-! ### Accumulators -/

/-- What remains to be tested, for a bound and the two parts of the value. -/
abbrev Accumulator := ℕ → ℕ → ℕ → Bool

/-- The sum of the absolute values. -/
def sumAbs (l : List ℤ) : ℕ :=
  List.rec 0 (fun c _ ih => Nat.add (Int.rec (fun a => a) (fun a => Nat.succ a) c) ih) l

/-- The length. -/
def lengthOf (l : List ℤ) : ℕ := List.rec 0 (fun _ _ ih => Nat.succ ih) l

/-- The largest length in a form. -/
def formLength (f : Form) : ℕ := List.rec 0 (fun p _ ih => Nat.max (lengthOf p.2) ih) f

/-- The positive or the negative part of the value of a form, with `Y ^ j` for the column `j`. -/
def formValue (p : ℤ → ℕ) (X Y : ℕ) (f : Form) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.mul (evN p X q.2) (Nat.pow Y q.1)) ih) f

/-- One part of the value of a combination: the products of `p` with `p'` and of `n` with `n'`. -/
def productsValue (p n p' n' : ℤ → ℕ) (X Y : ℕ) (c : Cmb) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.add (Nat.mul (evN p X q.1) (formValue p' X Y q.2))
    (Nat.mul (evN n X q.1) (formValue n' X Y q.2))) ih) c

/-- One more product. -/
def addProduct (X D E : ℕ) (m : List ℤ) (f : Form) (k : Accumulator) : Accumulator := fun a P N =>
  and (Nat.ble (Nat.add (lengthOf m) (formLength f)) D) (bindN (evN posI X m) fun p =>
    bindN (evN negI X m) fun n =>
    k (Nat.add a (Nat.mul (sumAbs m) (Form.abs f)))
      (Nat.add P (Nat.add (Nat.mul p (formValue posI X E f)) (Nat.mul n (formValue negI X E f))))
      (Nat.add N (Nat.add (Nat.mul p (formValue negI X E f)) (Nat.mul n (formValue posI X E f)))))

/-- One more product, if the form is not empty. -/
def addNonempty (X D E : ℕ) (m : List ℤ) (f : Form) (k : Accumulator) : Accumulator :=
    List.rec k (fun _ _ _ => addProduct X D E m f k) f

/-- The test at the end. -/
def finalTest (X : ℕ) : Accumulator := fun a P N => and (Nat.blt a X) (Nat.beq P N)

/-- The test of a list of products. -/
def productsTest (X D E : ℕ) (c : Cmb) : Accumulator :=
    List.rec (finalTest X) (fun q _ ih => addProduct X D E q.1 q.2 ih) c

/-- The value of `sumAbs`. -/
private theorem sumAbs_eq (l : List ℤ) : sumAbs l = absSum l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change _ + sumAbs l = c.natAbs + absSum l
    rw [ih]
    cases c <;> rfl

/-- The value of `lengthOf`. -/
private theorem lengthOf_eq (l : List ℤ) : lengthOf l = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => exact congrArg Nat.succ ih

/-- The meaning of `formLength`. -/
private theorem length_le_of_formLength_le {f : Form} {n : ℕ} (h : formLength f ≤ n) :
    ∀ r ∈ f, r.2.length ≤ n := by
  induction f with
  | nil => simp
  | cons p f ih =>
    have h1 : max (lengthOf p.2) (formLength f) ≤ n := h
    rw [lengthOf_eq] at h1
    exact List.forall_mem_cons.2 ⟨(le_max_left _ _).trans h1, ih ((le_max_right _ _).trans h1)⟩

/-- The test of a list with one more product. -/
theorem productsTest_consNonempty (X D E : ℕ) (m : List ℤ) (f : Form) (c : Cmb) :
    productsTest X D E (consNonempty m f c) = addNonempty X D E m f (productsTest X D E c) := by
  cases f <;> rfl

/-- What the test of a list of products says: the bounds, and that the positive and the negative
part agree. -/
theorem productsTest_sound {X D E : ℕ} :
    ∀ {c : Cmb} {a P N : ℕ}, productsTest X D E c a P N = true →
    a + c.abs < X ∧ c.fits D = true ∧
      P + productsValue posI negI posI negI X E c = N +
        productsValue posI negI negI posI X E c := by
  intro c
  induction c with
  | nil =>
    intro a P N h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨Nat.blt_eq.mp h1, rfl, Nat.eq_of_beq_eq_true h2⟩
  | cons q c ih =>
    intro a P N h
    change addProduct X D E q.1 q.2 (productsTest X D E c) a P N = true at h
    rw [addProduct, bindN_eq, bindN_eq] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 : lengthOf q.1 + formLength q.2 ≤ D := Nat.le_of_ble_eq_true h1
    rw [lengthOf_eq] at h1
    obtain ⟨h3, h4, h5⟩ := ih h2
    rw [sumAbs_eq] at h3
    refine ⟨?_, ?_, ?_⟩
    · change a + (absSum q.1 * Form.abs q.2 + Cmb.abs c) < X
      change a + absSum q.1 * Form.abs q.2 + Cmb.abs c < X at h3
      omega
    · refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
        ⟨Nat.ble_eq_true_of_le (by omega),
        List.all_eq_true.2 fun r hr => Nat.ble_eq_true_of_le ?_⟩, h4⟩
      have := length_le_of_formLength_le (n := D - q.1.length) (by omega) r hr
      change q.1.length + r.2.length ≤ D
      omega
    · change P + (evN posI X q.1 * formValue posI X E q.2 + evN negI X q.1 *
        formValue negI X E q.2 +
        productsValue posI negI posI negI X E c) = N + (evN posI X q.1 * formValue negI X E q.2 +
          evN negI X q.1 * formValue posI X E q.2 + productsValue posI negI negI posI X E c)
      change P + (evN posI X q.1 * formValue posI X E q.2 + evN negI X q.1 *
        formValue negI X E q.2) +
        productsValue posI negI posI negI X E c = N + (evN posI X q.1 * formValue negI X E q.2 +
          evN negI X q.1 * formValue posI X E q.2) + productsValue posI negI negI posI X E c at h5
      omega

/-- The difference of the two parts is the value of the form. -/
private theorem formValue_sub (X Y : ℕ) (f : Form) :
    (formValue posI X Y f : ℤ) - formValue negI X Y f = f.sum (evZ X) fun j => (Y : ℤ) ^ j := by
  induction f with
  | nil => rfl
  | cons q f ih =>
    change ((evN posI X q.2 * Y ^ q.1 + formValue posI X Y f : ℕ) : ℤ) -
      ((evN negI X q.2 * Y ^ q.1 + formValue negI X Y f : ℕ) : ℤ) = _
    have h1 : Form.sum (evZ X) (fun j => (Y : ℤ) ^ j) (q :: f) =
      evZ X q.2 * (Y : ℤ) ^ q.1 + Form.sum (evZ X) (fun j => (Y : ℤ) ^ j) f := by simp [Form.sum]
    rw [h1, ← ih, ← evN_sub]
    push_cast
    ring

/-- The difference of the two parts is the value of the sum of the products. -/
private theorem productsValue_sub (X Y : ℕ) (c : Cmb) :
    (productsValue posI negI posI negI X Y c : ℤ) - productsValue posI negI negI posI X Y c =
    c.sum (evZ X) fun j => (Y : ℤ) ^ j := by
  induction c with
  | nil => rfl
  | cons q c ih =>
    change ((evN posI X q.1 * formValue posI X Y q.2 + evN negI X q.1 * formValue negI X Y q.2 +
      productsValue posI negI posI negI X Y c : ℕ) :
        ℤ) - ((evN posI X q.1 * formValue negI X Y q.2 +
        evN negI X q.1 * formValue posI X Y q.2 + productsValue posI negI negI posI X Y c : ℕ) :
          ℤ) = _
    have h1 : Cmb.sum (evZ X) (fun j => (Y : ℤ) ^ j) (q :: c) =
      evZ X q.1 * Form.sum (evZ X) (fun j => (Y : ℤ) ^ j) q.2 +
        Cmb.sum (evZ X) (fun j => (Y : ℤ) ^ j) c := by
        simp [Cmb.sum]
    rw [h1, ← ih, ← evN_sub, ← formValue_sub]
    push_cast
    ring

/-- **A combination whose value at `X`, with `Y ^ j` for the column `j`, is zero, is zero**: `X` is
larger than all coefficients and `Y` than all values. -/
theorem products_eq_zero {X Y D : ℕ} {c : Cmb} (h1 : c.abs < X) (h2 : c.fits D = true)
    (hY : X ^ D ≤ Y)
    (h3 : productsValue posI negI posI negI X Y c = productsValue posI negI negI posI X Y c) (x : ℝ)
    (V : ℕ → ℝ) : c.sum (fun l => evp l x) V = 0 := by
  have h4 : c.sum (evZ X) (fun j => (Y : ℤ) ^ j) = 0 := by rw [← productsValue_sub, h3, sub_self]
  obtain ⟨M, hM⟩ := c.exists_lt
  rw [Cmb.sum_eq (isEval_evZ _) hM] at h4
  have h5 : 0 < X := by omega
  have hs (j : ℕ) : absSum (c.col j) < X := (c.absSum_col_le j).trans_lt h1
  have h6 := digits_zero (Y := (Y : ℤ)) (by exact_mod_cast (Nat.pow_pos h5).trans_le hY) M
    (fun j => evZ (X : ℤ) (c.col j)) (fun j => ?_) h4
  · rw [Cmb.sum_eq (isEval_evp x) hM]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [evp_of_zeroL (zeroL_of_evZ (hs j) (h6 j (Finset.mem_range.1 hj))), zero_mul]
  · have h7 := abs_evZ_lt (hs j)
    have h8 : (X : ℤ) ^ (c.col j).length ≤ Y := by
      exact_mod_cast (Nat.pow_le_pow_right h5 (Cmb.length_col_le h2 j)).trans hY
    change |evZ (X : ℤ) (c.col j)| < Y
    linarith

/-- **The products of a list that passes the test have the sum zero.** -/
theorem products_eq_zero_of_test {X D E : ℕ} (hE : X ^ D ≤ E) {c : Cmb}
    (h : productsTest X D E c 0 0 0 = true) (x : ℝ) (V : ℕ → ℝ) :
    c.sum (fun l => evp l x) V = 0 := by
  obtain ⟨h1, h2, h3⟩ := productsTest_sound h
  rw [zero_add] at h1
  rw [zero_add, zero_add] at h3
  exact products_eq_zero h1 h2 hE h3 x V

/-! ### The polynomials of one column -/

/-- A list that is not zero has an entry that is not zero. -/
theorem exists_ne_zero_of_zeroL {l : List ℤ} (h : zeroL l = false) : ∃ c ∈ l, c ≠ 0 := by
  by_contra h1
  push Not at h1
  refine Bool.eq_false_iff.1 h ?_
  clear h
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨h2, h3⟩ := List.forall_mem_cons.1 h1
    subst h2
    change (Int.beq' 0 0 && zeroL l) = true
    rw [ih h3, Bool.and_true]
    exact (Int.beq'_eq 0 0).mpr rfl

/-- The value of the negative of a polynomial. -/
theorem evp_scaleL_neg_one (l : List ℤ) (x : ℝ) : evp (scaleL (-1) l) x = -evp l x := by
  rw [evp_scaleL]
  push_cast
  ring

/-- The numbers that select the column `q`. -/
def unitAt (q : ℕ) : ℕ → ℝ := fun j => if j = q then 1 else 0

/-- The value at `x` of the polynomials in the column `q` of a form. -/
abbrev formPart (q : ℕ) (x : ℝ) (f : Form) : ℝ := f.sum (fun l => evp l x) (unitAt q)

/-- The value at `x` of the column `q` in a sum of products. -/
abbrev productsPart (q : ℕ) (x : ℝ) (c : Cmb) : ℝ := c.sum (fun l => evp l x) (unitAt q)

variable {q : ℕ} {x : ℝ}

/-- One more entry. -/
theorem formPart_cons (p : ℕ × List ℤ) (f : Form) :
    formPart q x (p :: f) = (if p.1 = q then evp p.2 x else 0) + formPart q x f := by
  simp [formPart, Form.sum, unitAt]

/-- The value is that of one polynomial. -/
theorem formPart_eq (f : Form) : formPart q x f = evp (f.col q) x := by
  induction f with
  | nil => simp [formPart, Form.sum, Form.col]
  | cons p f ih =>
    rw [formPart_cons, ih]
    change _ = evp (if p.1 = q then addL p.2 (Form.col f q) else Form.col f q) x
    split_ifs
    · exact (evp_addL _ _ _).symm
    · rw [zero_add]

/-- One more product. -/
theorem productsPart_cons (p : List ℤ × Form) (c : Cmb) :
    productsPart q x (p :: c) = evp p.1 x * formPart q x p.2 + productsPart q x c := by
  simp [productsPart, Cmb.sum]

/-- One more product, if the form is not empty. -/
theorem productsPart_consNonempty (m : List ℤ) (f : Form) (c : Cmb) :
    productsPart q x (consNonempty m f c) = evp m x * formPart q x f + productsPart q x c := by
  cases f with
  | nil => simp [consNonempty, formPart, Form.sum]
  | cons p f => exact productsPart_cons _ _

/-- A form with one entry. -/
theorem formPart_single (q a : ℕ) (x : ℝ) (p : List ℤ) :
    formPart q x [(a, p)] = if a = q then evp p x else 0 := by
  rw [formPart_cons]; exact add_zero _

/-- The form with the number `j`. -/
def formAt (cf : List (ℕ × Form)) (j : ℕ) : Form :=
    List.rec [] (fun p _ ih => bif Nat.beq p.1 j then p.2 else ih) cf

/-- The value of the form with the number `j`. -/
private theorem formPart_formAt (cf : List (ℕ × Form)) (j : ℕ) :
    formPart q x (formAt cf j) = (findEntry j cf).elim 0 (formPart q x) := by
  induction cf with
  | nil => simp [formAt, findEntry, formPart, Form.sum]
  | cons p cf ih =>
    change formPart q x (bif Nat.beq p.1 j then p.2 else formAt cf j) = _
    rw [findEntry_cons]
    cases Nat.beq p.1 j
    · exact ih
    · rfl

/-- The sum over the stored numbers is the sum over all functions. -/
theorem sum_formAt {N : ℕ} (f : ℕ → ℝ) {cf : List (ℕ × Form)} {n : ℕ}
    (h : increasingTest N cf n = true) :
    ∑ j : Fin N, formPart q x (formAt cf j) * f j =
      (cf.map fun p => formPart q x p.2 * f p.1).sum := by
  obtain ⟨h1, h2⟩ := increasing_of_test h
  rw [← sum_findEntry (fun j c => formPart q x c * f j) h1 fun p hp => (h2 p hp).2]
  refine sum_congr rfl fun j _ => ?_
  rw [formPart_formAt]
  cases findEntry (j : ℕ) cf <;> simp

/-! ### The products of a stored column -/

section Matching

variable {β γ : Type}

/-- The products of the entries of a stored column with the forms of the same number. -/
def matchingProducts (F : List ℤ → Form → β → β) (c : β) (cf : List (ℕ × Form)) :
    List (ℕ × List (List ℤ)) → β :=
  foldMatching (fun f ps => F (ps.getD 0 []) f) c cf

/-- A map that respects the single steps respects the result. -/
theorem matchingProducts_hom {F : List ℤ → Form → β → β} {F' : List ℤ → Form → γ → γ} (h : β → γ)
    (hF : ∀ l f c, h (F l f c) = F' l f (h c)) (c : β) (cf : List (ℕ × Form))
    (ent : List (ℕ × List (List ℤ))) :
    h (matchingProducts F c cf ent) = matchingProducts F' (h c) cf ent :=
  foldMatching_rel (R := fun k c => h k = c) (fun _ _ _ _ hk => by rw [hF, hk]) rfl cf ent

end Matching

/-- The value of the products of a stored column. -/
theorem productsPart_matchingProducts (c : Cmb) {N : ℕ} {cf : List (ℕ × Form)} {n : ℕ}
    (h : increasingTest N cf n = true) {ent : List (ℕ × List (List ℤ))} {m : ℕ}
    (he : incr ent m = true) :
    productsPart q x (matchingProducts consNonempty c cf ent) =
      (cf.map fun p => formPart q x p.2 * evp (entL p.1 ent) x).sum + productsPart q x c := by
  rw [matchingProducts, value_foldMatching (μ := productsPart q x) (v :=
    fun f ps => evp (ps.getD 0 []) x * formPart q x f)
      (fun f ps c => productsPart_consNonempty _ _ _) c (increasing_of_test h).1
        (increasing_of_incr he)]
  refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun p _ => ?_))
  rw [findEntry_entL, mul_comm]

/-! ### What an accumulator proves -/

/-- A common factor of all products before. -/
def scaled (d : ℕ) (k : Accumulator) : Accumulator :=
    fun a P N => k (Nat.mul d a) (Nat.mul d P) (Nat.mul d N)

/-- The accumulator `k` proves that `d` times what is there and the products of `c` have the sum
zero. -/
def Proves (X D E d : ℕ) (k : Accumulator) (c : Cmb) : Prop :=
    ∀ a P N, k a P N = true → d * a + c.abs < X ∧
  c.fits D = true ∧ d * P + productsValue posI negI posI negI X E c = d * N +
    productsValue posI negI negI posI X E c

variable {X D E d : ℕ} {k : Accumulator} {c : Cmb}

/-- The test at the end, without a product. -/
theorem Proves.of_finalTest : Proves X D E 1 (finalTest X) [] := fun a P N h => by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h1 : a < X := Nat.blt_eq.mp h1
  have h2 : P = N := Nat.eq_of_beq_eq_true h2
  refine ⟨?_, rfl, ?_⟩
  · change 1 * a + 0 < X
    omega
  · change 1 * P + 0 = 1 * N + 0
    omega

/-- The parts of a multiple. -/
private theorem posI_negI_mul (d : ℕ) (z : ℤ) :
    posI (Int.mul d z) = d * posI z ∧ negI (Int.mul d z) = d * negI z := by
  have h (z : ℤ) : posI z = z.toNat ∧ negI z = (-z).toNat := by
    cases z with
    | ofNat n => exact ⟨rfl, by change 0 = _; simp⟩
    | negSucc n => exact ⟨rfl, rfl⟩
  change posI ((d : ℤ) * z) = _ ∧ negI ((d : ℤ) * z) = _
  rw [(h _).1, (h _).1, (h _).2, (h _).2]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · have h1 : (d : ℤ) * n = ((d * n : ℕ) : ℤ) := by push_cast; ring
    rw [h1]
    constructor <;> simp only [Int.toNat_natCast, Int.toNat_neg_natCast, mul_zero]
  · have h1 : (d : ℤ) * -n = -((d * n : ℕ) : ℤ) := by push_cast; ring
    rw [h1, neg_neg, neg_neg]
    constructor <;> simp only [Int.toNat_natCast, Int.toNat_neg_natCast, mul_zero]

/-- The parts of the value of a multiple. -/
private theorem evN_scaleL (d X : ℕ) (l : List ℤ) : evN posI X (scaleL d l) = d * evN posI X l ∧
    evN negI X (scaleL d l) = d * evN negI X l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons z l ih =>
    refine ⟨?_, ?_⟩
    · change posI (Int.mul d z) + X * evN posI X (scaleL d l) = d * (posI z + X * evN posI X l)
      rw [(posI_negI_mul d z).1, ih.1]; ring
    · change negI (Int.mul d z) + X * evN negI X (scaleL d l) = d * (negI z + X * evN negI X l)
      rw [(posI_negI_mul d z).2, ih.2]; ring

/-- One more product. -/
theorem Proves.cons (h : Proves X D E d k c) (m : List ℤ) (f : Form) :
    Proves X D E d (addProduct X D E m f k) ((scaleL d m, f) :: c) := by
  intro a P N h0
  rw [addProduct, bindN_eq, bindN_eq] at h0
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h0
  have h1 : lengthOf m + formLength f ≤ D := Nat.le_of_ble_eq_true h1
  rw [lengthOf_eq] at h1
  obtain ⟨h3, h4, h5⟩ := h _ _ _ h2
  rw [sumAbs_eq] at h3
  refine ⟨?_, ?_, ?_⟩
  · change d * a + (absSum (scaleL d m) * Form.abs f + Cmb.abs c) < X
    change d * (a + absSum m * Form.abs f) + Cmb.abs c < X at h3
    rw [absSum_scaleL, Int.natAbs_natCast]
    linarith
  · refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le ?_,
      List.all_eq_true.2 fun r hr => Nat.ble_eq_true_of_le ?_⟩, h4⟩
    · change (scaleL d m).length ≤ D
      rw [length_scaleL]; omega
    · have := length_le_of_formLength_le (f := f) (n := D - m.length) (by omega) r hr
      change (scaleL d m).length + r.2.length ≤ D
      rw [length_scaleL]; omega
  · change d * P + (evN posI X (scaleL d m) * formValue posI X E f + evN negI X (scaleL d m) *
      formValue negI X E f +
      productsValue posI negI posI negI X E c) = d * N +
        (evN posI X (scaleL d m) * formValue negI X E f +
        evN negI X (scaleL d m) * formValue posI X E f + productsValue posI negI negI posI X E c)
    change d * (P + (evN posI X m * formValue posI X E f + evN negI X m * formValue negI X E f)) +
      productsValue posI negI posI negI X E c = d * (N + (evN posI X m * formValue negI X E f +
        evN negI X m * formValue posI X E f)) + productsValue posI negI negI posI X E c at h5
    rw [(evN_scaleL d X m).1, (evN_scaleL d X m).2]
    linarith

/-- One more product, if the form is not empty. -/
theorem Proves.cons_nonempty (h : Proves X D E d k c) (m : List ℤ) (f : Form) :
    Proves X D E d (addNonempty X D E m f k) (consNonempty (scaleL d m) f c) := by
  cases f with
  | nil => exact h
  | cons p f => exact h.cons m (p :: f)

/-- A common factor of all products before. -/
theorem Proves.scale (h : Proves X D E 1 k c) (d : ℕ) : Proves X D E d (scaled d k) c := by
  intro a P N h0
  have := h _ _ _ h0
  simp only [one_mul] at this
  exact this

/-- **The products have the sum zero.** -/
theorem Proves.sum_eq_zero (hE : X ^ D ≤ E) (h : Proves X D E d k c) (h0 : k 0 0 0 = true) (x : ℝ)
    (V : ℕ → ℝ) : c.sum (fun l => evp l x) V = 0 := by
  obtain ⟨h1, h2, h3⟩ := h _ _ _ h0
  rw [mul_zero, zero_add] at h1
  rw [mul_zero, zero_add, zero_add] at h3
  exact products_eq_zero h1 h2 hE h3 x V

end

end QED.FourLoop.GroupV.Rows
