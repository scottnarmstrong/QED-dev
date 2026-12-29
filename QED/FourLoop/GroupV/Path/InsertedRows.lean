/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongSound
public import QED.FourLoop.GroupV.Path.UpperTests

/-!
# Rows with inserted values

After the elimination of the labels with many lines, a multiple of a row is a combination of labels
with long coefficients, stored in one or more records. Each label has a stored value in terms of the
usual integrals. The sum of the products is again a stored value, times a product `v` of powers of
factors:

  `sum over the labels (coefficient * value of the label) = v * value of the sum`.

The kernel tests this in each group of lanes as an equality of two natural numbers. The products are
added one after the other, first within a record and then over the records, so that no list is long.

* `InsertedRow`: the data of one row.
* `InsertionTest`: all tests for a list of rows with their labels.
* `InsertionTest.row_eq`: the sum of the records is `v` times the stored value.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter QED.DimReg
open QED.Algebra.RowCert (Pol2 ev)
open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq rec_eq)

noncomputable section

/-! ### The data and the tests -/

/-- A row with inserted values. -/
structure InsertedRow where
  /-- The records with the coefficients, and the labels in the order of their functions. -/
  parts : List (StoredValue × List Label)
  /-- The sum, over the lanes of the file. -/
  sum : StoredLabel
  /-- The integer of the product `v`. -/
  integer : ℕ
  /-- The powers of the factors in the product `v`. -/
  powers : ℕ
  /-- A bound of the bits of a digit in the records. -/
  bits : ℕ
  /-- The coefficients have fewer than so many powers of `z`, at least one. -/
  lengthZ : ℕ
  /-- The coefficients have fewer than so many powers of `d - 4`, at least one. -/
  lengthE : ℕ
  /-- A bound of the sum of the norms of the coefficients. -/
  norm : ℕ
  /-- The digits of each group of lanes. -/
  cls : ℕ → DigitClass
  /-- The product `v` with its constants for each group of lanes. -/
  factor : ℕ → Cofactor

/-- The functions of a record, from the number `a` on, belong to the labels in the list. They have
the integers 1, no powers in the denominators, and bounded digits; the numbers of the labels are
below `n`. -/
def functionsMatch (n bits lengthZ lengthE : ℕ) (V : StoredValue) (labs : List Label) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => Nat.beq a V.n) (fun L _ ih a =>
    lazyAnd (lazyAnd (lazyAnd (Nat.beq (functionInteger V.x a) 1)
        (Nat.beq (columnAndPowers V.x a) L.key))
      (lazyAnd (Nat.blt L.key (twoPow 64)) (Nat.blt L.id n))) <|
    lazyAnd (lazyAnd (Nat.ble (shortField V.x a 480) lengthE)
      (withBlock V.B (shortField V.x a 448)
        (fun b => lazyAnd (Nat.ble b.b bits) (Nat.ble b.z lengthZ)) false))
      (force (Nat.succ a) ih)) labs

/-- The sum of the norms of the functions of a record from the number `a` on, plus `r`. -/
def recordNorm (V : StoredValue) (labs : List Label) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ r => r) (fun _ _ ih a r =>
    force (Nat.add (numeratorNorm V a 0) r) fun r => force (Nat.succ a) fun a => ih a r) labs

/-- The sum of the norms of all coefficients, plus `r`. -/
def recordsNorm (parts : List (StoredValue × List Label)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun r => r) (fun q _ ih r =>
    force (recordNorm q.1 q.2 0 r) ih) parts

/-- **The test of a row without large numbers.** -/
def insertedShape (G : ℕ) (T : ℕ → ℕ) (n : ℕ) (W : InsertedRow) : Bool :=
  lazyAnd (lazyAnd (labelSorted W.sum.L) (checkStoredShape G T W.sum)) <|
  lazyAnd (lazyAnd (Nat.blt W.powers (twoPow 320)) (Nat.ble (recordsNorm W.parts 0) W.norm))
    (List.rec true (fun q _ s => lazyAnd (lazyAnd (checkBlocks q.1.B)
      (functionsMatch n W.bits W.lengthZ W.lengthE q.1 q.2 0)) s) W.parts)

/-- `productInGroup` with one look-up of the value in the group, which the kernel remembers. -/
def productFast (L : Label) (g : ℕ) (s : Bool) (x r : ℕ) : ℕ :=
  withGroupValueFast L g s (fun v => Nat.add (Nat.mul x v) r) r

/-- The products of the functions of a record, from the number `a` on, with the values of the labels
in the group `g`: the sum of those with the sign `s`. The coefficient of a function is computed only
if its label has a value in the group. -/
def recordSum (c : DigitClass) (g : ℕ) (s : Bool) (V : StoredValue) (labs : List Label) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun L _ ih a =>
    GroupValues.rec (motive := fun _ => ℕ) (force (Nat.succ a) ih) (fun _ _ _ _ _ _ =>
      cif Nat.ble (numeratorBias c V a) (numeratorDigits c V a) then
        productFast L g s (Nat.sub (numeratorDigits c V a) (numeratorBias c V a))
          (force (Nat.succ a) ih)
      else productFast L g (Bool.not s) (Nat.sub (numeratorBias c V a) (numeratorDigits c V a))
        (force (Nat.succ a) ih)) (labelFromGroup g L)) labs

/-- The sum over all records. -/
def recordsSum (c : DigitClass) (g : ℕ) (s : Bool) (parts : List (StoredValue × List Label)) : ℕ :=
  List.rec 0 (fun q _ t => Nat.add (recordSum c g s q.1 q.2 0) t) parts

/-- The product `v` in the form for the group: its constants, its degrees and its norm. -/
def factorFits (F : ℕ → Factor) (P : PackParams) (c : DigitClass) (W : InsertedRow)
    (v : Cofactor) : Bool :=
  lazyAnd (lazyAnd (lazyAnd (checkCofactor F c v) (cofactorOrdered v))
    (lazyAnd (Nat.beq (cofactorInteger v) W.integer) (Nat.beq (cofactorPowers v) W.powers))) <|
  force (cofactorBounds F v) fun B =>
    lazyAnd (lazyAnd (Nat.ble (Nat.add P.zm (Nat.mod (Nat.shiftRight B 20) (twoPow 20))) P.nz)
      (Nat.ble (Nat.add P.em (Nat.shiftRight B 40)) P.nh))
      (Nat.blt (Nat.mul (Nat.add W.norm (twoPow (Nat.mod B (twoPow 20)))) (twoPow P.ht))
        (twoPow (Nat.pred P.w)))

/-- **The test of a row in the group `g`**, without the test of the sum as a stored label. -/
def insertionHolds (F : ℕ → Factor) (P : PackParams) (g : ℕ) (W : InsertedRow) : Bool :=
  lazyAnd (lazyAnd (lazyAnd (checkClass P (W.cls g)) (Nat.ble W.bits P.w))
    (lazyAnd (Nat.ble W.lengthZ P.nz) (lazyAnd (Nat.ble (Nat.add P.zm (Nat.pred W.lengthZ)) P.nz)
      (Nat.ble (Nat.add P.em (Nat.pred W.lengthE)) P.nh)))) <|
  lazyAnd (factorFits F P (W.cls g) W (W.factor g)) (Nat.beq
    (Nat.add (recordsSum (W.cls g) g true W.parts)
      (productFast W.sum.L g false (cofactorValue (W.factor g)) 0))
    (Nat.add (recordsSum (W.cls g) g false W.parts)
      (productFast W.sum.L g true (cofactorValue (W.factor g)) 0)))

/-- The test of a row in the group `g`. The values of the labels use the table of factors `F`, the
product `v` uses the table `F₂`. -/
def checkInsertedRow (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (W : InsertedRow) : Bool :=
  lazyAnd (checkStoredInGroup F p g W.sum) (insertionHolds F₂ (p g) g W)

/-- The entries of the table for the labels in the rows, record by record. -/
def insertedEntries (Tb : ℕ → Label) (rows : List (List InsertedRow)) : List (List Label) :=
  List.rec [] (fun r _ s => List.rec s (fun W _ u => List.rec u (fun q _ t =>
    List.rec [] (fun L _ k => Tb L.id :: k) q.2 :: t) W.parts) r) rows

/-- The labels in the rows, record by record. -/
def insertedKeys (rows : List (List InsertedRow)) : List (List Label) :=
  List.rec [] (fun r _ s => List.rec s (fun W _ u => List.rec u (fun q _ t => q.2 :: t) W.parts) r)
    rows

/-- **All tests for a list of rows.** `S` are the `n` labels whose values are inserted, with their
values over the lanes `T`; `Tb` is the table of these labels, and `Y` are the values that come from
the sectors. -/
structure InsertionTest (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (G : ℕ) (T : ℕ → ℕ)
    (Tb : ℕ → Label) (n : ℕ) (S : List (List StoredLabel)) (rows : List (List InsertedRow))
    (Y : List (ℕ × StoredValue)) : Prop where
  /-- The parameters are admissible. -/
  params : ∀ g < G, checkParams (p g) = true
  /-- The stored labels without large numbers. -/
  stored : lazyAnd (every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) S)
    (every (checkStoredShape G T) S) = true
  /-- The stored labels are the labels of the table. -/
  labels : LabelTest 0 n Tb S (exportedPairs 0 S) Y
  /-- The rows without large numbers. -/
  shape : every (insertedShape G T n) rows = true
  /-- The labels in the rows are labels of the table. -/
  entries : insertedEntries Tb rows = insertedKeys rows
  /-- The stored labels and the rows in each group. -/
  groups : ∀ g < G, lazyAnd (every (checkStoredInGroup F p g) S)
    (every (checkInsertedRow F F₂ p g) rows) = true

/-! ### One row in one group -/

/-- `productInGroup` in terms of the value of the label in the group. -/
private theorem productInGroup_eq (L : Label) (g : ℕ) (s : Bool) (x r : ℕ) :
    ((productInGroup L g s x r : ℕ) : ℤ) = x * (match groupValue L.vs g with
      | none => 0
      | some (_, s', v) => if s' = s then (v : ℤ) else 0) + r := by
  rw [productInGroup, withGroupValue_eq]
  rcases groupValue L.vs g with _ | ⟨k, s', v⟩
  · simp
  · dsimp only
    split_ifs <;> simp

/-- The faster product is the product. -/
private theorem productFast_eq (L : Label) (g : ℕ) (s : Bool) (x r : ℕ) :
    productFast L g s x r = productInGroup L g s x r := by
  rw [productFast, withGroupValueFast_eq, productInGroup]

/-- The difference of the products with the two signs. -/
private theorem productInGroup_sub (L : Label) (g : ℕ) (x r r' : ℕ) :
    ((productInGroup L g true x r : ℕ) : ℤ) - productInGroup L g false x r' =
      x * labelNumber L g + (r - r') := by
  rw [productInGroup_eq, productInGroup_eq, labelNumber]
  rcases groupValue L.vs g with _ | ⟨k, s, v⟩
  · simp
  · cases s <;> simp <;> ring

/-- The products with positive sign minus those with negative sign. -/
private theorem recordSum_sub (c : DigitClass) (g : ℕ) (V : StoredValue) :
    ∀ (labs : List Label) (a : ℕ),
      (recordSum c g true V labs a : ℤ) - recordSum c g false V labs a =
      ((labs.zipIdx a).map fun u => ((numeratorDigits c V u.2 : ℤ) - numeratorBias c V u.2) *
        labelNumber u.1 g).sum
  | [], _ => by simp [recordSum]
  | L :: labs, a => by
    have h (s : Bool) : recordSum c g s V (L :: labs) a =
        cif Nat.ble (numeratorBias c V a) (numeratorDigits c V a) then
          productFast L g s (numeratorDigits c V a - numeratorBias c V a)
            (force (a + 1) (recordSum c g s V labs))
        else productFast L g (!s) (numeratorBias c V a - numeratorDigits c V a)
          (force (a + 1) (recordSum c g s V labs)) := by
      change GroupValues.rec (motive := fun _ => ℕ) (force (a + 1) (recordSum c g s V labs))
        (fun _ _ _ _ _ _ => cif Nat.ble (numeratorBias c V a) (numeratorDigits c V a) then
          productFast L g s (numeratorDigits c V a - numeratorBias c V a)
            (force (a + 1) (recordSum c g s V labs))
        else productFast L g (!s) (numeratorBias c V a - numeratorDigits c V a)
          (force (a + 1) (recordSum c g s V labs))) (labelFromGroup g L) = _
      cases hl : labelFromGroup g L with
      | z =>
        simp only [productFast, withGroupValueFast, hl]
        cases Nat.ble (numeratorBias c V a) (numeratorDigits c V a) <;> rfl
      | c => rfl
    have ih := recordSum_sub c g V labs (a + 1)
    rw [h, h, List.zipIdx_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [rec_eq, force_eq, Nat.ble_eq, productFast_eq]
    split_ifs with h1
    · rw [productInGroup_sub, Nat.cast_sub h1]
    · have h2 := productInGroup_sub L g (numeratorBias c V a - numeratorDigits c V a)
        (recordSum c g false V labs (a + 1)) (recordSum c g true V labs (a + 1))
      rw [Nat.cast_sub (not_le.1 h1).le] at h2
      simp only [Bool.not_true, Bool.not_false]
      linear_combination -h2

/-- The terms of a row: a record, a label and the number of its function. -/
private def InsertedRow.terms (parts : List (StoredValue × List Label)) :
    List (StoredValue × Label × ℕ) :=
  parts.flatMap fun q => (q.2.zipIdx 0).map fun u => (q.1, u)

/-- The sum over all records, as a sum over the terms. -/
private theorem recordsSum_sub (c : DigitClass) (g : ℕ) :
    ∀ parts : List (StoredValue × List Label),
      (recordsSum c g true parts : ℤ) - recordsSum c g false parts =
        ((InsertedRow.terms parts).map fun u => ((numeratorDigits c u.1 u.2.2 : ℤ) -
          numeratorBias c u.1 u.2.2) * labelNumber u.2.1 g).sum
  | [] => by simp [recordsSum, InsertedRow.terms]
  | q :: parts => by
    have h (s : Bool) : recordsSum c g s (q :: parts) = recordSum c g s q.1 q.2 0 +
      recordsSum c g s parts := rfl
    rw [h, h, InsertedRow.terms, List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
    have h1 := recordSum_sub c g q.1 q.2 0
    have h2 := recordsSum_sub c g parts
    rw [InsertedRow.terms] at h2
    simp only [Function.comp_def]
    rw [← h1, ← h2]
    push_cast
    ring

/-! ### The records -/

/-- A number below `twoPow n` is below `2 ^ n`. -/
private theorem lt_of_lt_twoPow {a n : ℕ} (h : a < twoPow n) : a < 2 ^ n := h

/-- A test for all entries of a list holds for each entry. -/
private theorem all_of_mem {α : Type} {f : α → Bool} : ∀ {l : List α},
    List.rec true (fun x _ s => lazyAnd (f x) s) l = true → ∀ x ∈ l, f x = true
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
    have h1 : lazyAnd (f a) (List.rec true (fun x _ s => lazyAnd (f x) s) l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h1.1, all_of_mem h1.2 x hx]

/-- What the test says about the function `a` of a record with the label `L`. -/
private structure FunctionMatches (n bits lengthZ lengthE : ℕ) (V : StoredValue) (a : ℕ)
    (L : Label) : Prop where
  integer : functionInteger V.x a = 1
  column : columnAndPowers V.x a = L.key
  key : L.key < 2 ^ 64
  id : L.id < n
  rows : shortField V.x a 480 ≤ lengthE
  block : withBlock V.B (shortField V.x a 448)
    (fun b => lazyAnd (Nat.ble b.b bits) (Nat.ble b.z lengthZ)) false = true

/-- The functions of an accepted record. -/
private theorem functionsMatch_sound {n bits lengthZ lengthE : ℕ} {V : StoredValue} :
    ∀ {labs : List Label} {a : ℕ}, functionsMatch n bits lengthZ lengthE V labs a = true →
      V.n = a + labs.length ∧
        ∀ u ∈ labs.zipIdx a, FunctionMatches n bits lengthZ lengthE V u.2 u.1
  | [], a, h => by
    replace h : Nat.beq a V.n = true := h
    rw [Nat.beq_eq] at h
    exact ⟨by simp [h], by simp⟩
  | L :: labs, a, h => by
    have h1 : lazyAnd (lazyAnd (lazyAnd (Nat.beq (functionInteger V.x a) 1)
          (Nat.beq (columnAndPowers V.x a) L.key))
        (lazyAnd (Nat.blt L.key (twoPow 64)) (Nat.blt L.id n)))
        (lazyAnd (lazyAnd (Nat.ble (shortField V.x a 480) lengthE)
          (withBlock V.B (shortField V.x a 448)
            (fun b => lazyAnd (Nat.ble b.b bits) (Nat.ble b.z lengthZ)) false))
          (force (Nat.succ a) (functionsMatch n bits lengthZ lengthE V labs))) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, force_eq] at h1
    obtain ⟨⟨⟨h2, h3⟩, h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h1
    obtain ⟨h9, h10⟩ := functionsMatch_sound h8
    refine ⟨by rw [h9, List.length_cons]; omega, fun u hu => ?_⟩
    rw [List.zipIdx_cons] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨h2, h3, lt_of_lt_twoPow h4, h5, h6, h7⟩
    · exact h10 u hu

/-- A block that passes the test of a function: it is there, and it is small. -/
private theorem block_of_test {i bits lengthZ : ℕ} {B : DigitBlocks} (hB : checkBlocks B = true)
    (h : withBlock B i (fun b => lazyAnd (Nat.ble b.b bits) (Nat.ble b.z lengthZ)) false = true) :
    ∃ b : DigitBlock, (∀ {α : Type} (f : DigitBlock → α) (d : α), withBlock B i f d = f b) ∧
      1 ≤ b.b ∧ b.b ≤ bits ∧ b.z ≤ lengthZ := by
  induction B generalizing i with
  | z => exact (Bool.false_ne_true h).elim
  | c b l ih =>
    have h1 : lazyAnd (checkBlock b) (checkBlocks l) = true := hB
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    cases i with
    | zero =>
      replace h : lazyAnd (Nat.ble b.b bits) (Nat.ble b.z lengthZ) = true := h
      rw [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
      refine ⟨b, fun _ _ => rfl, ?_, h⟩
      have h2 := h1.1
      cases b
      simp only [checkBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h2
      exact h2.1.1
    | succ i =>
      obtain ⟨b', h2, h3⟩ := ih (i := i) h1.2 h
      exact ⟨b', fun f d => h2 f d, h3⟩

/-- A numerator of an accepted function: its value at the point of the group and its size. -/
private theorem numerator_sound {P : PackParams} {c : DigitClass} {n bits lengthZ lengthE a : ℕ}
    {V : StoredValue} {L : Label} (hc : checkClass P c = true) (hB : checkBlocks V.B = true)
    (hw : bits ≤ P.w) (hz : lengthZ ≤ P.nz)
    (h : FunctionMatches n bits lengthZ lengthE V a L) :
    (numeratorDigits c V a : ℤ) - numeratorBias c V a =
        ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (V.num a) ∧
      Fac (V.num a) (numeratorNorm V a 0) (Nat.pred lengthZ) (Nat.pred lengthE) := by
  have hc' : c.w = P.w ∧ c.nz = P.nz := by
    have h1 : lazyAnd (Nat.beq P.w c.w) (Nat.beq P.nz c.nz) = true := hc
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  obtain ⟨b, hb, h1, h2, h3⟩ := block_of_test hB h.block
  constructor
  · rw [blockSound c V a hB fun b' hb' => ?_, hc'.1, hc'.2]
    rw [hb] at hb'
    cases hb'
    exact ⟨by omega, by omega⟩
  · have h4 : V.num a = b.pol (shortField V.x a 464) (shortField V.x a 480) := hb _ _
    have h5 : numeratorNorm V a 0 = b.z * shortField V.x a 480 * 2 ^ (b.b - 1) := by
      cases V
      exact hb _ _
    have h6 := h.rows
    rw [h4, h5]
    exact (DigitBlock.fac_pol h1 _ _).mono le_rfl (by rw [Nat.pred_eq_sub_one]; omega)
      (by rw [Nat.pred_eq_sub_one]; omega)

/-- The value of an accepted record: the numerators times the integrals of the labels. -/
private theorem record_value {n bits lengthZ lengthE : ℕ} {V : StoredValue} {labs : List Label}
    (h : functionsMatch n bits lengthZ lengthE V labs 0 = true) (F : ℕ → Factor) (J : ℕ → ℂ)
    (x y : ℂ) :
    V.val F J x y = ((labs.zipIdx 0).map fun u => ev x y (V.num u.2) * J u.1.key).sum := by
  obtain ⟨h1, h2⟩ := functionsMatch_sound h
  rw [Nat.zero_add] at h1
  let f (p : ℕ) : ℂ := ev x y (V.num p) /
    denominator F x y (functionInteger V.x p) (columnAndPowers V.x p / 2 ^ 64) *
      J (columnAndPowers V.x p % 2 ^ 64)
  have h3 : ((labs.zipIdx 0).map fun u => ev x y (V.num u.2) * J u.1.key) =
      ((labs.zipIdx 0).map Prod.snd).map f := by
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    have h4 := h2 u hu
    have h5 : columnAndPowers V.x u.2 / 2 ^ 64 = 0 := by
      rw [h4.column]
      exact Nat.div_eq_of_lt h4.key
    have h6 : columnAndPowers V.x u.2 % 2 ^ 64 = u.1.key := by
      rw [h4.column]
      exact Nat.mod_eq_of_lt h4.key
    have h7 : denominator F x y 1 0 = 1 := by simp [denominator]
    simp only [Function.comp_apply, f, h4.integer, h5, h6, h7, div_one]
  rw [h3, List.zipIdx_map_snd, ← List.range_eq_range', ← h1,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

/-- A sum over the records and their functions is a sum over the terms. -/
private theorem sum_terms {M : Type*} [AddCommMonoid M] (f : StoredValue → Label × ℕ → M) :
    ∀ parts : List (StoredValue × List Label),
      (parts.map fun q => ((q.2.zipIdx 0).map fun u => f q.1 u).sum).sum =
        ((InsertedRow.terms parts).map fun u => f u.1 u.2).sum
  | [] => by simp [InsertedRow.terms]
  | q :: parts => by
    rw [List.map_cons, List.sum_cons, sum_terms f parts]
    simp only [InsertedRow.terms, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def]

/-- The sum of the norms of one record. -/
private theorem recordNorm_eq (V : StoredValue) : ∀ (labs : List Label) (a r : ℕ),
    recordNorm V labs a r = ((labs.zipIdx a).map fun u => numeratorNorm V u.2 0).sum + r
  | [], a, r => by simp [recordNorm]
  | L :: labs, a, r => by
    have h : recordNorm V (L :: labs) a r =
      force (Nat.add (numeratorNorm V a 0) r) fun r =>
        force (Nat.succ a) fun a => recordNorm V labs a r := rfl
    simp only [h, force_eq]
    rw [recordNorm_eq V labs, List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.add_eq,
      Nat.succ_eq_add_one]
    dsimp only
    omega

/-- The sum of the norms of all records. -/
private theorem recordsNorm_eq : ∀ (parts : List (StoredValue × List Label)) (r : ℕ),
    recordsNorm parts r =
      ((InsertedRow.terms parts).map fun u => numeratorNorm u.1 u.2.2 0).sum + r
  | [], r => by simp [recordsNorm, InsertedRow.terms]
  | q :: parts, r => by
    have h : recordsNorm (q :: parts) r = force (recordNorm q.1 q.2 0 r) (recordsNorm parts) := rfl
    rw [h, force_eq, recordsNorm_eq parts, recordNorm_eq]
    simp only [InsertedRow.terms, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def]
    omega

/-! ### The labels in the rows -/

/-- The labels in the rows are labels of the table. -/
private theorem table_of_entries {Tb : ℕ → Label} {rows : List (List InsertedRow)}
    (h : insertedEntries Tb rows = insertedKeys rows) {W : InsertedRow} (hW : W ∈ rows.flatten)
    {q : StoredValue × List Label} (hq : q ∈ W.parts) {L : Label} (hL : L ∈ q.2) :
    Tb L.id = L := by
  have h1 (f : StoredValue × List Label → List Label) : ∀ rows : List (List InsertedRow),
      List.rec (motive := fun _ => List (List Label)) [] (fun r _ s => List.rec s (fun W _ u =>
          List.rec u (fun q _ t => f q :: t) W.parts) r) rows =
        (rows.flatten.flatMap InsertedRow.parts).map f := by
    have h2 (u : List (List Label)) : ∀ parts : List (StoredValue × List Label),
        List.rec (motive := fun _ => List (List Label)) u (fun q _ t => f q :: t) parts =
          parts.map f ++ u := fun parts => by
      induction parts with
      | nil => rfl
      | cons q parts ih => exact congrArg (f q :: ·) ih
    have h3 (u : List (List Label)) : ∀ r : List InsertedRow,
        List.rec (motive := fun _ => List (List Label)) u (fun W _ u =>
          List.rec u (fun q _ t => f q :: t) W.parts) r =
          (r.flatMap InsertedRow.parts).map f ++ u := fun r => by
      induction r with
      | nil => rfl
      | cons W r ih =>
        dsimp only
        rw [h2, ih, List.flatMap_cons, List.map_append, List.append_assoc]
    intro rows
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      dsimp only
      rw [h3, ih, List.flatten_cons, List.flatMap_append, List.map_append]
  have h4 : ∀ l : List Label, List.rec (motive := fun _ => List Label) []
      (fun L _ k => Tb L.id :: k) l = l.map fun L => Tb L.id := fun l => by
    induction l with
    | nil => rfl
    | cons L l ih => exact congrArg (Tb L.id :: ·) ih
  unfold insertedEntries insertedKeys at h
  rw [h1, h1] at h
  have h5 := List.map_inj_left.1 h q (List.mem_flatMap.2 ⟨W, hW, hq⟩)
  rw [h4] at h5
  exact List.map_inj_left.1 (h5.trans (List.map_id q.2).symm) L hL

/-- The values of an accepted stored label are small in the group. -/
theorem smallLabelInGroup_of_stored {F : ℕ → Factor} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ}
    {s : StoredLabel} {g : ℕ} (hp : checkParams (p g) = true) (h1 : labelSorted s.L = true)
    (h2 : checkStoredShape G T s = true) (h3 : checkStoredInGroup F p g s = true) :
    smallLabelInGroup (p g) g s.L = true := by
  have h4 := checkPlainInGroup_of_stored hp h1 h2 h3
  obtain ⟨L, V, l⟩ := s
  change lazyAnd (smallLabelInGroup (p g) g L) _ = true at h4
  rw [lazyAnd_eq, Bool.and_eq_true] at h4
  exact h4.1

/-- What the test of a row without large numbers says. -/
private theorem insertedShape_sound {G n : ℕ} {T : ℕ → ℕ} {W : InsertedRow}
    (h : insertedShape G T n W = true) :
    labelSorted W.sum.L = true ∧ checkStoredShape G T W.sum = true ∧ W.powers < twoPow 320 ∧
      recordsNorm W.parts 0 ≤ W.norm ∧ ∀ q ∈ W.parts, checkBlocks q.1.B = true ∧
        functionsMatch n W.bits W.lengthZ W.lengthE q.1 q.2 0 = true := by
  rw [insertedShape, lazyAnd_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [lazyAnd_eq, Bool.and_eq_true] at h1 h2
  obtain ⟨h2, h3⟩ := h2
  rw [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
  refine ⟨h1.1, h1.2, h2.1, h2.2, fun q hq => ?_⟩
  have h4 := all_of_mem h3 q hq
  rwa [lazyAnd_eq, Bool.and_eq_true] at h4

/-! ### One group of lanes -/

/-- In an accepted group, the numerators times the values of the labels are `v` times the value of
the sum, in each lane. -/
private theorem insertion_lanes {F₂ : ℕ → Factor} {P : PackParams} {G g n : ℕ} {T : ℕ → ℕ}
    {W : InsertedRow} (hP : checkParams P = true) (hS : insertedShape G T n W = true)
    (hH : insertionHolds F₂ P g W = true)
    (hL : ∀ u ∈ InsertedRow.terms W.parts, smallLabelInGroup P g u.2.1 = true)
    (hM : smallLabelInGroup P g W.sum.L = true) :
    ∃ Q : Pol2, (∀ x y : ℂ, ev x y Q = denominator F₂ x y W.integer W.powers) ∧
      ∀ t < P.ts, ((InsertedRow.terms W.parts).map fun u =>
        u.1.num u.2.2 * labelPoly P u.2.1 g t).sum = Q * labelPoly P W.sum.L g t := by
  have hfit : ParamsFit P := by
    simp only [checkParams, lazyAnd_eq, Bool.and_eq_true] at hP
    exact paramsFit_of_admissible hP.1
  obtain ⟨-, -, hpow, hnorm, hparts⟩ := insertedShape_sound hS
  simp only [insertionHolds, factorFits, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq, force_eq] at hH
  obtain ⟨⟨⟨hc, hbits⟩, hlz, hz, he⟩, ⟨⟨⟨hcof, hord⟩, hint, hpows⟩, ⟨hdz, hde⟩, hsize⟩, heq⟩ := hH
  -- the product `v`
  obtain ⟨Q, b, dz, de, hb, hbz, hbe, hB, hFac, hQ, hQv⟩ := cofactorSound F₂ (W.cls g)
    (W.factor g) hcof hord (hpows ▸ lt_of_lt_twoPow hpow)
  have hc' : (W.cls g).w = P.w ∧ (W.cls g).nz = P.nz := by
    have h1 : lazyAnd (Nat.beq P.w (W.cls g).w) (Nat.beq P.nz (W.cls g).nz) = true := hc
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩
  rw [hc'.1, hc'.2] at hQ
  have hB0 : cofactorBounds F₂ (W.factor g) % 2 ^ 20 = b := by omega
  have hB1 : (cofactorBounds F₂ (W.factor g) >>> 20) % 2 ^ 20 = dz := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hB2 : cofactorBounds F₂ (W.factor g) >>> 40 = de := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  replace hz : P.zm + (W.lengthZ - 1) ≤ P.nz := hz
  replace he : P.em + (W.lengthE - 1) ≤ P.nh := he
  replace hdz : P.zm + (cofactorBounds F₂ (W.factor g) >>> 20) % 2 ^ 20 ≤ P.nz := hdz
  replace hde : P.em + cofactorBounds F₂ (W.factor g) >>> 40 ≤ P.nh := hde
  replace hsize : (W.norm + 2 ^ (cofactorBounds F₂ (W.factor g) % 2 ^ 20)) * 2 ^ P.ht <
    2 ^ (P.w - 1) := hsize
  rw [hB1] at hdz
  rw [hB2] at hde
  rw [hB0] at hsize
  -- the records
  have hterm (u) (hu : u ∈ InsertedRow.terms W.parts) :
      (numeratorDigits (W.cls g) u.1 u.2.2 : ℤ) - numeratorBias (W.cls g) u.1 u.2.2 =
          ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (u.1.num u.2.2) ∧
        Fac (u.1.num u.2.2) (numeratorNorm u.1 u.2.2 0) (Nat.pred W.lengthZ)
          (Nat.pred W.lengthE) := by
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    have h1 := hparts q hq
    exact numerator_sound hc h1.1 hbits hlz ((functionsMatch_sound h1.2).2 v hv)
  -- the equation of the two numbers
  have h0 : ((InsertedRow.terms W.parts).map fun u =>
        ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (u.1.num u.2.2) * labelNumber u.2.1 g).sum =
      cofactorValue (W.factor g) * labelNumber W.sum.L g := by
    have h1 := recordsSum_sub (W.cls g) g W.parts
    have h2 := productInGroup_sub W.sum.L g (cofactorValue (W.factor g)) 0 0
    have h3 := congrArg (fun k : ℕ => (k : ℤ)) heq
    simp only [Nat.add_eq, Nat.cast_add, productFast_eq] at h3
    rw [sub_self, add_zero] at h2
    rw [← h2, List.map_congr_left (g := fun u => ((numeratorDigits (W.cls g) u.1 u.2.2 : ℤ) -
      numeratorBias (W.cls g) u.1 u.2.2) * labelNumber u.2.1 g)
      fun u hu => by rw [(hterm u hu).1], ← h1]
    linear_combination h3
  -- the lanes
  set l := InsertedRow.terms W.parts with hl
  let c : Option (Fin l.length) → Pol2 := fun i =>
    i.elim (((-1 : ℤ) : Pol2) * Q) fun i => l[i.1].1.num l[i.1].2.2
  let q : Option (Fin l.length) → ℕ := fun i =>
    i.elim (2 ^ b) fun i => numeratorNorm l[i.1].1 l[i.1].2.2 0
  let N : Option (Fin l.length) → ℕ → Pol2 := fun i t =>
    i.elim (labelPoly P W.sum.L g t) fun i => labelPoly P l[i.1].2.1 g t
  have hlanes : ∀ t < P.ts, ∑ i, c i * N i t = 0 := by
    refine lanes_eq_zero (q := q) (H := 2 ^ P.ht) (w := P.w) (nz := P.nz) (nh := P.nh)
      (zm := P.zm) (em := P.em) (dz := max dz (Nat.pred W.lengthZ))
      (de := max de (Nat.pred W.lengthE)) Finset.univ (fun i _ => ?_) (fun i _ t => ?_) ?_
      (by rw [Nat.pred_eq_sub_one]; omega)
      (by rw [Nat.pred_eq_sub_one]; omega) (b := 2 ^ (P.w * P.nz * P.nh * P.ts)) (k := 0) le_rfl ?_
    · cases i with
      | none =>
        change Fac (((-1 : ℤ) : Pol2) * Q) (2 ^ b) (max dz (Nat.pred W.lengthZ))
          (max de (Nat.pred W.lengthE))
        exact ((Fac.intCast (-1)).mul hFac).mono (by simp) (by omega) (by omega)
      | some i =>
        exact (hterm _ (List.getElem_mem _)).2.mono le_rfl (le_max_right _ _) (le_max_right _ _)
    · cases i with
      | none => exact (labelNumber_inGroup hM hfit).2 t
      | some i => exact (labelNumber_inGroup (hL _ (List.getElem_mem _)) hfit).2 t
    · have h1 : ∑ i, q i ≤ W.norm + 2 ^ b := by
        rw [recordsNorm_eq, Nat.add_zero, ← hl] at hnorm
        rw [Fintype.sum_option]
        change 2 ^ b + ∑ i : Fin l.length, numeratorNorm l[i.1].1 l[i.1].2.2 0 ≤ _
        rw [Fin.sum_univ_fun_getElem l fun u => numeratorNorm u.1 u.2.2 0]
        omega
      have h2 : 2 ^ P.w = 2 * 2 ^ (P.w - 1) := by
        have := hfit.1
        rw [← pow_succ', show P.w - 1 + 1 = P.w by omega]
      have h3 := Nat.mul_le_mul_right (2 ^ P.ht) h1
      omega
    · rw [mul_zero, Fintype.sum_option]
      have h1 (L : Label) (hL : smallLabelInGroup P g L = true) :=
        (labelNumber_inGroup hL hfit).1.symm
      change ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (((-1 : ℤ) : Pol2) * Q) *
          (∑ t ∈ Finset.range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz))
            (labelPoly P W.sum.L g t) * 2 ^ (P.w * P.nz * P.nh * t)) +
        ∑ i : Fin l.length, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (l[i.1].1.num l[i.1].2.2) *
          (∑ t ∈ Finset.range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz))
            (labelPoly P l[i.1].2.1 g t) * 2 ^ (P.w * P.nz * P.nh * t)) = 0
      rw [h1 _ hM, Finset.sum_congr rfl fun i _ => by rw [h1 _ (hL _ (List.getElem_mem _))],
        Fin.sum_univ_fun_getElem l fun u => ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz))
          (u.1.num u.2.2) * labelNumber u.2.1 g, h0, map_mul, hQ, map_intCast]
      push_cast
      ring
  refine ⟨Q, fun x y => hint ▸ hpows ▸ hQv x y, fun t ht => ?_⟩
  have h1 := hlanes t ht
  rw [Fintype.sum_option] at h1
  change ((-1 : ℤ) : Pol2) * Q * labelPoly P W.sum.L g t +
    ∑ i : Fin l.length, l[i.1].1.num l[i.1].2.2 * labelPoly P l[i.1].2.1 g t = 0 at h1
  rw [Fin.sum_univ_fun_getElem l fun u => u.1.num u.2.2 * labelPoly P u.2.1 g t] at h1
  rw [Int.cast_neg, Int.cast_one] at h1
  linear_combination h1

/-- A combination of values from the table, one group and one lane at a time. -/
private theorem sum_tableValue {α : Type*} (p : ℕ → PackParams) (G : ℕ) (I : ℕ → ℕ → ℂ) (x y : ℂ)
    (c : α → ℂ) (L : α → Label) (l : List α) :
    (l.map fun u => c u * tableValue p G I x y (L u)).sum =
      ∑ g ∈ Finset.range G, ∑ t ∈ Finset.range (p g).ts,
        (l.map fun u => c u * ev x y (labelPoly (p g) (L u) g t)).sum * I g t := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [tableValue, Finset.mul_sum]
    simp only [Finset.mul_sum, mul_assoc]

/-- **The rows from their tests.** The combination of the labels with the coefficients in the
records is the product `v` times the stored value of the sum. -/
theorem InsertionTest.row_eq {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ}
    {Tb : ℕ → Label} {n : ℕ} {S : List (List StoredLabel)} {rows : List (List InsertedRow)}
    {Y : List (ℕ × StoredValue)} (h : InsertionTest F F₂ p G T Tb n S rows Y) {l : Filter ℝ}
    (hF : Gen l fun d z => ∀ i < 64, ev (z : ℂ) ((d : ℂ) - 4) (F i).pol ≠ 0)
    (hY : ∀ y ∈ Y, HasValue l F y.1 y.2) {W : InsertedRow} (hW : W ∈ rows.flatten) :
    Gen l fun d z => (W.parts.map fun q => storedValueAt F₂ q.1 d z).sum =
      denominator F₂ (z : ℂ) ((d : ℂ) - 4) W.integer W.powers * storedValueAt F W.sum.V d z := by
  have hvals : Gen l fun d z => ∀ s ∈ S.flatten,
      prob.packVal 14 d z s.L.key = storedValueAt F s.V d z := by
    refine gen_list S.flatten fun s hs => ?_
    rcases mem_incomingPairs (N := 0) (Nat.zero_le _) hs with h1 | h1
    · exact hasValue_of_isColumn h1
    · exact hY _ (h.labels.incoming ▸ h1)
  have hstored := h.stored
  rw [lazyAnd_eq, Bool.and_eq_true] at hstored
  have hgroups (g) (hg : g < G) := h.groups g hg
  have hS (g) (hg : g < G) (s) (hs : s ∈ S.flatten) : checkStoredInGroup F p g s = true := by
    have h1 := hgroups g hg
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    exact every_of_mem h1.1 s hs
  have hR (g) (hg : g < G) : checkInsertedRow F F₂ p g W = true := by
    have h1 := hgroups g hg
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    exact every_of_mem h1.2 W hW
  have hR' (g) (hg : g < G) : checkStoredInGroup F p g W.sum = true ∧
      insertionHolds F₂ (p g) g W = true := by
    have h1 := hR g hg
    rwa [checkInsertedRow, lazyAnd_eq, Bool.and_eq_true] at h1
  have hshape : insertedShape G T n W = true := every_of_mem h.shape W hW
  obtain ⟨hsorted, hsum, -, -, hparts⟩ := insertedShape_sound hshape
  have hmatch (q) (hq : q ∈ W.parts) := (hparts q hq).2
  -- each label of a record is a stored label
  have hlabel (u) (hu : u ∈ InsertedRow.terms W.parts) : ∃ s ∈ S.flatten, s.L = u.2.1 := by
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    have h1 := (functionsMatch_sound (hmatch q hq)).2 v hv
    have h2 : v.1 ∈ q.2 := List.fst_mem_of_mem_zipIdx hv
    have h3 : (storedNumbers S 0).testBit v.1.id = true := by
      have h4 := Nat.eq_of_beq_eq_true h.labels.numbers
      rw [pow_zero, Nat.sub_zero] at h4
      replace h4 : storedNumbers S 0 % 2 ^ n = 2 ^ n - 1 := by
        rwa [show Nat.div (storedNumbers S 0) 1 = storedNumbers S 0 from Nat.div_one _] at h4
      have h5 := congrArg (fun k => k.testBit v.1.id) h4
      simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, h1.id, decide_true,
        Bool.true_and] using h5
    rcases exists_of_testBit h3 with h4 | ⟨s, hs, h4⟩
    · simp at h4
    refine ⟨s, hs, ?_⟩
    rw [← storedKeys_mem h.labels.table s hs, h4]
    exact table_of_entries h.entries hW hq h2
  refine (hvals.and hF).mono fun d z ⟨h1, h2⟩ => ?_
  set J : ℕ → ℂ := fun κ => prob.packVal 14 d z κ with hJ
  set x : ℂ := (z : ℂ)
  set y : ℂ := (d : ℂ) - 4
  have htable (s) (hs : s ∈ S.flatten) :
      tableValue p G (laneValue F J x y T) x y s.L = J s.L.key := by
    rw [show J s.L.key = storedValueAt F s.V d z from h1 s hs]
    exact storedLabel_sound h.params (every_of_mem hstored.1 s hs) (every_of_mem hstored.2 s hs)
      (fun g hg => hS g hg s hs) J x y h2
  have hsumv : tableValue p G (laneValue F J x y T) x y W.sum.L = storedValueAt F W.sum.V d z :=
    storedLabel_sound h.params hsorted hsum (fun g hg => (hR' g hg).1) J x y h2
  set D := denominator F₂ x y W.integer W.powers with hD
  set I := laneValue F J x y T
  have hmain : ((InsertedRow.terms W.parts).map fun u =>
      ev x y (u.1.num u.2.2) * tableValue p G I x y u.2.1).sum =
        D * tableValue p G I x y W.sum.L := by
    rw [sum_tableValue, tableValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg' := Finset.mem_range.1 hg
    obtain ⟨Q, hQ, hlanes⟩ := insertion_lanes (h.params g hg') hshape (hR' g hg').2
      (fun u hu => by
        obtain ⟨s, hs, h3⟩ := hlabel u hu
        exact h3 ▸ smallLabelInGroup_of_stored (h.params g hg') (every_of_mem hstored.1 s hs)
          (every_of_mem hstored.2 s hs) (hS g hg' s hs))
      (smallLabelInGroup_of_stored (h.params g hg') hsorted hsum (hR' g hg').1)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h3 := congrArg (ev x y) (hlanes t (Finset.mem_range.1 ht))
    rw [map_list_sum, List.map_map, map_mul, hQ] at h3
    rw [← mul_assoc]
    refine congrArg (· * _) (Eq.trans (congrArg _ (List.map_congr_left fun u _ => ?_)) h3)
    exact (map_mul (ev x y) _ _).symm
  calc (W.parts.map fun q => storedValueAt F₂ q.1 d z).sum
      = (W.parts.map fun q =>
          ((q.2.zipIdx 0).map fun u => ev x y (q.1.num u.2) * J u.1.key).sum).sum :=
        congrArg _ (List.map_congr_left fun q hq => record_value (hmatch q hq) F₂ J x y)
    _ = ((InsertedRow.terms W.parts).map fun u => ev x y (u.1.num u.2.2) * J u.2.1.key).sum :=
        sum_terms (fun V u => ev x y (V.num u.2) * J u.1.key) W.parts
    _ = ((InsertedRow.terms W.parts).map fun u =>
          ev x y (u.1.num u.2.2) * tableValue p G I x y u.2.1).sum := by
        refine congrArg _ (List.map_congr_left fun u hu => ?_)
        obtain ⟨s, hs, h3⟩ := hlabel u hu
        rw [← h3, htable s hs]
    _ = D * storedValueAt F W.sum.V d z := by rw [hmain, hsumv]

end

end QED.FourLoop.GroupV.Path

end
