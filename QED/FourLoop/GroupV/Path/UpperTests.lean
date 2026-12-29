/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredSound
public import QED.FourLoop.GroupV.Path.EliminationTest
public import QED.FourLoop.GroupV.Path.SectorSound
public import QED.FourLoop.GroupV.Path.Tie

/-!
# Rows whose labels with many lines are eliminated

A row of a table along the path is a combination of integrals. Relations of integration by parts,
each with a multiplier, remove the labels with many lines: a multiple `E` of the row is the sum of
the relations times their multipliers and of the integrals that remain, which are the functions of
stored records. A multiplier has one coefficient for each row, so it is stored like a label, with
one group for each row.

The kernel tests this one label at a time. A column has the coefficients of one label in the
relations, and in this column

  `multipliers * column + coefficient in the record = E * coefficient in the row`

is an equality of polynomials, tested as an equality of two natural numbers (`columnHolds`). The
columns are a second copy of the relations, sorted by labels; `Tie.lean` compares the two copies.
All tests can be done for a part of the columns at a time.

* `RelationsTest`: a part of the relations is true for the integrals.
* `ColumnsTest`: a part of the columns has the entries of the relations.
* `UpperTest`: all tests for a list of rows.
* `UpperTest.mul_sideVal_eq`: the multiple of a row is the sum of the values of its records.
* `sidesAgree`: two forms of a row have the same coefficients.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter QED.DimReg
open QED.Algebra.RowCert (Side Poly Pol2 ev)
open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq rec_eq)

noncomputable section

/-! ### Numbers for polynomials -/

/-- The positive part of an integer, or the negative part. -/
def signPart (b : Bool) (c : ℤ) : ℕ :=
  Int.rec (fun n => Bool.rec 0 n b) (fun n => Bool.rec (Nat.succ n) 0 b) c

/-- The terms of a polynomial with the sign `b` as a number with the digits of a group. -/
def polyPart (P : PackParams) (b : Bool) (q : Poly) : ℕ :=
  List.rec 0 (fun u _ s =>
    Nat.add (Nat.shiftLeft (signPart b u.2.2) (Nat.mul P.w (Nat.add u.1 (Nat.mul P.nz u.2.1)))) s) q

/-- The sum of the absolute values of the coefficients. -/
def polySize (q : Poly) : ℕ :=
  List.rec 0 (fun u _ s => Nat.add (Nat.add (signPart true u.2.2) (signPart false u.2.2)) s) q

/-- After multiplication by `z ^ a (d - 4) ^ b` the powers of `z` are below `s`, and those of
`d - 4` below `t`. -/
def polyInBox (a b s t : ℕ) (q : Poly) : Bool :=
  List.rec true (fun u _ r => lazyAnd (lazyAnd (Nat.blt (Nat.add u.1 a) s)
    (Nat.blt (Nat.add u.2.1 b) t)) r) q

/-- The coefficient of the label `κ` in a combination, terms with the sign `b`, as a number. -/
def sidePart (P : PackParams) (b : Bool) (κ : ℕ) (S : Side) : ℕ :=
  List.rec 0 (fun v _ s => cif Nat.beq v.1 κ then Nat.add (polyPart P b v.2) s else s) S

/-- The sum of the absolute values of all coefficients of a combination. -/
def sideSize (S : Side) : ℕ := List.rec 0 (fun v _ s => Nat.add (polySize v.2) s) S

/-- All coefficients of a combination lie in the box. -/
def sideInBox (a b s t : ℕ) (S : Side) : Bool :=
  List.rec true (fun v _ r => lazyAnd (polyInBox a b s t v.2) r) S

/-- The difference of the two parts is the integer. -/
private theorem signPart_sub (c : ℤ) : (signPart true c : ℤ) - signPart false c = c := by
  cases c with
  | ofNat n => simp [signPart]
  | negSucc n => simp [signPart, Int.negSucc_eq]

/-- The sum of the two parts is the absolute value. -/
private theorem signPart_add (c : ℤ) : signPart true c + signPart false c = c.natAbs := by
  cases c <;> simp [signPart]

/-- The number of a polynomial is its value at the point of the group. -/
theorem polyPart_sub (P : PackParams) (q : Poly) :
    (polyPart P true q : ℤ) - polyPart P false q =
      ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (polOf q) := by
  induction q with
  | nil => simp [polyPart, polOf]
  | cons u q ih =>
    have h (b : Bool) : polyPart P b (u :: q) =
      signPart b u.2.2 <<< (P.w * (u.1 + P.nz * u.2.1)) + polyPart P b q := rfl
    have h1 : polOf (u :: q) = ((u.2.2 : ℤ) : Pol2) *
      (QED.Algebra.RowCert.px ^ u.1 * QED.Algebra.RowCert.py ^ u.2.1) + polOf q := by
      simp [polOf]
    rw [h, h, h1, map_add, ← ih, map_mul, map_mul, map_pow, map_pow, map_intCast, Int.cast_id,
      QED.Algebra.RowCert.ev_px, QED.Algebra.RowCert.ev_py, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have h2 : ((2 : ℤ) ^ P.w) ^ u.1 * (2 ^ (P.w * P.nz)) ^ u.2.1 =
        2 ^ (P.w * (u.1 + P.nz * u.2.1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [h2]
    push_cast
    linear_combination (2 : ℤ) ^ (P.w * (u.1 + P.nz * u.2.1)) * signPart_sub u.2.2

/-- A polynomial in the box has small coefficients, also after a multiplication. -/
theorem polyInBox_sound {a b s t : ℕ} : ∀ {q : Poly}, polyInBox a b s t q = true →
    ∀ {E : Pol2} {k : ℕ}, Fac E k a b → Bd (E * polOf q) (k * polySize q) s t
  | [], _, E, k, _ => by
    simpa [polOf] using (Bd.zero _ _ _).mono (Nat.zero_le _) le_rfl le_rfl
  | u :: q, h, E, k, hE => by
    have h1 : lazyAnd (lazyAnd (Nat.blt (u.1 + a) s) (Nat.blt (u.2.1 + b) t))
      (polyInBox a b s t q) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq] at h1
    have h2 : polOf (u :: q) = polOf [u] + polOf q := by simp [polOf]
    have h3 : polySize (u :: q) = polySize [u] + polySize q := by
      have h4 (x) : polySize (u :: x) = signPart true u.2.2 + signPart false u.2.2 + polySize x :=
        rfl
      rw [h4, h4, show polySize [] = 0 from rfl, Nat.add_zero]
    rw [h2, h3, mul_add, Nat.mul_add]
    refine Bd.add ?_ (polyInBox_sound h1.2 hE)
    have h5 : Bd (polOf [u]) (polySize [u]) (u.1 + 1) (u.2.1 + 1) := by
      have h6 := Fac.polOf (a := u.1) (b := u.2.1) [u] (by simp)
        (f := 1) (B := 1) (s := 1) (t := 1) ?_
      · rw [mul_one, mul_one] at h6
        refine h6.mono ?_ (by omega) (by omega)
        rw [show polySize [u] = signPart true u.2.2 + signPart false u.2.2 + 0 from rfl,
          signPart_add]
        simp [nrm]
      · have h7 : (1 : Pol2) = ofDigits (fun _ _ => 1) 1 1 := by simp [ofDigits]
        rw [h7]
        exact Bd.ofDigits fun _ _ _ _ => by simp
    exact (hE h5).mono le_rfl (by omega) (by omega)

/-- The coefficient of the label `κ` in a combination, as a polynomial. -/
private def sidePoly (S : Side) (κ : ℕ) : Pol2 :=
  (S.map fun v => if v.1 = κ then polOf v.2 else 0).sum

/-- The value of a combination is the sum over a list of different labels that contains the labels
of the combination. -/
private theorem sum_sidePoly_mul {S : Side} {L : List ℕ} (h : L.Nodup) (hS : ∀ v ∈ S, v.1 ∈ L)
    (d z : ℝ) : (L.map fun κ => ev (z : ℂ) ((d : ℂ) - 4) (sidePoly S κ) *
      prob.packVal 14 d z κ).sum = sideVal S d z := by
  induction S with
  | nil => simp [sidePoly, sideVal]
  | cons v S ih =>
    have h1 (κ : ℕ) : ev (z : ℂ) ((d : ℂ) - 4) (sidePoly (v :: S) κ) * prob.packVal 14 d z κ =
        (if κ = v.1 then pv v.2 d z * prob.packVal 14 d z v.1 else 0) +
          ev (z : ℂ) ((d : ℂ) - 4) (sidePoly S κ) * prob.packVal 14 d z κ := by
      simp only [sidePoly, List.map_cons, List.sum_cons, map_add, add_mul]
      congr 1
      by_cases h : κ = v.1
      · subst h; simp [ev_polOf, pv]
      · simp [h, Ne.symm h]
    have h2 : sideVal (v :: S) d z = pv v.2 d z * prob.packVal 14 d z v.1 + sideVal S d z := by
      simp [sideVal]
    rw [h2, ← ih fun w hw => hS w (List.mem_cons_of_mem _ hw)]
    simp only [h1]
    rw [List.sum_map_add, List.sum_map_ite_eq, List.count_eq_one_of_mem h (hS v List.mem_cons_self)]
    simp

/-- The number of a coefficient of a combination is its value at the point of the group. -/
private theorem sidePart_sub (P : PackParams) (κ : ℕ) (S : Side) :
    (sidePart P true κ S : ℤ) - sidePart P false κ S =
      ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (sidePoly S κ) := by
  induction S with
  | nil => simp [sidePart, sidePoly]
  | cons v S ih =>
    have h (b : Bool) : sidePart P b κ (v :: S) = cif Nat.beq v.1 κ then
      polyPart P b v.2 + sidePart P b κ S else sidePart P b κ S := rfl
    have h1 : sidePoly (v :: S) κ = (if v.1 = κ then polOf v.2 else 0) + sidePoly S κ := by
      simp [sidePoly]
    rw [h, h, h1, map_add, ← ih]
    simp only [rec_eq, Nat.beq_eq]
    split_ifs with h2
    · rw [← polyPart_sub]
      push_cast
      ring
    · simp

/-- The coefficients of a combination in the box are small, also after a multiplication. -/
private theorem sideInBox_sound {a b s t : ℕ} (κ : ℕ) : ∀ {S : Side}, sideInBox a b s t S = true →
    ∀ {E : Pol2} {k : ℕ}, Fac E k a b → Bd (E * sidePoly S κ) (k * sideSize S) s t
  | [], _, E, k, _ => by
    simpa [sidePoly] using (Bd.zero _ _ _).mono (Nat.zero_le _) le_rfl le_rfl
  | v :: S, h, E, k, hE => by
    have h1 : lazyAnd (polyInBox a b s t v.2) (sideInBox a b s t S) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    have h2 : sidePoly (v :: S) κ = (if v.1 = κ then polOf v.2 else 0) + sidePoly S κ := by
      simp [sidePoly]
    rw [h2, show sideSize (v :: S) = polySize v.2 + sideSize S from rfl, mul_add, Nat.mul_add]
    refine Bd.add ?_ (sideInBox_sound κ h1.2 hE)
    split_ifs
    · exact polyInBox_sound h1.1 hE
    · rw [mul_zero]
      exact (Bd.zero _ _ _).mono (Nat.zero_le _) le_rfl le_rfl

/-! ### The data and the tests -/

/-- A row that is eliminated: `factor` times the combination `side` is the sum of the relations with
their multipliers and of the integrals that remain. These are the functions of stored records with
the integers 1 and without powers in the denominators. -/
structure UpperRow where
  /-- The multiple of the row. -/
  factor : Poly
  /-- A bound of the powers of `z` in `factor`. -/
  degZ : ℕ
  /-- A bound of the powers of `d - 4` in `factor`. -/
  degE : ℕ
  /-- The row. -/
  side : Side
  /-- The numbers of the columns of the labels in `side`. -/
  places : List ℕ
  /-- A bound of the bits of a digit in the records. -/
  bits : ℕ
  /-- The digits of the group that belongs to the row. -/
  cls : DigitClass

/-- The column of a label: its coefficients in the relations. The labels in the two lists are the
multipliers, their numbers are the numbers of the relations. -/
structure UpperColumn where
  /-- The terms with positive coefficients. -/
  pos : ShortTerms
  /-- The terms with negative coefficients. -/
  neg : ShortTerms
  /-- The places of the terms of `pos` among the positive terms of the relations. -/
  posPlaces : List ℕ
  /-- The places of the terms of `neg` among the negative terms of the relations. -/
  negPlaces : List ℕ

/-- The columns with their numbers, which begin with `n`, in the form for `checkColumns`. -/
def numberedColumns (f : UpperColumn → ShortTerms × List ℕ) (cols : List (List UpperColumn)) :
    ℕ → List (ℕ × ShortTerms × List ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × ShortTerms × List ℕ)) (fun _ => []) (fun r _ ih =>
    List.rec (motive := fun _ => ℕ → List (ℕ × ShortTerms × List ℕ)) ih (fun c _ ih' n =>
      (n, f c) :: force (Nat.succ n) ih') r) cols

/-- The number of the columns, plus `n`. -/
def columnTotal (cols : List (List UpperColumn)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun n => n) (fun r _ ih =>
    List.rec (motive := fun _ => ℕ → ℕ) ih (fun _ _ ih' n => force (Nat.succ n) ih') r) cols

/-- All numbers of labels are below `R`. -/
def termsBelow (R : ℕ) (l : ShortTerms) : Bool :=
  ShortTerms.rec true (fun L _ s => lazyAnd (Nat.blt L.id R) s)
    (fun _ L _ s => lazyAnd (Nat.blt L.id R) s) l

/-- The coefficients of a column have powers of `z` up to `a` and powers of `d - 4` up to `b`, their
norm is at most `N`, and there are `R` relations. -/
def columnShape (a b N R : ℕ) (c : UpperColumn) : Bool :=
  lazyAnd (lazyAnd (shortDegreesLe a b c.pos) (shortDegreesLe a b c.neg))
    (lazyAnd (Nat.ble (Nat.add (termNorm c.pos) (termNorm c.neg)) N)
      (lazyAnd (termsBelow R c.pos) (termsBelow R c.neg)))

/-- The entries of the table for the multipliers in the columns, in their order. -/
def columnEntries (T : ℕ → Label) (cols : List (List UpperColumn)) : List (List (List Label)) :=
  List.rec [] (fun r _ s => List.rec [] (fun c _ u =>
    termEntries T c.pos (termEntries T c.neg []) :: u) r :: s) cols

/-- The multipliers in the columns, in their order. -/
def columnKeys (cols : List (List UpperColumn)) : List (List (List Label)) :=
  List.rec [] (fun r _ s => List.rec [] (fun c _ u =>
    termKeys c.pos (termKeys c.neg []) :: u) r :: s) cols

/-- The packed labels with the numbers from `n` on, `count` of them, increase, the first is not
below `lo`, and all are below `hi`. -/
def keysIncreasing (label : ℕ → Label) (hi count : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ lo => Nat.ble lo hi) (fun _ ih n lo =>
    force (label n).key fun κ => lazyAnd (Nat.ble lo κ)
      (force (Nat.succ n) fun m => ih m (Nat.succ κ))) count

/-- The labels of a combination are the labels with the numbers in the list, all below `n`. -/
def sideFound (label : ℕ → Label) (n : ℕ) (S : Side) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true) (fun v _ ih p =>
    List.rec (motive := fun _ => Bool) false (fun i q _ =>
      lazyAnd (lazyAnd (Nat.blt i n) (Nat.beq (label i).key v.1)) (ih q)) p) S

/-- **The test of a row without its columns.** `P` are the parameters of its group, `n` is the
number of the columns. The last condition says that no digit is too large. -/
def rowShape (a b N : ℕ) (P : PackParams) (label : ℕ → Label) (n : ℕ) (W : UpperRow) : Bool :=
  lazyAnd (lazyAnd (paramsAdmissible a b P) (lazyAnd (Nat.beq P.ts 1) (checkClass P W.cls))) <|
  lazyAnd (lazyAnd (polyInBox 0 0 (Nat.succ W.degZ) (Nat.succ W.degE) W.factor)
    (sideInBox W.degZ W.degE P.nz P.nh W.side)) <|
  lazyAnd (sideFound label n W.side W.places) <|
  lazyAnd (Nat.ble W.bits P.w) (Nat.blt (Nat.add (Nat.add (Nat.mul N (twoPow P.ht))
    (twoPow W.bits)) (Nat.mul (polySize W.factor) (sideSize W.side))) (twoPow (Nat.pred P.w)))

/-- The multipliers `r, ..., r + n - 1` have small values in the group `g`. -/
def multipliersSmall (P : PackParams) (g : ℕ) (vector : ℕ → Label) (r n : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (smallLabelInGroup P g (vector (Nat.add r i))) s) n

/-- The function `a` of a record has the integer 1, and its digits fit the group. -/
def functionFits (P : PackParams) (bits : ℕ) (V : StoredValue) (a : ℕ) : Bool :=
  lazyAnd (Nat.beq (functionInteger V.x a) 1)
    (lazyAnd (Nat.ble (shortField V.x a 480) P.nh) (withBlock V.B (shortField V.x a 448)
      (fun b => lazyAnd (Nat.ble b.b bits) (Nat.ble b.z P.nz)) false))

/-- **The test of a row in the column of the label `κ`**: the multipliers times the column and the
number `s - t` of the function that remains add up to `factor` times the coefficient of the row. -/
def columnHolds (P : PackParams) (g : ℕ) (W : UpperRow) (κ s t : ℕ) (c : UpperColumn) : Bool :=
  Nat.beq (Nat.add (Nat.add (relationSide P c.pos c.neg g) s)
      (Nat.add (Nat.mul (polyPart P true W.factor) (sidePart P false κ W.side))
        (Nat.mul (polyPart P false W.factor) (sidePart P true κ W.side))))
    (Nat.add (Nat.add (relationSide P c.neg c.pos g) t)
      (Nat.add (Nat.mul (polyPart P true W.factor) (sidePart P true κ W.side))
        (Nat.mul (polyPart P false W.factor) (sidePart P false κ W.side))))

/-- The test of a row in all columns of a list, which have the numbers from `n` on. The functions of
the record `V` have the order of the columns, and `a` is the number of the first one that is not
used before; at the end all are used. -/
def columnsHold (P : PackParams) (g : ℕ) (W : UpperRow) (V : StoredValue) (label : ℕ → Label)
    (cols : List (List UpperColumn)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => Nat.beq a V.n) (fun r _ ih =>
    List.rec (motive := fun _ => ℕ → ℕ → Bool) ih (fun c _ ih' n a =>
      force (label n).key fun κ => cif Nat.beq (columnAndPowers V.x a) κ then
        lazyAnd (lazyAnd (functionFits P W.bits V a) (columnHolds P g W κ
          (numeratorDigits W.cls V a) (numeratorBias W.cls V a) c))
          (force (Nat.succ n) fun m => force (Nat.succ a) (ih' m))
      else lazyAnd (columnHolds P g W κ 0 0 c) (force (Nat.succ n) fun m => ih' m a)) r) cols

/-- **The test of a row in a part of the columns**, which begins with the column `n`. The record `V`
has the integrals that remain and belong to this part. -/
def rowHolds (P : PackParams) (g : ℕ) (W : UpperRow) (V : StoredValue) (label : ℕ → Label)
    (cols : List (List UpperColumn)) (n : ℕ) : Bool :=
  lazyAnd (checkBlocks V.B) (columnsHold P g W V label cols n 0)

/-- The entries of the table with the numbers from `r` on, in the form of the list `Q`. -/
def relationTable (relation : ℕ → Relation) (Q : List (List Relation)) :
    ℕ → List (List Relation) :=
  List.rec (motive := fun _ => ℕ → List (List Relation)) (fun _ => []) (fun q _ ih r =>
    (q.zipIdx r).map (fun u => relation u.2) :: ih (r + q.length)) Q

/-- **The test of a part of the relations**, those with the numbers from `r` on and below `r'`. `Q`
are their meanings, and `label` is the table of the labels of the integrals. -/
structure RelationsTest (t : ℕ → Template) (m : ℕ → MomentumChange) (z : ℕ → ZeroSector)
    (label : ℕ → Label) (relation : ℕ → Relation) (Q : List (List RelationSource)) (r r' : ℕ) :
    Prop where
  /-- Each relation is a multiple of a relation of integration by parts, after changes of the loop
  momenta. -/
  sources : every (checkSource t m z) Q = true
  /-- The relations are the entries of the table. -/
  table : relationTable relation (Q.map (List.map RelationSource.r)) r =
    Q.map (List.map RelationSource.r)
  /-- The labels of the relations are entries of the table of the labels. -/
  labels : relationEntries label (Q.map (List.map RelationSource.r)) =
    relationKeys (Q.map (List.map RelationSource.r))
  /-- The number of the relations. -/
  count : r + (Q.map List.length).sum = r'

/-- **The test of a part of the columns** without the rows: the columns with the numbers from `n` on
and below `n'`. Before this part `p` positive and `q` negative terms of the relations are used,
after it `p'` and `q'`. There are `R` relations; `a`, `b` and `N` bound the coefficients. -/
structure ColumnsTest (vector : ℕ → Label) (relation : ℕ → Relation) (R a b N : ℕ)
    (cols : List (List UpperColumn)) (n n' p p' q q' : ℕ) : Prop where
  /-- The coefficients are bounded. -/
  shape : every (columnShape a b N R) cols = true
  /-- The multipliers are entries of the table. -/
  vectors : columnEntries vector cols = columnKeys cols
  /-- The positive terms are those of the relations. -/
  positive : checkColumns (fun r => (relation r).p) R p'
    (numberedColumns (fun c => (c.pos, c.posPlaces)) cols n) n p = true
  /-- The negative terms are those of the relations. -/
  negative : checkColumns (fun r => (relation r).n) R q'
    (numberedColumns (fun c => (c.neg, c.negPlaces)) cols n) n q = true
  /-- The number of the columns. -/
  count : columnTotal cols n = n'

/-- **All tests for the rows `row g`, `g < G`.** The columns come in `J` parts; `part j` begins with
the column `start j`, and before it `used j` positive and `used' j` negative terms of the relations
are used. The integrals that remain in the row `g` and belong to this part are the functions of
`record j g`. The table `label` has the labels of the columns, the table `vector` the multipliers of
the `R` relations. -/
structure UpperTest (label vector : ℕ → Label) (relation : ℕ → Relation) (R a b N : ℕ)
    (P : ℕ → PackParams) (G : ℕ) (row : ℕ → UpperRow) (J : ℕ)
    (part : ℕ → List (List UpperColumn)) (record : ℕ → ℕ → StoredValue)
    (low start used used' : ℕ → ℕ) : Prop where
  /-- The rows without their columns. -/
  shape : ∀ g < G, rowShape a b N (P g) label (start J) (row g) = true
  /-- The multipliers have small values, tested in parts of 200. -/
  multipliers : ∀ g < G, ∀ i ≤ R / 200, multipliersSmall (P g) g vector (200 * i) 200 = true
  /-- The packed labels of the columns increase. Those of the part `j` lie between `low j` and
  `low (j + 1)`. -/
  keys : ∀ j < J, keysIncreasing label (low (j + 1)) (start (j + 1) - start j) (start j) (low j) =
    true
  /-- The packed labels are below `2 ^ 64`. -/
  low_le : low J ≤ 2 ^ 64
  /-- The parts of the columns. -/
  columns : ∀ j < J, ColumnsTest vector relation R a b N (part j) (start j) (start (j + 1))
    (used j) (used (j + 1)) (used' j) (used' (j + 1))
  /-- The rows in the parts of the columns. -/
  rows : ∀ g < G, ∀ j < J, rowHolds (P g) g (row g) (record j g) label (part j) (start j) = true
  /-- The first part begins at the beginning. -/
  first : start 0 = 0 ∧ used 0 = 0 ∧ used' 0 = 0
  /-- All positive terms of the relations are used. -/
  allUsed : used J = entryCount (fun r => (relation r).p) R 0
  /-- All negative terms of the relations are used. -/
  allUsed' : used' J = entryCount (fun r => (relation r).n) R 0

/-! ### One column -/

/-- The number of the group `g` in a list of values is small. -/
private theorem smallNumber_of_group {P : PackParams} {g k v : ℕ} {s : Bool} :
    ∀ {vs : GroupValues}, smallInGroup P g vs = true → groupValue vs g = some (k, s, v) →
      smallNumber P k v = true
  | .z, _, h2 => by simp [groupValue] at h2
  | .c g' k' s' v' l, h1, h2 => by
    have h3 : (cif Nat.beq g' g then lazyAnd (smallNumber P k' v') (smallInGroup P g l) else
      smallInGroup P g l) = true := h1
    simp only [rec_eq, Nat.beq_eq] at h3
    rw [groupValue] at h2
    split_ifs at h2 h3
    · rw [lazyAnd_eq, Bool.and_eq_true] at h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact h3.1
    · exact smallNumber_of_group h3 h2

/-- The value of a label with a small entry in the group `g`: its lanes and their size. -/
theorem labelNumber_inGroup {P : PackParams} {g : ℕ} {L : Label}
    (h : smallLabelInGroup P g L = true) (hP : ParamsFit P) :
    labelNumber L g = ∑ t ∈ Finset.range P.ts, ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz))
      (labelPoly P L g t) * 2 ^ (P.w * P.nz * P.nh * t) ∧
        ∀ t, Bd (labelPoly P L g t) (2 ^ P.ht) P.zm P.em := by
  rcases hl : groupValue L.vs g with _ | ⟨k, s, v⟩
  · simp only [labelNumber, labelPoly, hl, map_zero, zero_mul, Finset.sum_const_zero, true_and]
    exact fun _ => Bd.zero _ _ _
  · have hl' : groupValue (.c g k s v .z) g = some (k, s, v) := by simp [groupValue]
    have hs : smallLabel (fun _ => P) ⟨0, 0, .c g k s v .z⟩ = true := by
      change lazyAnd (smallNumber P k v) true = true
      rw [lazyAnd_eq, smallNumber_of_group h hl]
      rfl
    have h1 := labelNumber_sound (g := g) hs rfl hP
    simp only [labelNumber, labelPoly, hl, hl'] at h1 ⊢
    exact h1

/-- The value of a label in a group with one lane. -/
private theorem labelNumber_oneLane {P : PackParams} {g : ℕ} {L : Label}
    (h : smallLabelInGroup P g L = true) (hP : ParamsFit P) (ht : P.ts = 1) :
    ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (labelPoly P L g 0) = labelNumber L g := by
  rw [(labelNumber_inGroup h hP).1, ht, Finset.sum_range_one, mul_zero, pow_zero, mul_one]

/-- A combination of multipliers in the group `g`, as a polynomial. -/
private def termsPoly (P : PackParams) (g : ℕ) (l : ShortTerms) : Pol2 :=
  (l.list.map fun u => u.1.pol * labelPoly P u.2 g 0).sum

/-- The number of a combination of multipliers is its value at the point of the group. -/
private theorem termSum_eq_ev {P : PackParams} {g : ℕ} (hP : ParamsFit P) (ht : P.ts = 1)
    {l : ShortTerms} (h : ∀ u ∈ l.list, smallLabelInGroup P g u.2 = true) :
    (termSum P l g true : ℤ) - termSum P l g false =
      ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (termsPoly P g l) := by
  rw [termSum_sub, termsPoly, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun u hu => ?_)
  simp only [Function.comp_apply, map_mul, ShortPoly.ev, labelNumber_oneLane (h u hu) hP ht]

/-- The coefficients of a column have bounded powers. -/
private theorem shortDegreesLe_mem {a b : ℕ} : ∀ {l : ShortTerms}, shortDegreesLe a b l = true →
    ∀ u ∈ l.list, degreesLe u.1 a b = true
  | .z, _, u, hu => by simp [ShortTerms.list] at hu
  | .o L l, h, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · change lazyAnd (lazyAnd (Nat.ble 0 a) (Nat.ble 0 b)) true = true
      simp [lazyAnd_eq]
    · exact shortDegreesLe_mem (l := l) h u hu
  | .c k L l, h, u, hu => by
    have h1 : lazyAnd (degreesLe k a b) (shortDegreesLe a b l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [h1.1, shortDegreesLe_mem h1.2 u hu]

/-- The numbers of the labels are below `R`. -/
private theorem termsBelow_mem {R : ℕ} : ∀ {l : ShortTerms}, termsBelow R l = true →
    ∀ u ∈ l.list, u.2.id < R
  | .z, _, u, hu => by simp [ShortTerms.list] at hu
  | .o L l, h, u, hu | .c _ L l, h, u, hu => by
    have h1 : lazyAnd (Nat.blt L.id R) (termsBelow R l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq] at h1
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [h1.1, termsBelow_mem h1.2 u hu]

/-- A combination of multipliers has small coefficients. -/
private theorem termsPoly_bound {P : PackParams} {a b g : ℕ} (hP : ParamsFit P)
    (ha : P.zm + a ≤ P.nz) (hb : P.em + b ≤ P.nh) {l : ShortTerms}
    (h : ∀ u ∈ l.list, smallLabelInGroup P g u.2 = true) (hd : shortDegreesLe a b l = true) :
    Bd (termsPoly P g l) (termNorm l * 2 ^ P.ht) P.nz P.nh := by
  have h1 := shortDegreesLe_mem hd
  rw [termNorm_eq, termsPoly]
  generalize l.list = L at h h1
  induction L with
  | nil => simpa using Bd.zero 0 _ _
  | cons u L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul]
    exact ((ShortPoly.fac (h1 u List.mem_cons_self))
      ((labelNumber_inGroup (h u List.mem_cons_self) hP).2 0)).mono le_rfl ha hb |>.add
        (ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
          fun v hv => h1 v (List.mem_cons_of_mem _ hv))

/-- A digit of a block with at most `n` bits. -/
private theorem dig_bound {B : DigitBlock} {n : ℕ} (h : B.b ≤ n) (m : ℕ) : |B.dig m| ≤ 2 ^ n := by
  have h1 : B.x / 2 ^ (B.b * m) % 2 ^ B.b < 2 ^ B.b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ B.b ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos h
  have h3 : 2 ^ (B.b - 1) ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h4 : ((B.x / 2 ^ (B.b * m) % 2 ^ B.b : ℕ) : ℤ) < 2 ^ n := by exact_mod_cast h1.trans_le h2
  have h5 : (2 : ℤ) ^ (B.b - 1) ≤ 2 ^ n := by exact_mod_cast h3
  rw [DigitBlock.dig, abs_le]
  constructor <;> linarith [Int.natCast_nonneg (B.x / 2 ^ (B.b * m) % 2 ^ B.b),
    show (0 : ℤ) ≤ 2 ^ (B.b - 1) by positivity]

/-- What the test of a function of the record says: its numerator has small coefficients, and the
difference of the two numbers is its value at the point of the group. -/
private theorem functionFits_sound {P : PackParams} {c : DigitClass} {n a : ℕ} {V : StoredValue}
    (hc : checkClass P c = true) (hB : checkBlocks V.B = true) (hw : n ≤ P.w)
    (h : functionFits P n V a = true) :
    functionInteger V.x a = 1 ∧ Bd (V.num a) (2 ^ n) P.nz P.nh ∧
      (numeratorDigits c V a : ℤ) - numeratorBias c V a =
        ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) (V.num a) := by
  simp only [functionFits, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hc' : c.w = P.w ∧ c.nz = P.nz := by
    have h4 : lazyAnd (Nat.beq P.w c.w) (Nat.beq P.nz c.nz) = true := hc
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h4
    exact ⟨h4.1.symm, h4.2.symm⟩
  refine ⟨h1, ?_, ?_⟩
  · unfold StoredValue.num
    refine withBlock_of (P := fun q => Bd q (2 ^ n) P.nz P.nh) (fun b hb => ?_) V.B _ h3
    simp only [Bool.and_eq_true, Nat.ble_eq] at hb
    rw [DigitBlock.pol]
    refine (Bd.ofDigits (B := 2 ^ n) fun i _ j _ => ?_).mono le_rfl hb.2 h2
    exact_mod_cast dig_bound hb.1 _
  · rw [blockSound c V a hB fun b hb => ?_, hc'.1, hc'.2]
    have h4 : (withBlock V.B (shortField V.x a 448) some none).elim False
        fun b => b.b ≤ n ∧ b.z ≤ P.nz := by
      refine withBlock_of (P := fun q : Option DigitBlock => q.elim False
        fun b => b.b ≤ n ∧ b.z ≤ P.nz) (fun b hb => ?_) V.B _ h3
      simpa using hb
    rw [show withBlock V.B (shortField V.x a 448) (fun b => some b) none = some b
      from hb] at h4
    exact ⟨hc'.1 ▸ h4.1.trans hw, hc'.2 ▸ h4.2⟩

/-- What the test of a row without its columns says. -/
private theorem rowShape_sound {a b N n : ℕ} {P : PackParams} {label : ℕ → Label} {W : UpperRow}
    (h : rowShape a b N P label n W = true) :
    (ParamsFit P ∧ P.zm + a ≤ P.nz ∧ P.em + b ≤ P.nh ∧ P.ts = 1) ∧
      (checkClass P W.cls = true ∧ W.bits ≤ P.w) ∧
      (Fac (polOf W.factor) (polySize W.factor) W.degZ W.degE ∧
        sideInBox W.degZ W.degE P.nz P.nh W.side = true) ∧
      sideFound label n W.side W.places = true ∧
      2 * (N * 2 ^ P.ht + 2 ^ W.bits + polySize W.factor * sideSize W.side) < 2 ^ P.w := by
  simp only [rowShape, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h8, h9⟩ := h
  have hP := paramsFit_of_admissible h1
  simp only [paramsAdmissible, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  obtain ⟨h10, -, h11, h12, -⟩ := h1
  refine ⟨⟨hP, h11, h12, h2⟩, ⟨h3, h8⟩, ⟨?_, h5⟩, h6, ?_⟩
  · have h13 : ∀ {q : Poly}, polyInBox 0 0 (W.degZ + 1) (W.degE + 1) q = true →
        (∀ u ∈ q, u.1 ≤ W.degZ ∧ u.2.1 ≤ W.degE) ∧ nrm q = polySize q := by
      intro q hq
      induction q with
      | nil => exact ⟨by simp, rfl⟩
      | cons u q ih =>
        have h14 : lazyAnd (lazyAnd (Nat.blt (u.1 + 0) (W.degZ + 1)) (Nat.blt (u.2.1 + 0)
          (W.degE + 1))) (polyInBox 0 0 (W.degZ + 1) (W.degE + 1) q) = true := hq
        simp only [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq] at h14
        obtain ⟨h15, h16⟩ := ih h14.2
        refine ⟨List.forall_mem_cons.2 ⟨by omega, h15⟩, ?_⟩
        rw [show polySize (u :: q) = signPart true u.2.2 + signPart false u.2.2 + polySize q
          from rfl, signPart_add, ← h16]
        simp [nrm]
    obtain ⟨h14, h15⟩ := h13 h4
    exact h15 ▸ Fac.polOf W.factor h14
  · have h13 : N * 2 ^ P.ht + 2 ^ W.bits + polySize W.factor * sideSize W.side < 2 ^ (P.w - 1) := h9
    have h14 : 2 ^ P.w = 2 ^ (P.w - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega

/-- **The test of a column is an equality of polynomials.** -/
private theorem columnHolds_sound {a b N n R κ s t g : ℕ} {P : PackParams} {label : ℕ → Label}
    {W : UpperRow} (hW : rowShape a b N P label n W = true) {c : UpperColumn}
    (hs : columnShape a b N R c = true)
    (hp : ∀ u ∈ c.pos.list, smallLabelInGroup P g u.2 = true)
    (hn : ∀ u ∈ c.neg.list, smallLabelInGroup P g u.2 = true) {q : Pol2}
    (hq : Bd q (2 ^ W.bits) P.nz P.nh)
    (hst : (s : ℤ) - t = ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) q)
    (h : columnHolds P g W κ s t c = true) :
    termsPoly P g c.pos - termsPoly P g c.neg + q = polOf W.factor * sidePoly W.side κ := by
  obtain ⟨⟨hP, ha, hb, ht⟩, -, ⟨hE, hS⟩, -, hw⟩ := rowShape_sound hW
  simp only [columnShape, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hs
  rw [Nat.add_eq] at h3
  have neg {f : Pol2} {B s t : ℕ} (h : Bd f B s t) : Bd (-f) B s t := by
    rw [show -f = ((-1 : ℤ) : Pol2) * f by push_cast; ring]
    exact (Fac.intCast (-1) h).mono (by simp) le_rfl le_rfl
  have h4 := ((termsPoly_bound hP ha hb hp h1).add (neg (termsPoly_bound hP ha hb hn h2))).add
    (hq.add (neg (sideInBox_sound κ hS hE)))
  have h6 := termSum_eq_ev hP ht hp
  have h7 := termSum_eq_ev hP ht hn
  have h8 := polyPart_sub P W.factor
  have h9 := sidePart_sub P κ W.side
  have h10 := Nat.eq_of_beq_eq_true h
  simp only [relationSide, Nat.add_eq, Nat.mul_eq] at h10
  zify at h10
  have h5 := eq_zero_of_dvd h4 (lt_of_le_of_lt ?_ hw) le_rfl (Dvd.intro 0 ?_)
  · linear_combination h5
  · have := Nat.mul_le_mul_right (2 ^ P.ht) h3
    rw [Nat.add_mul] at this
    omega
  · simp only [map_add, map_neg, map_mul]
    rw [← h6, ← h7, ← h8, ← h9, ← hst]
    linear_combination -h10

/-! ### All columns of a part -/

/-- `numberedColumns` as a list. -/
private theorem numberedColumns_eq (f : UpperColumn → ShortTerms × List ℕ) :
    ∀ (cols : List (List UpperColumn)) (n : ℕ),
      numberedColumns f cols n = (cols.flatten.zipIdx n).map fun u => (u.2, f u.1)
  | [], _ => rfl
  | r :: cols, n => by
    induction r generalizing n with
    | nil => exact numberedColumns_eq f cols n
    | cons c r ih =>
      have h : numberedColumns f ((c :: r) :: cols) n =
        (n, f c) :: force (n + 1) (numberedColumns f (r :: cols)) := rfl
      rw [h, force_eq, ih]
      simp [List.zipIdx_cons]

/-- `columnTotal` as a length. -/
private theorem columnTotal_eq : ∀ (cols : List (List UpperColumn)) (n : ℕ),
    columnTotal cols n = n + cols.flatten.length
  | [], _ => rfl
  | r :: cols, n => by
    induction r generalizing n with
    | nil => exact columnTotal_eq cols n
    | cons c r ih =>
      have h : columnTotal ((c :: r) :: cols) n =
        force (n + 1) (columnTotal (r :: cols)) := rfl
      rw [h, force_eq, ih]
      simp only [List.flatten_cons, List.cons_append, List.length_cons]
      omega

/-- The multipliers in the columns are entries of the table. -/
private theorem columnKeys_mem {T : ℕ → Label} : ∀ {cols : List (List UpperColumn)},
    columnEntries T cols = columnKeys cols → ∀ c ∈ cols.flatten,
      (∀ u ∈ c.pos.list, T u.2.id = u.2) ∧ ∀ u ∈ c.neg.list, T u.2.id = u.2
  | [], _, c, hc => by simp at hc
  | r :: cols, h, c, hc => by
    induction r with
    | nil => exact columnKeys_mem (cols := cols) (List.cons_eq_cons.1 h).2 c (by simpa using hc)
    | cons c' r ih =>
      obtain ⟨h1, h2⟩ := List.cons_eq_cons.1 h
      obtain ⟨h3, h4⟩ := List.cons_eq_cons.1 h1
      rcases List.mem_cons.1 (show c ∈ c' :: (r ++ cols.flatten) from hc) with rfl | hc
      · rw [termEntries_eq, termEntries_eq, termKeys_eq, termKeys_eq, List.append_nil,
          List.append_nil] at h3
        obtain ⟨h5, h6⟩ := List.append_inj h3 (by simp)
        exact ⟨List.map_inj_left.1 h5, List.map_inj_left.1 h6⟩
      · exact ih (List.cons_eq_cons.2 ⟨h4, h2⟩) hc

/-- The part of the equality of a row that belongs to one column, times the integral. -/
private def columnValue (P : PackParams) (g : ℕ) (W : UpperRow) (label : ℕ → Label) (x y : ℂ)
    (J : ℕ → ℂ) (u : UpperColumn × ℕ) : ℂ :=
  (ev x y (termsPoly P g u.1.pos) - ev x y (termsPoly P g u.1.neg) -
    ev x y (polOf W.factor) * ev x y (sidePoly W.side (label u.2).key)) * J (label u.2).key

/-- The functions of the record `V` from the number `f` on have the integer 1 and no powers, and
with the columns `cols` they satisfy the equality of the row. -/
private def RowSum (P : PackParams) (g : ℕ) (W : UpperRow) (V : StoredValue) (label : ℕ → Label)
    (cols : List (UpperColumn × ℕ)) (f : ℕ) : Prop :=
  f ≤ V.n ∧ (∀ u, f ≤ u → u < V.n → columnAndPowers V.x u < 2 ^ 64 ∧ functionInteger V.x u = 1) ∧
    ∀ (x y : ℂ) (J : ℕ → ℂ), (cols.map (columnValue P g W label x y J)).sum +
      ∑ u ∈ Finset.Ico f V.n, ev x y (V.num u) * J (columnAndPowers V.x u) = 0

/-- The test of a row in a list of columns gives the equality of the row for this list. -/
private theorem columnsHold_sound {a b N m R g : ℕ} {P : PackParams} {label : ℕ → Label}
    {W : UpperRow} (hW : rowShape a b N P label m W = true) {V : StoredValue}
    (hV : checkBlocks V.B = true) : ∀ {cols : List (List UpperColumn)} {n f : ℕ},
      (∀ c ∈ cols.flatten, columnShape a b N R c = true ∧
        (∀ u ∈ c.pos.list, smallLabelInGroup P g u.2 = true) ∧
          ∀ u ∈ c.neg.list, smallLabelInGroup P g u.2 = true) →
      (∀ i < n + cols.flatten.length, (label i).key < 2 ^ 64) →
      columnsHold P g W V label cols n f = true →
        RowSum P g W V label (cols.flatten.zipIdx n) f
  | [], n, f, _, _, h => by
    obtain rfl : f = V.n := Nat.eq_of_beq_eq_true h
    exact ⟨le_rfl, fun u h1 h2 => absurd h1 (not_le.2 h2), fun x y J => by simp⟩
  | r :: cols, n, f, hc, hk, h => by
    induction r generalizing n f with
    | nil =>
      exact columnsHold_sound hW hV (cols := cols) (by simpa using hc) (by simpa using hk) h
    | cons c r ih =>
      have h1 : (force (label n).key fun κ => cif Nat.beq (columnAndPowers V.x f) κ then
          lazyAnd (lazyAnd (functionFits P W.bits V f) (columnHolds P g W κ
            (numeratorDigits W.cls V f) (numeratorBias W.cls V f) c))
            (force (n + 1) fun m => force (f + 1) (columnsHold P g W V label (r :: cols) m))
        else lazyAnd (columnHolds P g W κ 0 0 c)
          (force (n + 1) fun m => columnsHold P g W V label (r :: cols) m f)) = true := h
      simp only [force_eq, rec_eq, Nat.beq_eq] at h1
      obtain ⟨h2, h3, h4⟩ := hc c (by simp)
      have h5 (f₁ : ℕ) := ih (n + 1) f₁ (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))
        (fun i hi => hk i (by
          simp only [List.flatten_cons, List.cons_append, List.length_cons] at hi ⊢; omega))
      have h6 : ((c :: r) :: cols).flatten.zipIdx n =
          (c, n) :: (r :: cols).flatten.zipIdx (n + 1) := by
        simp [List.zipIdx_cons]
      obtain ⟨-, ⟨h7, h8⟩, -⟩ := rowShape_sound hW
      rw [h6]
      split_ifs at h1 with h10
      · simp only [lazyAnd_eq, Bool.and_eq_true] at h1
        obtain ⟨⟨h11, h12⟩, h13⟩ := h1
        obtain ⟨h14, h15, h16⟩ := functionFits_sound h7 hV h8 h11
        have h17 := columnHolds_sound hW h2 h3 h4 h15 h16 h12
        obtain ⟨h18, h19, h20⟩ := h5 _ h13
        refine ⟨by omega, fun u h21 h22 => ?_, fun x y J => ?_⟩
        · rcases h21.eq_or_lt with rfl | h21
          exacts [⟨h10 ▸ hk n (by simp), h14⟩, h19 u h21 h22]
        · rw [Finset.sum_eq_sum_Ico_succ_bot h18, h10, List.map_cons, List.sum_cons, columnValue]
          have h21 := congrArg (ev x y) h17
          simp only [map_add, map_sub, map_mul] at h21
          linear_combination J (label n).key * h21 + h20 x y J
      · simp only [lazyAnd_eq, Bool.and_eq_true] at h1
        have h17 := columnHolds_sound hW h2 h3 h4
          ((Bd.zero 0 _ _).mono (Nat.zero_le _) le_rfl le_rfl) (by simp) h1.1
        obtain ⟨h18, h19, h20⟩ := h5 _ h1.2
        refine ⟨h18, h19, fun x y J => ?_⟩
        rw [List.map_cons, List.sum_cons, columnValue]
        have h21 := congrArg (ev x y) h17
        simp only [map_add, map_sub, map_mul, map_zero] at h21
        linear_combination J (label n).key * h21 + h20 x y J

/-- **The test of a row in a part of the columns** gives the equality of the row for this part. -/
private theorem rowHolds_sound {a b N m R g n : ℕ} {P : PackParams} {label : ℕ → Label}
    {W : UpperRow} (hW : rowShape a b N P label m W = true) {V : StoredValue}
    {cols : List (List UpperColumn)} (hc : ∀ c ∈ cols.flatten, columnShape a b N R c = true ∧
      (∀ u ∈ c.pos.list, smallLabelInGroup P g u.2 = true) ∧
        ∀ u ∈ c.neg.list, smallLabelInGroup P g u.2 = true)
    (hk : ∀ i < n + cols.flatten.length, (label i).key < 2 ^ 64)
    (h : rowHolds P g W V label cols n = true) (F : ℕ → Factor) (x y : ℂ) (J : ℕ → ℂ) :
    ((cols.flatten.zipIdx n).map (columnValue P g W label x y J)).sum + V.val F J x y = 0 := by
  rw [rowHolds, lazyAnd_eq, Bool.and_eq_true] at h
  obtain ⟨-, h1, h2⟩ := columnsHold_sound hW h.1 hc hk h.2
  rw [← h2 x y J, ← Finset.range_eq_Ico, StoredValue.val]
  refine congrArg _ (Finset.sum_congr rfl fun u hu => ?_)
  obtain ⟨h6, h7⟩ := h1 u (Nat.zero_le _) (Finset.mem_range.1 hu)
  rw [h7, Nat.div_eq_of_lt h6, Nat.mod_eq_of_lt h6]
  simp [denominator]

/-! ### The relations -/

/-- **A part of the relations is true for the integrals.** -/
theorem RelationsTest.relation_true {t : ℕ → Template} {m : ℕ → MomentumChange}
    {z : ℕ → ZeroSector} {label : ℕ → Label} {relation : ℕ → Relation}
    {Q : List (List RelationSource)} {r r' : ℕ} (h : RelationsTest t m z label relation Q r r')
    {F : ℕ → Factor} {l : Filter ℝ} (hl : PathAssumptions l F t m z) {i : ℕ} (h1 : r ≤ i)
    (h2 : i < r') : Gen l fun d y => (((relation i).rel id).map fun u =>
      pv u.2 d y * prob.packVal 14 d y (label u.1).key).sum = 0 := by
  have key : ∀ (S : List (List Relation)) (r : ℕ), relationTable relation S r = S → r ≤ i →
      i < r + (S.map List.length).sum → relation i ∈ S.flatten := by
    intro S
    induction S with
    | nil => intro r _ h3 h4; simp at h4; omega
    | cons q S ih =>
      intro r h3 h4 h5
      obtain ⟨h6, h7⟩ := List.cons_eq_cons.1 (show (q.zipIdx r).map (fun u => relation u.2) ::
        relationTable relation S (r + q.length) = q :: S from h3)
      rw [List.flatten_cons, List.mem_append]
      rcases lt_or_ge i (r + q.length) with h8 | h8
      · refine .inl ?_
        rw [← h6]
        exact List.mem_map.2 ⟨(q[i - r]'(by omega), i),
          List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨h4, by simp⟩, rfl⟩
      · refine .inr (ih _ h7 h8 ?_)
        simp only [List.map_cons, List.sum_cons] at h5
        omega
  have h3 := key _ r h.table h1 (by
    rw [List.map_map]
    simpa [Function.comp_def] using h2.trans_eq h.count.symm)
  have h4 := h3
  rw [← List.map_flatten] at h4
  obtain ⟨u, hu, h5⟩ := List.mem_map.1 h4
  exact relation_of_checkSource hl.le hl.irr hl.sources.relation hl.sources.change hl.sources.zero
    h5 (every_of_mem h.sources u hu) (relationKeys_mem h.labels _ h3)

/-! ### The rows -/

/-- The packed labels increase and lie between `lo` and `hi`. -/
private theorem keysIncreasing_sound {label : ℕ → Label} {hi : ℕ} : ∀ {count n lo : ℕ},
    keysIncreasing label hi count n lo = true → lo ≤ hi ∧ ∀ i, n ≤ i → i < n + count →
      lo ≤ (label i).key ∧ (label i).key < hi ∧
        ∀ j, i < j → j < n + count → (label i).key < (label j).key
  | 0, n, lo, h => ⟨Nat.le_of_ble_eq_true h, fun i h1 h2 => by omega⟩
  | count + 1, n, lo, h => by
    have h3 : (force (label n).key fun κ => lazyAnd (Nat.ble lo κ)
      (force (n + 1) fun m => keysIncreasing label hi count m (κ + 1))) = true := h
    simp only [force_eq, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h3
    obtain ⟨h0, h4⟩ := keysIncreasing_sound h3.2
    refine ⟨by omega, fun i h1 h2 => ?_⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨h3.1, h0, fun j h5 h6 => (h4 j (by omega) (by omega)).1⟩
    · obtain ⟨h5, h6, h7⟩ := h4 i (by omega) (by omega)
      exact ⟨by omega, h6, fun j h8 h9 => h7 j h8 (by omega)⟩

/-- Every label of a combination is the label of a column. -/
private theorem sideFound_mem {label : ℕ → Label} {n : ℕ} : ∀ {S : Side} {p : List ℕ},
    sideFound label n S p = true → ∀ v ∈ S, ∃ i < n, (label i).key = v.1
  | [], _, _, v, hv => by simp at hv
  | _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)
  | w :: S, i :: p, h, v, hv => by
    have h1 : lazyAnd (lazyAnd (Nat.blt i n) (Nat.beq (label i).key w.1))
      (sideFound label n S p) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h1
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [⟨i, h1.1⟩, sideFound_mem h1.2 v hv]

/-- The multipliers have small values. -/
private theorem multipliersSmall_mem {P : PackParams} {g r : ℕ} {vector : ℕ → Label} : ∀ {n : ℕ},
    multipliersSmall P g vector r n = true → ∀ i < n, smallLabelInGroup P g (vector (r + i)) = true
  | 0, _, i, hi => absurd hi i.not_lt_zero
  | n + 1, h, i, hi => by
    have h1 : lazyAnd (smallLabelInGroup P g (vector (r + n))) (multipliersSmall P g vector r n) =
      true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [multipliersSmall_mem h1.2 i hi, h1.1]

/-- A combination of multipliers, sorted by the numbers of the relations. -/
private theorem ev_termsPoly {P : PackParams} {g R : ℕ} {vector : ℕ → Label} {l : ShortTerms}
    (h : ∀ u ∈ l.list, u.2.id < R ∧ vector u.2.id = u.2) (x y : ℂ) :
    ev x y (termsPoly P g l) = ∑ r ∈ Finset.range R, ev x y (labelPoly P (vector r) g 0) *
      (l.list.map fun u => if u.2.id = r then ev x y u.1.pol else 0).sum := by
  rw [termsPoly, map_list_sum, List.map_map]
  generalize l.list = L at h
  induction L with
  | nil => simp
  | cons u L ih =>
    obtain ⟨h1, h2⟩ := h u List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [ih fun v hv => h v (List.mem_cons_of_mem _ hv)]
    refine congrArg (· + _) ?_
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 h1) fun r _ hr => by simp [hr.symm]]
    simp only [Function.comp_apply, map_mul, ite_true, h2]
    ring

section

variable {label vector : ℕ → Label} {relation : ℕ → Relation} {R a b N G J : ℕ}
  {P : ℕ → PackParams} {row : ℕ → UpperRow} {part : ℕ → List (List UpperColumn)}
  {record : ℕ → ℕ → StoredValue} {low start used used' : ℕ → ℕ}

/-- The columns of the first `j` parts. -/
private def columnsBefore (part : ℕ → List (List UpperColumn)) : ℕ → List UpperColumn
  | 0 => []
  | j + 1 => columnsBefore part j ++ (part j).flatten

/-- A column of the first `j` parts belongs to one of them. -/
private theorem mem_columnsBefore {c : UpperColumn} : ∀ {j : ℕ}, c ∈ columnsBefore part j →
    ∃ i < j, c ∈ (part i).flatten
  | 0, h => by simp [columnsBefore] at h
  | j + 1, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, h1, h2⟩ := mem_columnsBefore h
      exact ⟨i, by omega, h2⟩
    · exact ⟨j, by omega, h⟩

/-- The number of the columns before a part. -/
private theorem UpperTest.length_columnsBefore
    (h : UpperTest label vector relation R a b N P G row J part record low start used used') :
    ∀ {j : ℕ}, j ≤ J → (columnsBefore part j).length = start j
  | 0, _ => h.first.1.symm
  | j + 1, hj => by
    rw [columnsBefore, List.length_append, h.length_columnsBefore (Nat.le_of_succ_le hj),
      ← (h.columns j hj).count, columnTotal_eq]

/-- The numbers of the columns up to a part. -/
private theorem UpperTest.zipIdx_columnsBefore
    (h : UpperTest label vector relation R a b N P G row J part record low start used used') {j : ℕ}
    (hj : j < J) : (columnsBefore part (j + 1)).zipIdx =
      (columnsBefore part j).zipIdx ++ (part j).flatten.zipIdx (start j) := by
  rw [columnsBefore, List.zipIdx_append, h.length_columnsBefore hj.le, Nat.zero_add]

/-- The parts of the columns together pass the comparison with the rows of the relations. -/
private theorem UpperTest.checkColumns_before
    (h : UpperTest label vector relation R a b N P G row J part record low start used used')
    {rows : ℕ → ShortTerms} {f : UpperColumn → ShortTerms × List ℕ} {count : ℕ → ℕ}
    (h0 : count 0 = 0) (h1 : ∀ j < J, checkColumns rows R (count (j + 1))
      (numberedColumns f (part j) (start j)) (start j) (count j) = true) :
    ∀ {j : ℕ}, j ≤ J → checkColumns rows R (count j)
      ((columnsBefore part j).zipIdx.map fun u => (u.2, f u.1)) 0 0 = true
  | 0, _ => by simp [columnsBefore, checkColumns_nil, h0]
  | j + 1, hj => by
    rw [h.zipIdx_columnsBefore hj, List.map_append, ← numberedColumns_eq]
    refine checkColumns_append (h1 j hj) (Nat.zero_le _) (fun c hc => ?_)
      (h.checkColumns_before h0 h1 (Nat.le_of_succ_le hj))
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
    have h2 := (List.mem_zipIdx hu).2.1
    rwa [h.length_columnsBefore (Nat.le_of_succ_le hj), Nat.zero_add] at h2

/-- What the tests of the parts say about a column. -/
private theorem UpperTest.column
    (h : UpperTest label vector relation R a b N P G row J part record low start used used') {j : ℕ}
    (hj : j < J) {c : UpperColumn} (hc : c ∈ (part j).flatten) :
    columnShape a b N R c = true ∧ (∀ u ∈ c.pos.list, u.2.id < R ∧ vector u.2.id = u.2) ∧
      ∀ u ∈ c.neg.list, u.2.id < R ∧ vector u.2.id = u.2 := by
  have h1 := every_of_mem (h.columns j hj).shape c hc
  obtain ⟨h2, h3⟩ := columnKeys_mem (h.columns j hj).vectors c hc
  have h4 := h1
  simp only [columnShape, lazyAnd_eq, Bool.and_eq_true] at h4
  exact ⟨h1, fun u hu => ⟨termsBelow_mem h4.2.2.1 u hu, h2 u hu⟩,
    fun u hu => ⟨termsBelow_mem h4.2.2.2 u hu, h3 u hu⟩⟩

/-- The labels of the columns before a part increase and are below its bound. -/
private theorem UpperTest.keys_before
    (h : UpperTest label vector relation R a b N P G row J part record low start used used') :
    ∀ {j : ℕ}, j ≤ J → ∀ i < start j, (label i).key < low j ∧
      ∀ i' < start j, i < i' → (label i).key < (label i').key
  | 0, _, i, hi => by rw [h.first.1] at hi; omega
  | j + 1, hj, i, hi => by
    have h1 := (h.columns j hj).count
    rw [columnTotal_eq] at h1
    obtain ⟨h2, h3⟩ := keysIncreasing_sound (h.keys j hj)
    have h4 := h.keys_before (Nat.le_of_succ_le hj)
    rcases lt_or_ge i (start j) with h5 | h5
    · refine ⟨(h4 i h5).1.trans_le h2, fun i' h6 h7 => ?_⟩
      rcases lt_or_ge i' (start j) with h8 | h8
      · exact (h4 i h5).2 i' h8 h7
      · exact (h4 i h5).1.trans_le (h3 i' h8 (by omega)).1
    · exact ⟨(h3 i h5 (by omega)).2.1, fun i' h6 h7 => (h3 i h5 (by omega)).2.2 i' h7 (by omega)⟩

/-- The bounds of the labels increase. -/
private theorem UpperTest.low_mono
    (h : UpperTest label vector relation R a b N P G row J part record low start used used') {j : ℕ}
    (hj : j ≤ J) : low j ≤ 2 ^ 64 := by
  refine Nat.decreasingInduction' (P := fun j => low j ≤ 2 ^ 64) (fun k h1 _ h2 => ?_) hj h.low_le
  exact (keysIncreasing_sound (h.keys k h1)).1.trans h2

/-- The equality of a row for the first parts of the columns. -/
private theorem UpperTest.rowSum
    (h : UpperTest label vector relation R a b N P G row J part record low start used used') {g : ℕ}
    (hg : g < G) (F : ℕ → Factor) (x y : ℂ) (I : ℕ → ℂ) : ∀ {j : ℕ}, j ≤ J →
      ((columnsBefore part j).zipIdx.map (columnValue (P g) g (row g) label x y I)).sum +
        ∑ i ∈ Finset.range j, (record i g).val F I x y = 0
  | 0, _ => by simp [columnsBefore]
  | j + 1, hj => by
    have h1 := rowHolds_sound (R := R) (h.shape g hg) (fun c hc => ?_) (fun i hi => ?_)
      (h.rows g hg j hj) F x y I
    · rw [h.zipIdx_columnsBefore hj, List.map_append, List.sum_append, Finset.sum_range_succ]
      linear_combination h.rowSum hg F x y I (Nat.le_of_succ_le hj) + h1
    · obtain ⟨h1, h2, h3⟩ := h.column hj hc
      have h4 (r) (hr : r < R) := multipliersSmall_mem (h.multipliers g hg (r / 200)
        (Nat.div_le_div_right hr.le)) (r % 200) (Nat.mod_lt _ (by norm_num))
      simp only [Nat.div_add_mod] at h4
      exact ⟨h1, fun u hu => (h2 u hu).2 ▸ h4 _ (h2 u hu).1,
        fun u hu => (h3 u hu).2 ▸ h4 _ (h3 u hu).1⟩
    · rw [← columnTotal_eq, (h.columns j hj).count] at hi
      exact ((h.keys_before hj i hi).1).trans_le (h.low_mono hj)

/-- **The rows from their tests.** If the relations are true for the integrals, the multiple of a
row is the sum of the values of its records. -/
theorem UpperTest.mul_sideVal_eq
    (h : UpperTest label vector relation R a b N P G row J part record low start used used')
    {l : Filter ℝ} (hr : ∀ r < R, Gen l fun d z => (((relation r).rel id).map fun u =>
      pv u.2 d z * prob.packVal 14 d z (label u.1).key).sum = 0) {g : ℕ} (hg : g < G)
    (F : ℕ → Factor) : Gen l fun d z => pv (row g).factor d z * sideVal (row g).side d z =
      ∑ j ∈ Finset.range J, storedValueAt F (record j g) d z := by
  refine (gen_list (List.range R) fun r h1 => hr r (List.mem_range.1 h1)).mono fun d z h1 => ?_
  set x : ℂ := (z : ℂ)
  set y : ℂ := (d : ℂ) - 4 with hy
  set I : ℕ → ℂ := fun κ => prob.packVal 14 d z κ
  set cols := (columnsBefore part J).zipIdx with hcols
  have h4 : (cols.map (columnValue (P g) g (row g) label x y I)).sum +
    ∑ j ∈ Finset.range J, storedValueAt F (record j g) d z = 0 := h.rowSum hg F x y I le_rfl
  -- the row
  have h6 : (cols.map fun u => ev x y (sidePoly (row g).side (label u.2).key) *
      I (label u.2).key).sum = sideVal (row g).side d z := by
    have h7 : cols.map (fun u => ev x y (sidePoly (row g).side (label u.2).key) *
        I (label u.2).key) = ((List.range (start J)).map fun i => (label i).key).map fun κ =>
          ev x y (sidePoly (row g).side κ) * prob.packVal 14 d z κ := by
      rw [← h.length_columnsBefore le_rfl, List.range_eq_range', ← List.zipIdx_map_snd,
        List.map_map, List.map_map]
      rfl
    rw [h7]
    obtain ⟨-, -, -, h8, -⟩ := rowShape_sound (h.shape g hg)
    refine sum_sidePoly_mul ?_ (fun v hv => ?_) d z
    · refine List.Nodup.map_on (fun i hi j hj h9 => ?_) List.nodup_range
      have h10 := h.keys_before le_rfl
      rw [List.mem_range] at hi hj
      rcases lt_trichotomy i j with h11 | h11 | h11
      · exact absurd h9 ((h10 i hi).2 j hj h11).ne
      · exact h11
      · exact absurd h9.symm ((h10 j hj).2 i hi h11).ne
    · obtain ⟨i, h9, h10⟩ := sideFound_mem h8 v hv
      exact List.mem_map.2 ⟨i, List.mem_range.2 h9, h10⟩
  -- the relations
  have h7 (f : UpperColumn → ShortTerms) (hf : ∀ j < J, ∀ c ∈ (part j).flatten,
      ∀ u ∈ (f c).list, u.2.id < R ∧ vector u.2.id = u.2) :
      (cols.map fun u => ev x y (termsPoly (P g) g (f u.1)) * I (label u.2).key).sum =
        ∑ r ∈ Finset.range R, ev x y (labelPoly (P g) (vector r) g 0) * (cols.map fun c =>
          ((f c.1).list.map fun u => if u.2.id = r then ev x y u.1.pol * I (label c.2).key
            else 0).sum).sum := by
    have h8 (c) (hc : c ∈ cols) : ev x y (termsPoly (P g) g (f c.1)) * I (label c.2).key =
        ∑ r ∈ Finset.range R, ev x y (labelPoly (P g) (vector r) g 0) * ((f c.1).list.map fun u =>
          if u.2.id = r then ev x y u.1.pol * I (label c.2).key else 0).sum := by
      obtain ⟨j, hj, h9⟩ := mem_columnsBefore (List.fst_mem_of_mem_zipIdx hc)
      rw [ev_termsPoly (hf j hj c.1 h9), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← List.sum_map_mul_right]
      refine congrArg _ (congrArg _ (List.map_congr_left fun u _ => ?_))
      split_ifs <;> simp
    rw [List.map_congr_left h8]
    generalize cols = L
    induction L with
    | nil => simp
    | cons c L ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
  have h8 (r) (hr : r < R) := colsSound _ R _ (by
    have h9 := h.checkColumns_before (rows := fun r => (relation r).p) h.first.2.1
      (fun j hj => (h.columns j hj).positive) le_rfl
    rwa [h.allUsed] at h9) (fun k i => ev x y k.pol * I (label i).key) r hr
  have h9 (r) (hr : r < R) := colsSound _ R _ (by
    have h9 := h.checkColumns_before (rows := fun r => (relation r).n) h.first.2.2
      (fun j hj => (h.columns j hj).negative) le_rfl
    rwa [h.allUsed'] at h9) (fun k i => ev x y k.pol * I (label i).key) r hr
  have h10 : (cols.map fun u => ev x y (termsPoly (P g) g u.1.pos) * I (label u.2).key).sum =
      (cols.map fun u => ev x y (termsPoly (P g) g u.1.neg) * I (label u.2).key).sum := by
    rw [h7 _ fun j hj c hc => (h.column hj hc).2.1, h7 _ fun j hj c hc => (h.column hj hc).2.2]
    refine Finset.sum_congr rfl fun r hr => congrArg _ ?_
    have hr := Finset.mem_range.1 hr
    have h11 := h8 r hr
    have h12 := h9 r hr
    rw [List.map_map] at h11 h12
    refine h11.trans (Eq.trans ?_ h12.symm)
    have h13 := h1 r (List.mem_range.2 hr)
    rw [Relation.rel, List.map_map, Relation.list, List.map_append, List.sum_append, List.map_map,
      List.map_map] at h13
    rw [← sub_eq_zero, ← h13, sub_eq_add_neg, ← neg_one_mul, ← List.sum_map_mul_left]
    refine congrArg₂ _ ?_ ?_ <;> refine congrArg _ (List.map_congr_left fun u _ => ?_) <;>
      simp only [Function.comp_apply, id, pv, ShortPoly.eval_poly] <;> push_cast <;> ring
  have h11 : (cols.map (columnValue (P g) g (row g) label x y I)).sum =
      (cols.map fun u => ev x y (termsPoly (P g) g u.1.pos) * I (label u.2).key).sum -
        (cols.map fun u => ev x y (termsPoly (P g) g u.1.neg) * I (label u.2).key).sum -
          ev x y (polOf (row g).factor) * (cols.map fun u =>
            ev x y (sidePoly (row g).side (label u.2).key) * I (label u.2).key).sum := by
    generalize cols = L
    induction L with
    | nil => simp
    | cons c L ih =>
      simp only [List.map_cons, List.sum_cons, ih, columnValue]
      ring
  rw [h11, h10, h6] at h4
  rw [show pv (row g).factor d z = ev x y (polOf (row g).factor) from (ev_polOf x y _).symm]
  linear_combination -h4

end

/-! ### Two forms of a combination -/

/-- `S` and `S'` have the same coefficients at the labels of `A`, as numbers of the parameters `P`.
-/
def coefficientsAgree (P : PackParams) (S S' A : Side) : Bool :=
  List.rec true (fun v _ s => lazyAnd
    (Nat.beq (Nat.add (sidePart P true v.1 S) (sidePart P false v.1 S'))
      (Nat.add (sidePart P false v.1 S) (sidePart P true v.1 S'))) s) A

/-- `S` and `S'` have the same coefficients. A label can stand in several entries. -/
def sidesAgree (P : PackParams) (S S' : Side) : Bool :=
  lazyAnd (lazyAnd (sideInBox 0 0 P.nz P.nh S) (sideInBox 0 0 P.nz P.nh S')) <|
  lazyAnd (Nat.blt (Nat.mul 2 (Nat.add (sideSize S) (sideSize S'))) (twoPow P.w))
    (lazyAnd (coefficientsAgree P S S' S) (coefficientsAgree P S S' S'))

/-- What the comparison says for one label. -/
private theorem coefficientsAgree_mem {P : PackParams} {S S' : Side} : ∀ {A : Side},
    coefficientsAgree P S S' A = true → ∀ v ∈ A, sidePart P true v.1 S + sidePart P false v.1 S' =
      sidePart P false v.1 S + sidePart P true v.1 S'
  | [], _, v, hv => by simp at hv
  | w :: A, h, v, hv => by
    have h1 : lazyAnd (Nat.beq (sidePart P true w.1 S + sidePart P false w.1 S')
      (sidePart P false w.1 S + sidePart P true w.1 S')) (coefficientsAgree P S S' A) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [Nat.eq_of_beq_eq_true h1.1, coefficientsAgree_mem h1.2 v hv]

/-- **Combinations with the same coefficients have the same value.** -/
theorem sideVal_eq_of_sidesAgree {P : PackParams} {S S' : Side} (h : sidesAgree P S S' = true)
    (d z : ℝ) : sideVal S d z = sideVal S' d z := by
  simp only [sidesAgree, lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  have h6 : ∀ κ ∈ ((S ++ S').map Prod.fst).dedup, sidePoly S κ = sidePoly S' κ := by
    intro κ hκ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hκ)
    have h7 := (List.mem_append.1 hv).elim (coefficientsAgree_mem h4 v) (coefficientsAgree_mem h5 v)
    have h8 := sideInBox_sound v.1 h1 Fac.one
    have h9 := sideInBox_sound v.1 h2 ((Fac.intCast (-1)).mono (q' := 1) (by simp) le_rfl le_rfl)
    have h10 := eq_zero_of_dvd (h8.add h9) (by rw [one_mul, one_mul]; exact h3) le_rfl
      (Dvd.intro 0 ?_)
    · push_cast at h10
      linear_combination h10
    · have h11 := sidePart_sub P v.1 S
      have h12 := sidePart_sub P v.1 S'
      zify at h7
      simp only [map_add, map_mul, map_one, map_intCast, Int.cast_id]
      rw [← h11, ← h12]
      linear_combination -h7
  have h7 (v) (hv : v ∈ S ++ S') : v.1 ∈ ((S ++ S').map Prod.fst).dedup :=
    List.mem_dedup.2 (List.mem_map_of_mem hv)
  rw [← sum_sidePoly_mul (List.nodup_dedup _) (fun v hv => h7 v (List.mem_append_left _ hv)),
    ← sum_sidePoly_mul (List.nodup_dedup _) (fun v hv => h7 v (List.mem_append_right _ hv))]
  exact congrArg _ (List.map_congr_left fun κ hκ => by rw [h6 κ hκ])

end

end QED.FourLoop.GroupV.Path

end
