/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LimitRow

/-!
# Products of stored rows with a change of columns: the test

A row of rational functions of `z` and `e = d - 4` over a common denominator is multiplied by the
columns of a matrix of polynomials. The test compares the lowest power of `e` of each product with a
stored limit, and shows that there is nothing below it. All polynomials are evaluated at
`z = 2 ^ B`, `e = 2 ^ F` with `F = B nz`, so each product is one product of integers modulo a power
of `2 ^ F`.

The kernel looks up terms by a hash of the lowest 64 bits of the numbers in them, and many of the
numbers here have the same lowest bits. The numbers without a meaning, `t` and the first argument of
`OrderList.c`, keep the terms apart.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
noncomputable section

/-! ### Digits at `z = 2 ^ B`, `e = 2 ^ F` with `F = B nz` -/

/-- the least `l ≤ 20` with `n ≤ 2 ^ l` -/
def levels (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun l => l) (fun _ ih l =>
  Bool.rec (ih (Nat.succ l)) l (Nat.ble n (twoPow l))) (nat_lit 20) (nat_lit 0)

/-- `a` rows (powers of `e`) of `z` digits (powers of `z`) with `b` bits: each digit gets `B` bits,
each row `B nz` bits. The number `t` is added. -/
def blockValue (B nz b z a y t : Nat) : Nat := Nat.add (spreadBlock ⟨B, nz⟩
  ⟨b, z, levels (Nat.mul z a), levels a, y⟩) t

/-! ### The columns -/

/-- Numbers of `B z` bits, the values at `2 ^ B` of polynomials with an offset, lowest power of `e`
first. The number `i` has no meaning: it is different for all of them, and so the kernel tells them
apart. -/
inductive OrderList where | z | c (i y : Nat) (l : OrderList)

/-- The entries of some columns in one row of the change of columns: column `u` of the group, powers
`o, …, o + a - 1` of `e`, for each of them `z` digits of `B` bits; a digit `x` stands for
`x - 2 ^ (B - 1)`. -/
inductive ColumnParts where | z | c (u o a z : Nat) (q : OrderList) (l : ColumnParts)

/-- The rows of a group, a search tree for the labels. -/
inductive ColumnRows where | z | c (key : Nat) (p : ColumnParts) (l r : ColumnRows)

/-- One group of new columns: the first one, their number, the power `s` of `e` in the denominator,
the rows. -/
structure ColumnGroup where
  k0 : Nat
  n : Nat
  s : Nat
  rows : ColumnRows

/-- The entries in the row with the label `k`. -/
def ColumnRows.find (t : ColumnRows) (k : Nat) : ColumnParts :=
  ColumnRows.rec .z (fun k' p _ _ s1 s2 =>
    Bool.rec (Bool.rec s2 s1 (Nat.ble k k')) p (Nat.beq k k')) t

/-- The entries of a group in the row with the label `k`. -/
def ColumnGroup.find (G : ColumnGroup) (k : Nat) : ColumnParts :=
  ColumnGroup.rec (fun _ _ _ l => l.find k) G

/-! ### Factors -/

/-- The positive or the negative part of a factor at `z = x`, `e = 2 ^ F`. -/
def factorValue (x F : Nat) (l : ShortPoly) : Nat := ShortPoly.rec (nat_lit 0) (fun r i j _ s =>
  Nat.add (Nat.shiftLeft (Nat.mul r (Nat.pow x i)) (Nat.mul F j)) s) l

/-- The factor `f` at `z = x`, `e = 2 ^ F`. -/
def factorAt (Fs : Nat → Factor) (x F f : Nat) : Nat :=
  Factor.rec (fun p n _ _ => Nat.sub (factorValue x F p) (factorValue x F n)) (Fs f)

/-- A power of a factor, coded in 11 bits: exponent (5), number of the factor (6). -/
def digitPower (Fs : Nat → Factor) (x F d : Nat) : Nat :=
  Nat.pow (factorAt Fs x F (Nat.div d (nat_lit 32))) (Nat.mod d (nat_lit 32))

/-- The node `j` of a tree of products has 32 bits: the parent (16), exponent (5) and number (6) of
a factor. -/
def nodeField (T j : Nat) : Nat := bitField T (Nat.mul (nat_lit 32) j) (nat_lit 32)

/-- The value of the node `j` in the depth `n`, modulo `M`. -/
def nodeValue (Fs : Nat → Factor) (x F M T n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 1) (fun _ ih j =>
    evalFirst (nodeField T j) fun c => evalFirst (Nat.mod c (nat_lit 65536)) fun u =>
    evalFirst (Nat.div c (nat_lit 65536)) fun d =>
    Nat.mod (Nat.mul (ih u) (digitPower Fs x F d)) M) n

/-- The terms of a part of a factor without `e`, at `z = x`. -/
def zeroValue (x : Nat) (l : ShortPoly) : Nat := ShortPoly.rec (nat_lit 0) (fun r i j _ s =>
  Nat.add (Nat.rec (Nat.mul r (Nat.pow x i)) (fun _ _ => nat_lit 0) j) s) l

/-- The absolute value of the factor `f` at `z = x`, `e = 0`. -/
def zeroAbs (Fs : Nat → Factor) (x f : Nat) : Nat := Factor.rec (fun p n _ _ =>
  Nat.add (Nat.sub (zeroValue x p) (zeroValue x n))
    (Nat.sub (zeroValue x n) (zeroValue x p))) (Fs f)

/-- The factor `f` is not positive at `z = x`, `e = 0`. -/
def zeroNeg (Fs : Nat → Factor) (x f : Nat) : Bool :=
  Factor.rec (fun p n _ _ => Nat.ble (zeroValue x p) (zeroValue x n)) (Fs f)

/-- `s` times the product of the powers in the code `C` at `z = x`, `e = 0`: `r` of the absolute
value and of a number that is odd if the sign is negative. -/
def zeroProduct (Fs : Nat → Factor) (x C s : Nat) (r : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ s q => r s q) (fun _ ih C s q =>
    Nat.rec (r s q) (fun d _ => evalFirst (Nat.succ d) fun d =>
      evalFirst (Nat.mul s (Nat.pow (zeroAbs Fs x (Nat.div d (nat_lit 32)))
        (Nat.mod d (nat_lit 32)))) fun s =>
      evalFirst (Nat.shiftRight C (nat_lit 11)) fun C =>
      ih C s (Bool.rec q (Nat.add q (Nat.mod d (nat_lit 32)))
        (zeroNeg Fs x (Nat.div d (nat_lit 32))))) (Nat.mod C (nat_lit 2048)))
    (nat_lit 64) C s (nat_lit 0)

/-! ### Rows -/

/-- A row over the common denominator `K` times the powers `E` of the factors. The cofactors of the
entries are nodes of the tree `T` (32 bits for each node); `C` has the node (16 bits) and the depth
(16 bits) for each entry; `m` is the power of `e` in the common denominator. -/
structure ProductRow where
  V : StoredValue
  K : Nat
  E : Nat
  T : Nat
  C : Nat
  m : Nat

/-- The rows `i, …, i + a - 1` with `r` bits in `y`, by a window of 64 rows. -/
def digitRows (y r i a : Nat) : Nat :=
  bitField (Nat.shiftRight y (Nat.mul (Nat.mul r (nat_lit 64)) (Nat.div i (nat_lit 64))))
    (Nat.mul r (Nat.mod i (nat_lit 64))) (Nat.mul r a)

/-- The numerator of the entry `p` over the common denominator, at `z = 2 ^ B`, `e = 2 ^ F` modulo
`2 ^ (F n1)`. -/
def coefficientResidue (Fs : Nat → Factor) (B nz F K T C n1 : Nat) (D : DigitBlocks) (v p : Nat) :
    Nat :=
  withBlock D (shortField v p (nat_lit 448)) (fun b => DigitBlock.rec (fun b z _ _ y =>
    evalFirst (shortField v p (nat_lit 480)) fun a =>
    evalFirst (Bool.rec n1 a (Nat.ble a n1)) fun a =>
    evalFirst (twoPow (Nat.mul F n1)) fun M =>
    Nat.mod (Nat.mul
      (Nat.sub (Nat.add (blockValue B nz b z a
          (digitRows y (Nat.mul b z) (shortField v p (nat_lit 464)) a) p) M)
        (Nat.add (blockBias ⟨B, nz⟩ b z a) p))
      (Nat.mul (evalFirst (nodeField C p) fun c => evalFirst (Nat.mod c (nat_lit 65536))
          (nodeValue Fs (twoPow B) F M T (Nat.div c (nat_lit 65536))))
        (Nat.div K (functionInteger v p)))) M) b) (nat_lit 0)

/-- The absolute value of the difference. -/
def distance (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- The entries of a row: label and residue of the numerator. -/
inductive RowResidues where | z | c (k D : Nat) (l : RowResidues)

/-- The entries of a row whose labels occur in a group: a number that depends on the label, the
residue of the numerator, the entries of the columns. -/
inductive Hits where | z | c (t D : Nat) (q : ColumnParts) (l : Hits)

/-- `r` of the residues of all numerators of a row. -/
def rowResidues (Fs : Nat → Factor) (B nz F n1 : Nat) (R : ProductRow) (r : RowResidues → Bool) :
    Bool :=
  ProductRow.rec (fun V K _ T C _ => StoredValue.rec (fun N D v =>
    Nat.rec (motive := fun _ => RowResidues → Bool) r (fun p ih l =>
      evalFirst (Nat.mod (columnAndPowers v p) (twoPow (nat_lit 64))) fun k =>
      ih (.c k (coefficientResidue Fs B nz F K T C n1 D v p) l)) N .z) V) R

/-- `r` of the entries whose labels occur in the group. -/
def rowHits (G : ColumnGroup) (l : RowResidues) (r : Hits → Bool) : Bool :=
  RowResidues.rec (motive := fun _ => Hits → Bool) r (fun k D _ ih h =>
    ColumnParts.rec (ih h) (fun u o a z q l _ => evalFirst (Nat.mod k (nat_lit 65521)) fun t =>
      ih (.c t D (.c u o a z q l) h)) (G.find k)) l .z

/-- The value at `2 ^ F` of the polynomial in `e` with the values `q`. The number `t` has no
meaning: with it the kernel tells the terms of different entries apart. -/
def orderValue (F : Nat) (q : OrderList) (t : Nat) : Nat :=
  OrderList.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 0) (fun _ y _ ih t =>
    Nat.add (Nat.shiftLeft (ih t) F) y) q t

/-- The product of the residue `D` modulo `M` with `(v - w) 2 ^ h`: its absolute value is added to
`s1` or to `s2`. -/
def addSigned (M h D v w s1 s2 : Nat) (r : Nat → Nat → Bool) : Bool :=
  Bool.rec (r s1 (Nat.add s2 (Nat.shiftLeft (Nat.mul (Nat.mod D M) (distance v w)) h)))
    (r (Nat.add s1 (Nat.shiftLeft (Nat.mul (Nat.mod D M) (distance v w)) h)) s2) (Nat.ble w v)

/-- The product of a residue `D` with an entry of a column, modulo `2 ^ (F n1)`. -/
def addProduct (B nz F n1 t D o a z : Nat) (q : OrderList) (s1 s2 : Nat) (r : Nat → Nat → Bool) :
    Bool :=
  evalFirst (Nat.sub n1 o) fun n => evalFirst (Bool.rec n a (Nat.ble a n)) fun a =>
  addSigned (twoPow (Nat.mul F n)) (Nat.mul F o) D
    (Nat.add (Nat.mod (orderValue F q t) (twoPow (Nat.mul F a))) t)
    (Nat.add (blockBias ⟨B, nz⟩ B z a) t) s1 s2 r

/-- The sum over the entries of a row for the column `u` of the group: `r` of the positive and
of the negative part. -/
def columnSum (B nz F n1 u : Nat) (l : Hits) (r : Nat → Nat → Bool) : Bool :=
  Hits.rec (motive := fun _ => Nat → Nat → Bool) r (fun t D q _ ih s1 s2 =>
    ColumnParts.rec (ih s1 s2) (fun u' o a z q _ next =>
      Bool.rec next (addProduct B nz F n1 t D o a z q s1 s2 ih) (Nat.beq u u')) q)
    l (nat_lit 0) (nat_lit 0)

/-- The limits of the columns `k0, …, k0 + N - 1` at `z = 2 ^ B`, one column in each `F` bits: `r`
of the values and of the offsets. -/
def limitSum (k0 N B F : Nat) (Y : LimitRow) (r : Nat → Nat → Bool) : Bool :=
  LimitRow.rec (fun n h y _ _ => Nat.rec (motive := fun _ => Nat → Nat → Bool) r (fun p ih s1 s2 =>
    evalFirst (bitField h (Nat.mul (nat_lit 96) p) (nat_lit 96)) fun c =>
    evalFirst (Nat.mod c (nat_lit 65536)) fun k =>
    Bool.rec (ih s1 s2) (Bool.rec (evalFirst (Nat.mul F (Nat.sub k k0)) fun u =>
        evalFirst (bitField c (nat_lit 16) (nat_lit 16)) fun w =>
        evalFirst (bitField c (nat_lit 32) (nat_lit 16)) fun nz =>
        evalFirst (Nat.add s1 (Nat.shiftLeft (blockValue B nz w nz (nat_lit 1)
          (bitField y (Nat.shiftRight c (nat_lit 64)) (Nat.mul w nz)) (nat_lit 0)) u)) fun s1 =>
        evalFirst (Nat.add s2 (Nat.shiftLeft (blockBias ⟨B, nz⟩ w nz (nat_lit 1)) u)) fun s2 =>
        ih s1 s2)
      (ih s1 s2) (Nat.ble (Nat.add k0 N) k)) (Nat.ble k0 k)) n (nat_lit 0) (nat_lit 0)) Y

/-- `s1 - s2 = g (r1 - r2) 2 ^ (F n)` modulo `2 ^ (F (n + 1))`; for odd `q` with `-g`. -/
def checkSum (F n g q r1 r2 s1 s2 : Nat) : Bool :=
  evalFirst (twoPow (Nat.mul F (Nat.succ n))) fun M =>
  evalFirst (Nat.shiftLeft (Nat.mul g r1) (Nat.mul F n)) fun a =>
  evalFirst (Nat.shiftLeft (Nat.mul g r2) (Nat.mul F n)) fun b =>
  Nat.rec (Nat.beq (Nat.mod (Nat.add s1 b) M) (Nat.mod (Nat.add s2 a) M))
    (fun _ _ => Nat.beq (Nat.mod (Nat.add s1 a) M) (Nat.mod (Nat.add s2 b) M))
    (Nat.mod q (nat_lit 2))

/-- The test of a row for all columns of a group: the sum has the stored limit in the power `m + s`
of `e`, and nothing below. -/
def checkGroup (Fs : Nat → Factor) (G : ColumnGroup) (B nz F m : Nat) (l : RowResidues)
    (L : RowLimit) : Bool :=
  rowHits G l fun l => ColumnGroup.rec (fun k0 N s _ =>
    evalFirst (Nat.add m s) fun n => RowLimit.rec (fun Y C g =>
      zeroProduct Fs (twoPow B) C g fun g q => limitSum k0 N B F Y fun r1 r2 =>
        Nat.rec true (fun u t => lazyAnd (evalFirst (Nat.mul F u) fun h =>
          evalFirst (bitField r1 h F) fun a => evalFirst (bitField r2 h F) fun b =>
          columnSum B nz F (Nat.succ n) u l fun s1 s2 => checkSum F n g q a b s1 s2) t) N) L) G

/-- A list of groups of columns. -/
inductive ColumnGroupList where | z | c (G : ColumnGroup) (l : ColumnGroupList)

/-- The test of one row for all columns of some groups; `s` is at least the power of `e` in the
denominators of the groups. -/
def checkProducts (Fs : Nat → Factor) (Gs : ColumnGroupList) (B nz s : Nat) (R : ProductRow)
    (L : RowLimit) : Bool :=
  ProductRow.rec (fun _ _ _ _ _ m => evalFirst (Nat.mul B nz) fun F =>
    evalFirst (Nat.succ (Nat.add m s)) fun n1 => rowResidues Fs B nz F n1 R fun l =>
    ColumnGroupList.rec true (fun G _ t => lazyAnd (checkGroup Fs G B nz F m l L) t) Gs) R

end
end QED.Algebra.RatCert.Replay

end
