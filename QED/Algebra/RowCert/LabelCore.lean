/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Core
public import QED.Algebra.RowCert.Blocks

/-!
# Certificates by labels: the functions the kernel evaluates

A reduction by integration by parts is a combination `Σⱼ yⱼ Rⱼ` of relations between labels, in
which each label has the coefficient zero in the end. In `QED.Algebra.RowCert.Core` the kernel
goes through the relations. Here it goes through the labels: for each label the certificate has the
list of the places, that is the terms of relations, where the label occurs, and the kernel adds
their coefficients. No residues have to be stored, and the labels can be cut into independent
pieces.

* **Rows** (`Row`). The row `j` is a relation, or a block of the target, with its seed and its
  multiplier. All rows are in one table.
* **Terms** (`Term`). The relations have templates, numbered by `o`; a template has a fixed list of
  terms. All terms of all templates are in a second table. The entry `q` is the description of a
  term, and `Term.run` adds the contribution of the term to three sums.
* **Places.** The place `(j, q)` is the term `q < 2^20` in the row `j`. For a label its number is
  `(j + 1) 2^20 + q`, and the places are listed with strictly decreasing numbers, so no place
  occurs twice. The table of the terms must have room for exactly `2^20` entries (depth `12`),
  because the look-up in a smaller table does not use the highest bits of `q`. Missing parts are
  `BT.nil`, and give the term `Term.none`, for which the check fails.
* **The sum `e`** collects the differences, bit by bit, of the label and the label of the place. It
  must be zero. The numbers contain the number of the template: the seed `κ` is stored as
  `κ + o R` and the shift `s` as `s + (2^20 - o) R`, with a constant `R` (`R0`), and the label `L`
  as `L + 2^20 R`. The certificate has bounds for the labels, so that a label which is changed by
  a multiple of `R` is not accepted.
* **The sum `m`** collects the weights. A term has the weight one, or the absolute value of the
  digit which is its coefficient, or more if its coefficient is a polynomial with large
  coefficients. So the weight is zero only if the term vanishes, and the weights bound the tags.
  If the sum of all weights over the pieces is the sum over all terms of all rows, no term is
  missing.
* **The sum `v`** collects the products of coefficient and multiplier, as numbers for polynomials
  (see `QED.Algebra.RowCert.Core`). It must represent zero, unless the label has the value zero.

The tables are trees over blocks of 256 entries (`QED.Algebra.RowCert.Blocks`). The kernel
evaluates the upper levels for a block once and finds the result in its cache afterwards. For the
cache it matters that the numbers in the tables differ in their lowest 64 bits. So the lowest 24
bits of a multiplier, which do not belong to its value, should be chosen differently for different
rows.
-/

@[expose] public section

namespace QED.Algebra.RowCert.ByLabel

open QED.Algebra.CompactCert (force)

noncomputable section

/-! ### Entries of the tables -/

/-- A row. -/
structure Row where
  /-- The seed, below `2^64`. -/
  κ : Nat
  /-- `κ + o R`, where `o` is the number of the template. -/
  K : Nat
  /-- `κ' + o R`, where `κ'` is the image of the seed if the relation compares a label with its
  image under a map, and `κ' = κ` otherwise. -/
  K' : Nat
  /-- The number for the multiplier. -/
  y : Nat

/-- What is done with the sums `e`, `m`, `v`. -/
abbrev Kn := Nat → Nat → Nat → Bool

/-- Linear forms `Σ x n_b` in the digits `n_b` of a seed at the bits `b`. -/
inductive Digs where
  /-- Zero. -/
  | nil
  /-- The summand `x n_b`. -/
  | cons (b x : Nat) (r : Digs)

/-- The description of a term. In all cases `d` is the shift `s + (2^20 - o) R`. The meaning of the
constructors is given by the functions `addCp`, `addCn`, … below. -/
inductive Term where
  /-- The coefficient `a` at the image of the seed. -/
  | cp (d a : Nat)
  /-- The coefficient `-a` at the image of the seed. -/
  | cn (d a : Nat)
  /-- The coefficient `a` at the seed. -/
  | sp (d a : Nat)
  /-- The coefficient `-a` at the seed. -/
  | sn (d a : Nat)
  /-- The coefficient `x (n - 6)` with a digit `n` of the seed. -/
  | dp (d b x : Nat)
  /-- The coefficient `-x (n - 6)` with a digit `n` of the seed. -/
  | dn (d b x : Nat)
  /-- The difference of two linear forms in the digits of the seed. -/
  | ga (d : Nat) (A B : Digs) (a b : Nat)
  /-- A coefficient which depends on the variables, as a word, at the image of the seed. -/
  | gw (d w : Nat) (A B : Digs)
  /-- A polynomial. -/
  | bk (d p q p' q' : Nat)
  /-- No term. -/
  | none

/-- `2^64` plus an odd number. -/
def R0 : Nat := nat_lit 29847458893032750101

/-- `2^20 R`. -/
def R20 : Nat := nat_lit 31297329056220708969906176

/-- The digit of the seed at the bit `b`. -/
def dg (κ b : Nat) : Nat := Nat.mod (Nat.shiftRight κ b) (nat_lit 16)

/-- The value of a linear form. -/
def Digs.ev (κ : Nat) (l : Digs) : Nat :=
  Digs.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun b x _ ih => Nat.add (Nat.mul x (dg κ b)) ih) l

/-! ### The terms

The arguments after the description are `κ`, `K`, `K'`, `y`, the number for `-y`, the label, the
continuation, and the sums `e`, `m`, `v`. -/

/-- The coefficient `a`; the label is the image of the seed plus the shift. -/
def addCp (d a : Nat) (_ _ K' y _ L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K' d) L)) (Nat.succ m) (Nat.add v (Nat.mul a y))

/-- The coefficient `-a`; the label is the image of the seed plus the shift. -/
def addCn (d a : Nat) (_ _ K' _ y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K' d) L)) (Nat.succ m) (Nat.add v (Nat.mul a y'))

/-- The coefficient `a`; the label is the seed plus the shift. -/
def addSp (d a : Nat) (_ K _ y _ L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.succ m) (Nat.add v (Nat.mul a y))

/-- The coefficient `-a`; the label is the seed plus the shift. -/
def addSn (d a : Nat) (_ K _ _ y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.succ m) (Nat.add v (Nat.mul a y'))

/-- The coefficient `x (n - 6)` with the digit `n` at the bit `b`; the weight is `|n - 6|`. -/
def addDp (d b x : Nat) (κ K _ y y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  cif Nat.ble (nat_lit 6) (dg κ b) then
    ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.add m (Nat.sub (dg κ b) (nat_lit 6)))
      (Nat.add v (Nat.mul (Nat.mul x (Nat.sub (dg κ b) (nat_lit 6))) y))
  else ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.add m (Nat.sub (nat_lit 6) (dg κ b)))
    (Nat.add v (Nat.mul (Nat.mul x (Nat.sub (nat_lit 6) (dg κ b))) y'))

/-- The coefficient `-x (n - 6)` with the digit `n` at the bit `b`; the weight is `|n - 6|`. -/
def addDn (d b x : Nat) (κ K _ y y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  cif Nat.ble (nat_lit 6) (dg κ b) then
    ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.add m (Nat.sub (dg κ b) (nat_lit 6)))
      (Nat.add v (Nat.mul (Nat.mul x (Nat.sub (dg κ b) (nat_lit 6))) y'))
  else ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.add m (Nat.sub (nat_lit 6) (dg κ b)))
    (Nat.add v (Nat.mul (Nat.mul x (Nat.sub (nat_lit 6) (dg κ b))) y))

/-- The coefficient `A - B`, with two linear forms in the digits of the seed; the weight is one. -/
def addGa (d : Nat) (A B : Digs) (a b : Nat) (κ K _ y y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K d) L)) (Nat.succ m)
    (Nat.add v (Nat.add (Nat.mul (Nat.sub (Nat.add a (A.ev κ)) (Nat.add b (B.ev κ))) y)
      (Nat.mul (Nat.sub (Nat.add b (B.ev κ)) (Nat.add a (A.ev κ))) y')))

/-- The coefficient with the word `w + A - B` (see `QED.Algebra.RowCert.zeroW`), with two linear
forms in the digits of the seed; the label is the image of the seed plus the shift, and the weight
is one. -/
def addGw (c : Cfg) (d w : Nat) (A B : Digs) (κ _ K' y y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K' d) L)) (Nat.succ m)
    (Nat.add v (c.mulc (Nat.sub (Nat.add w (A.ev κ)) (B.ev κ)) y y'))

/-- The coefficient is a polynomial, as in the blocks of a target. The number `p / 2^64` is the
value of its positive part, and `q` is the sum of the coefficients of the positive part. The same
holds for `p'`, `q'` and the negative part. The lowest 64 bits of `p` and `p'` have no meaning;
they should be different in different terms. The weight is `1 + (q + q') / 2^12`. -/
def addBk (d p q p' q' : Nat) (_ K _ y y' L : Nat) (ih : Kn) (e m v : Nat) : Bool :=
  ih (Nat.lor e (Nat.xor (Nat.add K d) L))
    (Nat.succ (Nat.add m (Nat.shiftRight (Nat.add q q') (nat_lit 12))))
    (Nat.add v (Nat.add (mulp (Nat.shiftRight p (nat_lit 64)) q y)
      (mulp (Nat.shiftRight p' (nat_lit 64)) q' y')))

/-- No term: the check fails. -/
def addNo (_ _ _ _ _ _ : Nat) (_ : Kn) (_ _ _ : Nat) : Bool := false

/-- The contribution of a term to the sums. -/
def Term.run (c : Cfg) (t : Term) : Nat → Nat → Nat → Nat → Nat → Nat → Kn → Kn :=
  Term.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Kn → Kn)
    addCp addCn addSp addSn addDp addDn addGa (addGw c) addBk addNo t

/-- The term `q` in the row `j`: the tables are `R` and `T`, with the highest bits `tr` and `2^11`.
-/
def act (c : Cfg) (R : BT Row) (dR : B32 (B8 Row)) (tr : Nat) (T : BT Term) (dT : B32 (B8 Term))
    (j q L : Nat) (ih : Kn) : Kn :=
  (T.at dT (nat_lit 2048) q).run c (prj! 0 (R.at dR tr j)) (prj! 1 (R.at dR tr j))
    (prj! 2 (R.at dR tr j)) (prj! 3 (R.at dR tr j)) (Nat.sub c.M2 (prj! 3 (R.at dR tr j))) L ih

/-! ### The check -/

/-- The identity, as a definition. The kernel goes through a long list with recursors only by
nested calls; it leaves them where a definition is unfolded. -/
def step {α : Type} (a : α) : α := a

/-- The labels, with increasing numbers. The number is the label plus `2^20 R`. A label has `n`
places; `P` has `n` digits to the base `2^44`, the lowest one for the first place. The numbers of
the places decrease from `X`, which is `2^20` times the number of the rows plus one. The digit is
the difference of two consecutive numbers, minus one. -/
inductive Labs where
  /-- No label. -/
  | nil
  /-- A label whose coefficient has to vanish. -/
  | cons (L n P : Nat) (r : Labs)
  /-- A label with the value zero. -/
  | zer (L n P : Nat) (r : Labs)

/-- The sums over the `n` places of the label `L`. -/
def places (act : Nat → Nat → Nat → Kn → Kn) (L : Nat) (k : Kn) (n P X : Nat) : Kn :=
  Nat.rec (motive := fun _ => Nat → Nat → Kn) (fun _ _ => k) (fun _ ih P X e m v =>
    Nat.rec (motive := fun _ => Bool) false (fun j _ =>
      Nat.rec (motive := fun _ => Bool) false (fun q _ =>
        act j q L (ih (Nat.shiftRight P (nat_lit 44))
          (Nat.sub X (Nat.succ (Nat.mod P (nat_lit 17592186044416))))) e m v)
        (Nat.add (Nat.mod (Nat.sub X (Nat.succ (Nat.mod P (nat_lit 17592186044416))))
          (nat_lit 1048576)) (nat_lit 1)))
      (Nat.shiftRight (Nat.sub X (Nat.succ (Nat.mod P (nat_lit 17592186044416))))
        (nat_lit 20))) n P X

/-- **A piece of a certificate.** The labels in `ls` are above `A` and at most `B`, and increase.
Every place has the label under which it is listed. The coefficient of each label is zero, or
`zero` is true for the label. The sum of the weights is `W`, at most `2^26`. -/
def check (act : Nat → Nat → Nat → Kn → Kn) (isZ zero : Nat → Bool) (X A B W : Nat)
    (ls : List Labs) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool)
    (fun L' m => cif Nat.ble L' B then cif Nat.ble W (nat_lit 67108864) then Nat.beq m W else false
      else false)
    (fun l _ ihl => Labs.rec (motive := fun _ => Nat → Nat → Bool) (fun L' m => ihl L' m)
      (fun L n P _ ih L' m => cif Nat.blt L' L then
        places act L (fun e m v => cif Nat.beq e (nat_lit 0) then
          cif isZ v then step (ih L m) else false else false) n P X (nat_lit 0) m (nat_lit 0)
        else false)
      (fun L n P _ ih L' m => cif Nat.blt L' L then cif zero L then
        places act L (fun e m _ => cif Nat.beq e (nat_lit 0) then step (ih L m) else false)
          n P X (nat_lit 0) m (nat_lit 0) else false else false) l) ls A (nat_lit 0)

/-- The test for labels with the value zero, for a label to which `2^20 R` has been added. -/
def zeroR (zero : Nat → Bool) (L : Nat) : Bool := force (Nat.sub L R20) zero

end

end QED.Algebra.RowCert.ByLabel
