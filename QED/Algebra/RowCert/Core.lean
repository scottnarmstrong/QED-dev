/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Core

/-!
# Certificates by rows: the functions the kernel evaluates

A reduction by integration by parts is a combination `Σᵢ yᵢ Rᵢ` of relations `Rᵢ` between labels.
Here the certificate is the list of its rows, in the order of elimination. For a row it has the
number of the relation, a packed label (the seed), and the number of the term with the pivot. The
kernel generates the terms from the seed. It keeps, for each label, the residue which is collected
so far, and finds the multiplier `yᵢ` from the residue at the pivot, unless the multiplier is
stored. The residue at the pivot must become zero, and the pivot does not occur in later rows.

* **Numbers.** A polynomial in two variables `x`, `y` is represented by its value at the point
  `(2^W, 2^S)`, modulo `2^(S E)`: powers of `y` from `y^E` on are dropped. Whatever number is found
  for a multiplier, `Cfg.norm` replaces it by the value of a polynomial with coefficients of `H`
  bits in the box `D × E`. So the way in which it was found needs no proof.
* **Tags.** The number for the value `v` is `2^64 v + t` with a small number `t`, the tag. It has
  two purposes. The kernel hashes a number by its lowest 64 bits, and a check becomes slow if these
  bits agree for many numbers; the values alone often are multiples of `2^64`. And the tag bounds
  the polynomial: `2^25 |f| ≤ t 2^(H-1)` for each coefficient `f`. So a small tag and the value
  zero together show that the polynomial vanishes modulo `y^E` (`Cfg.isZ`).
* **Tree.** The residues are in a tree (`R`), which branches at bits of a hash of the label.
* **Pieces.** A long certificate is cut into pieces. A piece leads from the residues `s` to the
  residues `s'` (`Cfg.piece`).

The functions are written with recursors and the operations of `Nat` which the kernel computes with
binary numbers.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force Poly3)

noncomputable section

/-! ### Constants -/

/-- The dimensions of the encoding of polynomials. -/
structure Box where
  /-- The bits of a slot. -/
  W : Nat
  /-- The bits of a coefficient of a multiplier. -/
  H : Nat
  /-- The number of powers of the first variable in a multiplier. -/
  D : Nat
  /-- The number of slots for one power of the second variable: `D`, or more if the relations
  contain the first variable. -/
  S : Nat
  /-- The number of powers of the second variable. -/
  E : Nat

/-- The numbers derived from the dimensions (see `Box.cfg`). The first five are multiplied by
`2^64`. -/
structure Cfg where
  /-- The modulus. -/
  M : Nat
  /-- `2 M + 2^26 + 2^24`. -/
  M2 : Nat
  /-- `2^H - 1` in every slot of the box, and the lowest 24 bits. -/
  mask : Nat
  /-- `2^(H-1)` in every slot of the box. -/
  bias : Nat
  /-- `M - bias + 2^25`. -/
  comp : Nat
  /-- The value of the first variable. -/
  X : Nat
  /-- The value of the second variable. -/
  Y : Nat
  /-- `2^(25 + W - H)`, the bound for the tag of a residue which counts as zero. -/
  Z : Nat

/-- One in every slot of the box. -/
def Box.ones (P : Box) : Nat :=
  Nat.mul (CompactCert.rep P.W P.D) (CompactCert.rep (Nat.mul P.W P.S) P.E)

/-- `2^64`. -/
def T64 : Nat := nat_lit 18446744073709551616

/-- `2^26 + 2^24`. The tags of the multipliers are between `2^25` and `2^25 + 2^24`. -/
def T26 : Nat := nat_lit 83886080

/-- `2^60`, above the tags of the residues. -/
def T60 : Nat := nat_lit 1152921504606846976

/-- The constants of a box. -/
def Box.cfg (P : Box) : Cfg where
  M := Nat.mul T64 (Nat.shiftLeft (nat_lit 1) (Nat.mul (Nat.mul P.W P.S) P.E))
  M2 := Nat.add (Nat.mul (Nat.mul (nat_lit 2) T64)
    (Nat.shiftLeft (nat_lit 1) (Nat.mul (Nat.mul P.W P.S) P.E))) T26
  mask := Nat.add (Nat.mul T64 (Nat.mul (Nat.pred (Nat.shiftLeft (nat_lit 1) P.H)) P.ones))
    (nat_lit 16777215)
  bias := Nat.mul T64 (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred P.H)) P.ones)
  comp := Nat.add (Nat.mul T64 (Nat.sub
    (Nat.shiftLeft (nat_lit 1) (Nat.mul (Nat.mul P.W P.S) P.E))
    (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred P.H)) P.ones))) (nat_lit 33554432)
  X := Nat.shiftLeft (nat_lit 1) P.W
  Y := Nat.shiftLeft (nat_lit 1) (Nat.mul P.W P.S)
  Z := Nat.shiftLeft (nat_lit 1) (Nat.sub (Nat.add (nat_lit 25) P.W) P.H)

/-- The conditions on a box. The bound of `Cfg.isZ` is below `2^64`. -/
def Box.ok (P : Box) : Bool :=
  Bool.and (Bool.and (Nat.ble (nat_lit 1) P.H) (Bool.and (Nat.blt P.H P.W)
    (Nat.blt P.W (Nat.add P.H (nat_lit 39)))))
    (Bool.and (Bool.and (Nat.ble (nat_lit 1) P.D) (Nat.ble P.D P.S)) (Nat.ble (nat_lit 1) P.E))

/-! ### Numbers -/

/-- The number for the polynomial which is read off from `g`: its coefficients are the `H` lowest
bits of the slots of the box, minus `2^(H-1)`. The tag is `2^25` plus the lowest 24 bits of
`g`. -/
def Cfg.norm (c : Cfg) (g : Nat) : Nat := Nat.add (Nat.land c.mask g) c.comp

/-- The word of the coefficient `0`. A coefficient `a + b x + c y` is written as the word
`(b + 2^15) + 2^16 (c + 2^15) + 2^32 (a + 2^30)`. -/
def zeroW : Nat := nat_lit 4611686020574904320

/-- The coefficient does not contain the variables. -/
def isC (a : Nat) : Bool := Nat.beq (Nat.mod a (nat_lit 4294967296)) (nat_lit 2147516416)

/-- The digit `b + 2^15`. -/
def digX (a : Nat) : Nat := Nat.mod a (nat_lit 65536)

/-- The digit `c + 2^15`. -/
def digY (a : Nat) : Nat := Nat.mod (Nat.shiftRight a (nat_lit 16)) (nat_lit 65536)

/-- The digit `a + 2^30`. -/
def dig1 (a : Nat) : Nat := Nat.shiftRight a (nat_lit 32)

/-- The value of the positive part of a coefficient. -/
def Cfg.pos (c : Cfg) (a : Nat) : Nat :=
  Nat.add (Nat.sub (dig1 a) (nat_lit 1073741824))
    (Nat.add (Nat.mul (Nat.sub (digX a) (nat_lit 32768)) c.X)
      (Nat.mul (Nat.sub (digY a) (nat_lit 32768)) c.Y))

/-- The value of the negative part of a coefficient. -/
def Cfg.neg (c : Cfg) (a : Nat) : Nat :=
  Nat.add (Nat.sub (nat_lit 1073741824) (dig1 a))
    (Nat.add (Nat.mul (Nat.sub (nat_lit 32768) (digX a)) c.X)
      (Nat.mul (Nat.sub (nat_lit 32768) (digY a)) c.Y))

/-- The sum of the positive digits of a coefficient. -/
def capP (a : Nat) : Nat :=
  Nat.add (Nat.sub (dig1 a) (nat_lit 1073741824)) (Nat.add (Nat.sub (digX a) (nat_lit 32768))
    (Nat.sub (digY a) (nat_lit 32768)))

/-- The sum of the absolute values of the negative digits of a coefficient. -/
def capN (a : Nat) : Nat :=
  Nat.add (Nat.sub (nat_lit 1073741824) (dig1 a)) (Nat.add (Nat.sub (nat_lit 32768) (digX a))
    (Nat.sub (nat_lit 32768) (digY a)))

/-- The absolute values of the digits have at most the sum `2^12`. -/
def wordOk (a : Nat) : Bool := Nat.ble (Nat.add (capP a) (capN a)) (nat_lit 4096)

/-- `2^64 p v + q t` for `y = 2^64 v + t`, and `0` for `p = 0`. Here `q` bounds the coefficients of
the polynomial with the value `p`. The intermediate numbers do not have zeros as their lowest 64
bits. -/
def mulp (p q y : Nat) : Nat :=
  cif Nat.beq p (nat_lit 0) then nat_lit 0 else
    force (Nat.mod y T64) fun t => Nat.sub (Nat.mul (Nat.succ p) y)
      (Nat.sub (Nat.add y (Nat.mul (Nat.succ p) t)) (Nat.mul (Nat.succ q) t))

/-- The product of a coefficient and a multiplier `y`. Here `y'` is the number for `-y`. -/
def Cfg.mulc (c : Cfg) (a y y' : Nat) : Nat :=
  cif isC a then
    (cif Nat.ble (nat_lit 1073741824) (dig1 a)
      then Nat.mul (Nat.sub (dig1 a) (nat_lit 1073741824)) y
      else Nat.mul (Nat.sub (nat_lit 1073741824) (dig1 a)) y')
  else Nat.add (mulp (c.pos a) (capP a) y) (mulp (c.neg a) (capN a) y')

/-- The integer `a - 2^30` has at most the absolute value `2^12`. -/
def powOk (a : Nat) : Bool :=
  Bool.and (Nat.ble (nat_lit 1073737728) a) (Nat.ble a (nat_lit 1073745920))

/-- The product of `(a - 2^30) x^k` and a multiplier `y`. Here `y'` is the number for `-y`. -/
def Cfg.mulk (c : Cfg) (a k y y' : Nat) : Nat := force (Nat.pow c.X k) fun z =>
  force (Nat.sub a (nat_lit 1073741824)) fun p => force (Nat.sub (nat_lit 1073741824) a) fun n =>
    Nat.add (mulp (Nat.mul p z) p y) (mulp (Nat.mul n z) n y')

/-- The value is zero, and the tag is small enough to conclude that the polynomial vanishes modulo
`y^E`. -/
def Cfg.isZ (c : Cfg) (v : Nat) : Bool := Nat.blt (Nat.mod v c.M) c.Z

/-- The multiplier for the coefficient `a` of the pivot and the residue `r`. Nothing has to be
proved about this function: `Cfg.norm` makes a multiplier of any number. -/
def Cfg.guess (c : Cfg) (a r : Nat) : Nat := c.norm (
  Nat.add (cif isC a then nat_lit 0 else Nat.mod r (nat_lit 16777216)) (
    cif Nat.beq (c.pos a) (nat_lit 0) then
      Nat.div (Nat.mod (Nat.add (Nat.mul (c.neg a) c.bias) r) c.M) (c.neg a)
    else Nat.div (Nat.mod (Nat.sub (Nat.add (Nat.add (Nat.mul (c.pos a) c.bias) c.M) T60) r) c.M)
      (c.pos a)))

/-! ### The tree of residues -/

/-- Lists of labels `L` with residues `v`, and nodes which test the bit `b` of the hash. -/
inductive R where
  /-- No label. -/
  | nil
  /-- A label with its residue, and further labels. -/
  | cons (L v : Nat) (t : R)
  /-- The labels without and with the bit `b` in their hash. -/
  | nd (b : Nat) (l r : R)

/-- The hash of a label. -/
def hash (L : Nat) : Nat :=
  Nat.shiftRight (Nat.mul L (nat_lit 11400714819323198485)) (nat_lit 40)

/-- Adds `v` to the residue of `L`, and continues with the new tree. The sum is not evaluated. -/
def R.add (L v : Nat) (t : R) : (R → Bool) → Bool := force (hash L) fun h =>
  R.rec (motive := fun _ => (R → Bool) → Bool) (fun k => k (.cons L v .nil))
    (fun L' v' t ih k => cif Nat.beq L L' then k (.cons L' (Nat.add v' v) t)
      else ih fun t' => k (.cons L' v' t'))
    (fun b l r il ir k => cif Nat.beq (Nat.land h b) (nat_lit 0) then il fun l' => k (.nd b l' r)
      else ir fun r' => k (.nd b l r')) t

/-- Removes `L`, and continues with its residue (`0` if `L` is not in the tree) and the new tree.
-/
def R.take (L : Nat) (t : R) : (Nat → R → Bool) → Bool := force (hash L) fun h =>
  R.rec (motive := fun _ => (Nat → R → Bool) → Bool) (fun k => k (nat_lit 0) .nil)
    (fun L' v' t ih k => cif Nat.beq L L' then k v' t else ih fun v t' => k v (.cons L' v' t'))
    (fun b l r il ir k => cif Nat.beq (Nat.land h b) (nat_lit 0)
      then il fun v l' => k v (.nd b l' r) else ir fun v r' => k v (.nd b l r')) t

/-- The tree `t` and the tree `s` have the same residues, with the labels in the same order. Labels
of `t` with the value zero are left out in `s`. The tags in `s` are below `2^62`. -/
def Cfg.same (c : Cfg) (t : R) : R → Bool :=
  R.rec (motive := fun _ => R → Bool)
    (fun s => R.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false)
      (fun _ _ _ _ _ => false) s)
    (fun L v _ ih s => cif c.isZ v then ih s else R.rec (motive := fun _ => Bool) false
      (fun L' v' s' _ => cif Nat.beq L L' then cif Nat.beq (Nat.mod v c.M) v' then
        cif Nat.blt (Nat.mod v' T64) (nat_lit 4611686018427387904) then ih s'
        else false else false else false) (fun _ _ _ _ _ => false) s)
    (fun b _ _ il ir s => R.rec (motive := fun _ => Bool) false (fun _ _ _ _ => false)
      (fun b' l' r' _ _ => cif Nat.beq b b' then Bool.and (il l') (ir r') else false) s) t

/-- The tree with `n` levels and without labels. -/
def R.empty (n : Nat) : R :=
  Nat.rec (motive := fun _ => Nat → R) (fun _ => .nil)
    (fun _ ih b => force (Nat.mul b (nat_lit 2)) fun b' => .nd b (ih b') (ih b')) n (nat_lit 1)

/-! ### Rows -/

/-- The terms of a relation at a seed. A shift `s` stands for the label `seed + s - U`, with a
constant `U`. -/
inductive Terms where
  /-- No term. -/
  | nil
  /-- A term with the word `a` of its coefficient. -/
  | lin (s a : Nat) (r : Terms)
  /-- A term with the coefficient `(a - 2^30) x^k`, where `x` is the first variable. -/
  | pw (s a k : Nat) (r : Terms)

/-- A row of the certificate. -/
inductive Row where
  /-- The relation `o` at the seed `κ`, with a stored multiplier, read off from the number `g`. -/
  | st (o κ g : Nat)
  /-- The relation `o` at the seed `κ`; the pivot is the term with the number `p`. -/
  | pv (o κ p : Nat)

/-- The data of a problem. -/
structure Sys where
  /-- The terms of the relation `o` at the seed `κ`. -/
  T : Nat → Nat → Terms
  /-- The condition on the seed of the relation `o`. -/
  ok : Nat → Nat → Bool
  /-- The label has the value zero. -/
  zero : Nat → Bool
  /-- The constant `U` of the shifts. -/
  U : Nat

/-- Continues with the shift and the word of the coefficient of the term `p`. -/
def Terms.nth (g : Terms) : Nat → (Nat → Nat → Bool) → Bool :=
  Terms.rec (motive := fun _ => Nat → (Nat → Nat → Bool) → Bool) (fun _ _ => false)
    (fun s a _ ih p k => cif Nat.beq p (nat_lit 0) then force s fun s => force a fun a => k s a
      else force (Nat.pred p) fun p => ih p k)
    (fun _ _ _ _ ih p k => cif Nat.beq p (nat_lit 0) then false
      else force (Nat.pred p) fun p => ih p k) g

/-- Adds the multiple `y` of a row to the residues; `y'` is the number for `-y`. The term with the
label `L0` is not added: it has to cancel the residue `r`, and then `b` becomes `true`. There must
be exactly one such term: the result is `false` if `b` is `true` before it, or `false` at the end.
-/
def Cfg.addT (c : Cfg) (S : Sys) (κ L0 r y y' : Nat) (g : Terms) :
    Bool → R → (R → Bool) → Bool :=
  let put : Nat → Nat → (Bool → R → (R → Bool) → Bool) → Bool → R → (R → Bool) → Bool :=
    fun s v ih b t k => force (Nat.sub (Nat.add κ s) S.U) fun L =>
      cif Nat.beq L L0 then cif b then false else cif c.isZ (Nat.add r v) then ih true t k
        else false else
      cif S.zero L then ih b t k else R.add L v t fun t => ih b t k
  Terms.rec (motive := fun _ => Bool → R → (R → Bool) → Bool)
    (fun b t k => cif b then k t else false)
    (fun s a _ ih b t k => force a fun a => cif Nat.beq a zeroW then ih b t k
      else cif wordOk a then put s (c.mulc a y y') ih b t k else false)
    (fun s a j _ ih b t k => cif powOk a then put s (c.mulk a j y y') ih b t k else false) g

/-- One row. For a row without pivot `L0` is `0`, and then the label `0` must not occur. -/
def Cfg.row (c : Cfg) (S : Sys) (w : Row) (t : R) (k : R → Bool) : Bool :=
  Row.rec (motive := fun _ => Bool)
    (fun o κ g => cif S.ok o κ then force (c.norm g) fun y =>
      c.addT S κ (nat_lit 0) (nat_lit 0) y (Nat.sub c.M2 y) (S.T o κ) true t k else false)
    (fun o κ p => cif S.ok o κ then (S.T o κ).nth p fun s a =>
      force (Nat.sub (Nat.add κ s) S.U) fun L => R.take L t fun r t =>
        force (Nat.mod r c.M) fun r => force (c.guess a r) fun y =>
          c.addT S κ L r y (Nat.sub c.M2 y) (S.T o κ) false t k else false) w

/-- The rows one after the other. -/
def Cfg.run (c : Cfg) (S : Sys) (l : List Row) : R → (R → Bool) → Bool :=
  List.rec (motive := fun _ => R → (R → Bool) → Bool) (fun t k => k t)
    (fun w _ ih t k => c.row S w t fun t => ih t k) l

/-- Blocks of rows one after the other. -/
def Cfg.runs (c : Cfg) (S : Sys) (l : List (List Row)) : R → (R → Bool) → Bool :=
  List.rec (motive := fun _ => R → (R → Bool) → Bool) (fun t k => k t)
    (fun b _ ih t k => c.run S b t fun t => ih t k) l

/-- **A piece of a certificate**: the rows `l` lead from the residues `s` to the residues `s'`. -/
def Cfg.piece (c : Cfg) (S : Sys) (l : List (List Row)) (s s' : R) : Bool :=
  c.runs S l s fun t => c.same t s'

end

end QED.Algebra.RowCert
