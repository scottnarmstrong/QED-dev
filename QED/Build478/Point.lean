/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

/-!
# Integer tests at a common point of the row system

A word holds nonnegative digits in slots of equal width. A bias is subtracted from each
active digit. The input polynomial and its Euler derivative are evaluated together.
Every other word gives a proposed residual, with explicit zero coefficients at both ends.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsA
noncomputable section

/-- Evaluate a natural number before applying the continuation. -/
def hold (x : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun n _ => k (Nat.succ n)) x

/-- A table of integer values with splits at the indicated indices. -/
inductive Table where
  | leaf (z : Int)
  | fork (m : Nat) (l r : Table)

/-- The value of a table at an index. -/
def Table.atRow (v : Table) (i : Nat) : Int :=
  Table.rec (fun a => a) (fun m _ _ l r => Bool.rec r l (Nat.blt i m)) v

/-- Add the product of two signed integers to a difference of natural numbers. -/
def term (x y : Int) (p n : Nat) (c : Nat → Nat → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun a => bif Nat.beq a 0 then c p n else
      Int.rec (motive := fun _ => Bool)
        (fun b => hold (Nat.add p (Nat.mul a b)) fun u => c u n)
        (fun b => hold (Nat.add n (Nat.mul a (Nat.succ b))) fun u => c p u) y)
    (fun a => Int.rec (motive := fun _ => Bool)
      (fun b => hold (Nat.add n (Nat.mul (Nat.succ a) b)) fun u => c p u)
      (fun b => hold (Nat.add p (Nat.mul (Nat.succ a) (Nat.succ b))) fun u => c u n) y) x

/-- Accumulate a sparse column against one table of values. -/
def dot (u : Table) (col : List (Nat × Int)) :
    Nat → Nat → (Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun p n c => c p n)
    (fun a _ ih p n c => term (u.atRow a.1) a.2 p n fun s t => ih s t c) col

/-- Compare a difference to an integer. -/
def agrees (p n : Nat) (z : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun a => Nat.beq p (Nat.add n a))
    (fun a => Nat.beq n (Nat.add p (Nat.succ a))) z

/-- The evaluations of a leading polynomial, its derived polynomial and a column. -/
structure Image where
  e : Int
  f : Int
  col : List (Nat × Int)

/-- The coefficients multiplying the input, its Euler derivative and the next logarithm. -/
structure Scale where
  left : Nat
  du : Nat
  u : Int
  next : Nat
  deriv : Nat
  matrix : Int

/-- A layer gives an input, its Euler derivative, the next input, and the residual. -/
structure Layer where
  sc : Scale
  u : Table
  d : Table
  v : Table
  r : Table

/-- Test the residual identity for one column of a layer. -/
def cell (a : Layer) (m : Image) (j seed : Nat) : Bool :=
  dot a.u m.col seed seed fun p n =>
    let s := a.sc
    let x := a.u.atRow j
    let z := Int.add (Int.mul (Int.ofNat s.du) (a.d.atRow j))
      (Int.add (Int.mul s.u x) (Int.mul (Int.ofNat s.next) (a.v.atRow j)))
    let d := Int.add (Int.mul z m.e) (Int.mul (Int.mul (Int.ofNat s.deriv) x) m.f)
    decide (Int.mul (Int.ofNat s.left) (a.r.atRow j)
      = Int.add d (Int.mul s.matrix (Int.subNatNat p n)))

/-- Check consecutive columns for every layer, with distinct starting sums. -/
def panel (layers : List Layer) (cols : List Image) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun m _ ih j => and
      (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
        (fun l _ k seed => and (cell l m j seed) (k (Nat.add seed 65537))) layers (Nat.succ j))
      (ih (Nat.succ j))) cols

/-- One doubling of the block length, with powers of the numerator and denominator. -/
structure Step where
  mask : Nat
  shift : Nat
  pa : Nat
  pb : Nat
  count : Nat

/-- Evaluate a word at the homogeneous point encoded by the powers in the steps. -/
def foldWord (steps : List Step) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun x z => Nat.beq x z)
    (fun s _ ih x z => hold (Nat.add (Nat.mul (Nat.land x s.mask) s.pb)
      (Nat.mul (Nat.land (Nat.shiftRight x s.shift) s.mask) s.pa)) fun y => ih y z) steps

/-- Evaluate the digit polynomial and its Euler derivative at the same point. -/
def foldPair (steps : List Step) : Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun x d y z => and (Nat.beq x y) (Nat.beq d z))
    (fun s _ ih x d y z =>
      hold (Nat.mul (Nat.land (Nat.shiftRight x s.shift) s.mask) s.pa) fun hi =>
      hold (Nat.add (Nat.mul (Nat.land x s.mask) s.pb) hi) fun x' =>
      hold (Nat.add (Nat.add (Nat.mul (Nat.land d s.mask) s.pb)
        (Nat.mul (Nat.land (Nat.shiftRight d s.shift) s.mask) s.pa))
        (Nat.mul s.count hi)) fun d' => ih x' d' y z) steps

/-- The offset and mask of a word, and the offset's two homogeneous values. -/
structure Shape where
  mask : Nat
  bias : Nat
  base : Nat
  slope : Nat

/-- Test whether an integer plus a bias is a given natural number. -/
def plusBias (b : Nat) (x : Int) (c : Nat → Bool) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun k => hold (Nat.add b k) c)
    (fun k => and (Nat.blt k b) (hold (Nat.sub b (Nat.succ k)) c)) x

/-- Verify a proposed input word against both cached evaluations. -/
def input (steps : List Step) (s : Shape) (word : Nat) (y z : Int) : Bool :=
  and (Nat.beq (Nat.land word s.mask) word)
    (plusBias s.base y fun a => plusBias s.slope z fun b => foldPair steps word 0 a b)

/-- Verify the allowed positions and sizes of the residual digits and their evaluation. -/
def output (steps : List Step) (s : Shape) (word : Nat) (z : Int) : Bool :=
  and (Nat.beq (Nat.land word s.mask) word) (plusBias s.base z fun a => foldWord steps word a)

/-- A consecutive part of the input and residual checks for a single layer. -/
def words (steps : List Step) (i o : Shape) (a : Layer) (xs : List (Nat × Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih j => and (input steps i x.1 (a.u.atRow j) (a.d.atRow j))
      (and (output steps o x.2 (a.r.atRow j)) (ih (Nat.succ j)))) xs

end

end QED.FourLoop.GroupV.LegsA
