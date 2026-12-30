/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsCheck

/-!
# Test of many derivative steps at the same time, with natural numbers only

A polynomial with integer coefficients is replaced by its value at `2 ^ w`, taken modulo a power
of `2 ^ w`. The values that belong to the steps of a batch stand side by side in one number.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.CutCheck

open QED.FourLoop.Passage (Col)
open QED.FourLoop.Passage.Leg (ITree)
open QED.FourLoop.GroupV.CutRows (FracPoly)

noncomputable section

/-- One derivative step: its number, the rows before and after it, the exponents, the number of
the orders, and a common denominator. -/
structure Slot where
  /-- the number of the step -/
  n : ℕ
  /-- the row before the derivative -/
  row : ℕ
  /-- the row after the derivative -/
  next : ℕ
  /-- the power of the variable in front of the row before the derivative -/
  z : ℕ
  /-- the shift of the step -/
  d : ℕ
  /-- the common power of the variable that is removed after the step -/
  sh : ℕ
  /-- the number of the orders -/
  K : ℕ
  /-- a common denominator of all polynomials of the step -/
  c : ℕ

/-- The value at `2 ^ w` plus the power of `2 ^ w` whose exponent is `32` plus the length. -/
def horn (w : ℕ) (p : List ℤ) : ℕ :=
  List.rec (Nat.shiftLeft 1 (Nat.mul w 32)) (fun c _ z =>
    Int.rec (fun a => Nat.add (Nat.shiftLeft z w) a)
      (fun a => Nat.sub (Nat.shiftLeft z w) (Nat.succ a)) c) p

/-- The sum of the absolute values of the coefficients. -/
def norm (p : List ℤ) : ℕ :=
  List.rec 0 (fun c _ z => Int.rec (fun a => Nat.add z a) (fun a => Nat.add z (Nat.succ a)) c) p

/-- The coefficient `c` of the order `i` is replaced by `(i - z) c`. -/
def eulerL (z : ℕ) (p : List ℤ) : ℕ → List ℤ :=
  List.rec (fun _ => []) (fun c _ ih i => Int.mul (Int.subNatNat i z) c :: ih (Nat.succ i)) p

/-- The remainder modulo `2 ^ (w * K)`. -/
def low (w K y : ℕ) : ℕ := Nat.mod y (Nat.pow 2 (Nat.mul w K))

/-- The value of `c / den` times the polynomial, modulo `2 ^ (w * K)`. -/
def part (w K c den : ℕ) (p : List ℤ) : ℕ :=
  List.rec 0 (fun _ _ _ => low w K (Nat.mul (Nat.div c den) (horn w p))) p

/-- The value of `f` at `y`, but `0` for `y = 0`. -/
def unlessZero (y f : ℕ) : ℕ := Bool.rec f 0 (Nat.beq y 0)

/-- The value `2 ^ (w * k) * y` with the other sign, modulo `2 ^ (w * K)`, up to one multiple. -/
def opposite (w K k y : ℕ) : ℕ :=
  unlessZero y (Nat.sub (Nat.pow 2 (Nat.mul w K)) (low w K (Nat.shiftLeft y (Nat.mul w k))))

/-- The numbers `f s` side by side, the first at the binary digit `k`; that of the step `s` has
room for `s.K + cap + 1` digits. -/
def packAt (w cap : ℕ) (f : Slot → ℕ) (S : List Slot) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun s _ ih k =>
    Bool.rec (Nat.add (Nat.shiftLeft (f s) k)
        (ih (Nat.add k (Nat.mul w (Nat.add s.K (Nat.succ cap))))))
      (ih (Nat.add k (Nat.mul w (Nat.add s.K (Nat.succ cap))))) (Nat.beq (f s) 0)) S

/-- The numbers `f s` side by side. -/
def pack (w cap : ℕ) (f : Slot → ℕ) (S : List Slot) : ℕ := packAt w cap f S 0

/-- The digits that must vanish. -/
def mask (w cap : ℕ) (S : List Slot) : ℕ :=
  pack w cap (fun s => Nat.sub (Nat.pow 2 (Nat.mul w s.K)) 1) S

/-- The quotient of one step at one index. -/
def quotPart (w : ℕ) (Q : ℕ → ℕ → FracPoly) (j : ℕ) (s : Slot) : ℕ :=
  FracPoly.rec (fun den num => part w s.K s.c den num) (Q s.n j)

/-- The part of a column that comes from the two rows of the step. -/
def rowPart (w : ℕ) (P : ℕ → ℕ → FracPoly) (l : ℕ) (s : Slot) : ℕ :=
  Nat.add
    (FracPoly.rec (fun den num => low w s.K
      (Nat.shiftLeft (part w s.K s.c den (eulerL s.z num 0)) (Nat.mul w s.d))) (P s.row l))
    (FracPoly.rec (fun den num => opposite w s.K s.sh (part w s.K s.c den num)) (P s.next l))

/-- The part of the equation for a quotient that comes from the row; `v` is the order of the
zero of the leading polynomial. -/
def leadPart (w v : ℕ) (P : ℕ → ℕ → FracPoly) (j : ℕ) (s : Slot) : ℕ :=
  FracPoly.rec (fun den num => opposite w s.K (Nat.sub (Nat.succ s.d) v)
    (part w s.K s.c den (num.drop (Nat.sub v (Nat.succ s.d))))) (P s.row j)

/-- The sum over the entries of a column. -/
def dot (w cap : ℕ) (A : ℕ → ℕ) (l : List (ℕ × List (List ℤ))) : ℕ :=
  List.rec 0 (fun e _ ih =>
    Bool.rec (Nat.add (Nat.mul (A e.1) (low w cap (horn w (e.2.getD 0 [])))) ih) ih
      (Nat.beq (A e.1) 0)) l

/-- The bound for the sum over the entries of a column. -/
def dotNorm (U : ℕ → ℕ) (l : List (ℕ × List (List ℤ))) : ℕ :=
  List.rec 0 (fun e _ ih => Nat.add (Nat.mul (U e.1) (norm (e.2.getD 0 []))) ih) l

/-- The denominator divides the common denominator. -/
def denTest (c : ℕ) (r : FracPoly) : Bool :=
  FracPoly.rec (fun den _ => Nat.beq (Nat.mod c den) 0) r

/-- The size of a scaled polynomial. -/
def size (c : ℕ) (r : FracPoly) : ℕ :=
  FracPoly.rec (fun den num => Nat.mul (Nat.div c den) (norm num)) r

/-- The sum of a function over a list. -/
def sumL {α : Type} (f : α → ℕ) (S : List α) : ℕ := List.rec 0 (fun s _ ih => Nat.add (f s) ih) S

/-- A test of all members of a list. -/
def allL {α : Type} (f : α → Bool) (S : List α) : Bool :=
  List.rec true (fun s _ ih => and (f s) ih) S

/-- One batch: the number of the orders of the matrix, the steps, the packed quotients. -/
structure Batch where
  /-- the number of the orders of the matrix -/
  cap : ℕ
  /-- the steps -/
  S : List Slot
  /-- the packed quotients -/
  A : ℕ → ℕ

/-- The test of the packed quotients with the index `j`, and of their bound. -/
def quotTest (w : ℕ) (Q : ℕ → ℕ → FracPoly) (U : ℕ → ℕ) (B : List Batch) (j : ℕ) : Bool :=
  and (and (allL (fun b => and (Nat.beq (b.A j) (pack w b.cap (quotPart w Q j) b.S))
        (allL (fun s => denTest s.c (Q s.n j)) b.S)) B)
      (Nat.ble (Nat.succ (sumL (fun b => sumL (fun s => size s.c (Q s.n j)) b.S) B)) (U j)))
    (Nat.ble (U j) (Nat.pow 2 w))

/-- The size of the part of a column that comes from the two rows of the step. -/
def rowSize (P : ℕ → ℕ → FracPoly) (l : ℕ) (s : Slot) : ℕ :=
  Nat.add (FracPoly.rec (fun den num => Nat.mul (Nat.div s.c den) (norm (eulerL s.z num 0)))
    (P s.row l)) (size s.c (P s.next l))

/-- The entries of a column have numbers below `N`, and there are at most `1000`. -/
def entTest (N : ℕ) (l : List (ℕ × List (List ℤ))) : Bool :=
  and (allL (fun e => Nat.blt e.1 N) l) (Nat.ble (sumL (fun _ => 1) l) 1000)

/-- The test of the common denominators and of the numbers of the orders. -/
def batchTest (w : ℕ) (B : List Batch) : Bool :=
  and (Nat.ble 10 w) (allL (fun b => and (Nat.ble b.cap 32)
    (allL (fun s => and (Nat.ble 1 s.c) (Nat.ble s.K b.cap)) b.S)) B)

/-- The test of the column `l` for all batches. -/
def colTest (w N : ℕ) (P : ℕ → ℕ → FracPoly) (U : ℕ → ℕ) (B : List Batch) (l : ℕ) (C : Col) :
    Bool :=
  and (entTest N C.ent) (and (and (allL (fun b => Nat.beq (Nat.land (Nat.add (dot w b.cap b.A C.ent)
          (pack w b.cap (rowPart w P l) b.S)) (mask w b.cap b.S)) 0) B)
      (allL (fun b => allL (fun s => and (denTest s.c (P s.row l)) (denTest s.c (P s.next l)))
        b.S) B))
    (Nat.ble (Nat.succ (Nat.add (dotNorm U C.ent)
      (sumL (fun b => sumL (rowSize P l) b.S) B))) (Nat.pow 2 w)))

/-- The number of the zeros at the beginning of a list. -/
def order (p : List ℤ) : ℕ :=
  List.rec 0 (fun c _ ih => Int.rec (fun a => Nat.rec (Nat.succ ih) (fun _ _ => 0) a)
    (fun _ => 0) c) p

/-- The test of the equation for the quotients with the index `j`; `v` is the order of the zero of
the leading polynomial. -/
def leadTest (w : ℕ) (P : ℕ → ℕ → FracPoly) (U : ℕ → ℕ) (B : List Batch) (v j : ℕ)
    (e : List ℤ) : Bool :=
  and (and (allL (fun b => Nat.beq (Nat.land (Nat.add
          (Nat.mul (b.A j) (low w b.cap (horn w (e.drop v))))
          (pack w b.cap (leadPart w v P j) b.S)) (mask w b.cap b.S)) 0) B)
      (and (CutRows.zeroTest v e) (allL (fun b => allL (fun s =>
        CutRows.zeroTest (Nat.sub v (Nat.succ s.d)) (P s.row j).num) b.S) B)))
    (Nat.ble (Nat.succ (Nat.add (Nat.mul (U j) (norm e))
      (sumL (fun b => sumL (fun s => size s.c (P s.row j)) b.S) B))) (Nat.pow 2 w))

end

end QED.FourLoop.GroupV.CutCheck
