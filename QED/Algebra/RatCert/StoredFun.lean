/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Replay

/-!
# Stored labels of a sector: the test

The values of a stored label are given by its functions of `z` and `d - 4`, one for each column. The
kernel compares them with the numbers that are used in the relations, group by group. The meaning is
in `Stored`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
noncomputable section
/-- The bits of `x` that are not in `lo` move up by `sh`. -/
def moveUp (x lo sh : Nat) : Nat := Nat.add lo (Nat.shiftLeft (Nat.sub x lo) sh)
/-- The digits of `x` with `p` bits get the distance `q`: digit `i` moves from the bit `p i` to the
bit `q i`, for `i < 2 ^ L`. -/
def spread (p q L x : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
  (fun k ih x => ih (moveUp x (Nat.land x (doubledCopies (ones (Nat.mul p (twoPow k)))
      (Nat.mul q (twoPow (Nat.succ k))) (Nat.sub L (Nat.succ k)))) (Nat.mul (twoPow k)
      (Nat.sub q p)))) L x
/-- The `n` bits of `u` from the bit `o` on. -/
def bitField (u o n : Nat) : Nat := Nat.mod (Nat.shiftRight u o) (twoPow n)
/-- The bits of a digit and the digits of a row: a class of groups -/
structure DigitClass where
  w : Nat
  nz : Nat
/-- The place of `z ^ i e ^ j` in a class. -/
def classPlace (c : DigitClass) : Nat → Nat → Nat := DigitClass.rec (fun w nz i j =>
    Nat.mul w (Nat.add i (Nat.mul nz j))) c
/-- The bits of `a` rows of a class. -/
def rows (c : DigitClass) (a : Nat) : Nat := DigitClass.rec (fun w nz => Nat.mul (Nat.mul w nz) a) c
/-- A block of rows of `z` digits with `b` bits, a digit `x` stands for `x - 2 ^ (b - 1)` -/
structure DigitBlock where
  b : Nat
  z : Nat
  l1 : Nat
  l2 : Nat
  x : Nat
/-- The digits of a block at the distances of a class. -/
def spreadBlock (c : DigitClass) (B : DigitBlock) : Nat := DigitClass.rec (fun w nz =>
    DigitBlock.rec (fun b z l1 l2 x => spread (Nat.mul w z) (Nat.mul w nz) l2 (spread b w l1 x)) B)
    c
/-- The number `2 ^ (b - 1)` in each of the `z` digits of `a` rows, at the distances of a class. -/
def blockBias (c : DigitClass) (b z a : Nat) : Nat := DigitClass.rec (fun w nz =>
    copies (copies (twoPow (Nat.pred b)) w z) (Nat.mul w nz) a) c
/-- The blocks of a label -/
inductive DigitBlocks where | z | c (b : DigitBlock) (l : DigitBlocks)
/-- `f` of the block `i`, `r` if there is none -/
def withBlock {α : Type} (B : DigitBlocks) (i : Nat) (f : DigitBlock → α) (r : α) : α :=
  DigitBlocks.rec (motive := fun _ => Nat → α) (fun _ => r) (fun b _ ih i =>
      Nat.rec (f b) (fun j _ => ih j) i) B i
/-- The functions of a label, the same constant in all sectors. The function `p < n` has 512 bits
from `512 p`: column (64), powers of the factors (64 digits of 5 bits), integer `k` (64), block
(16), first row (16), rows (16). It is the numerator divided by `k` and by the product of the
powers. -/
structure StoredValue where
  n : Nat
  B : DigitBlocks
  x : Nat
/-- The number `x` from the entry `p` on, with 512 bits for each entry. -/
def functionEntry (x p : Nat) : Nat := Nat.shiftRight x (Nat.mul (nat_lit 512) p)
/-- Column and powers -/
def columnAndPowers (x p : Nat) : Nat := Nat.mod (functionEntry x p) (twoPow (nat_lit 384))
/-- The integer in the denominator of the function `p`. -/
def functionInteger (x p : Nat) : Nat := bitField (functionEntry x p) (nat_lit 384) (nat_lit 64)
/-- A field of 16 bits in the entry `p`. -/
def shortField (x p o : Nat) : Nat := Nat.mod (Nat.shiftRight (functionEntry x p) o) (nat_lit 65536)
/-- `f a`, with `a` computed first -/
def evalFirst {α : Type} (a : Nat) (f : Nat → α) : α := Nat.rec (f (nat_lit 0)) (fun n _ =>
    f (Nat.succ n)) a
/-- The rows of the numerator of the function `p` at the distances of the class, each digit with its
offset. -/
def numeratorDigits (c : DigitClass) (V : StoredValue) (p : Nat) : Nat := StoredValue.rec
    (fun _ B x => withBlock B (shortField x p (nat_lit 448)) (fun b =>
  bitField (spreadBlock c b) (rows c (shortField x p (nat_lit 464))) (rows c (shortField x p
      (nat_lit 480)))) (nat_lit 0)) V
/-- The offsets of a numerator; as an argument of an addition the kernel remembers the value of
`blockBias` -/
def numeratorBias (c : DigitClass) (V : StoredValue) (p : Nat) : Nat := StoredValue.rec
    (fun _ B x => withBlock B (shortField x p (nat_lit 448)) (fun b =>
    evalFirst (shortField x p (nat_lit 480)) fun a =>
  DigitBlock.rec (fun b z _ _ _ => Nat.add (blockBias c b z a) (nat_lit 0)) b) (nat_lit 0)) V
/-- The bounds of a numerator: bits, length in `z`, length in `e`, in fields of 20 bits -/
def numeratorBounds (V : StoredValue) (p : Nat) : Nat := StoredValue.rec (fun _ B x =>
    withBlock B (shortField x p (nat_lit 448)) (fun b =>
  DigitBlock.rec (fun b z _ _ _ => Nat.add b (Nat.add (Nat.shiftLeft z (nat_lit 20)) (Nat.shiftLeft
      (shortField x p (nat_lit 480)) (nat_lit 40)))) b) (nat_lit 576461302059761664)) V
/-- The value of a polynomial with natural coefficients at the powers of two of a class. -/
def shortPolyValue (c : DigitClass) (l : ShortPoly) : Nat := ShortPoly.rec (nat_lit 0) (fun r i j _
    s => Nat.add (Nat.shiftLeft r (classPlace c i j)) s) l
/-- The sum of the coefficients. -/
def shortPolySum (l : ShortPoly) : Nat := ShortPoly.rec (nat_lit 0) (fun r _ _ _ s => Nat.add r s) l
/-- A factor: terms with positive and with negative coefficients, degree in `z` and `e` -/
structure Factor where
  p : ShortPoly
  n : ShortPoly
  dz : Nat
  de : Nat
/-- The power `k` of the factor with the number `f`: value in the class, bits of the norm -/
structure FactorPower where
  f : Nat
  k : Nat
  v : Nat
  b : Nat
/-- The test of a power; `Fs` is the table of the factors. The degrees and the bits are bounded, so
that their sums fit into fields of 20 bits. -/
def checkPower (Fs : Nat → Factor) (c : DigitClass) (p : FactorPower) : Bool := FactorPower.rec
    (fun f k v b => Factor.rec (fun p n dz de =>
  lazyAnd (lazyAnd (lazyAnd (Nat.ble (nat_lit 1) k) (Nat.ble b (nat_lit 4096)))
      (lazyAnd (Nat.ble dz (nat_lit 255)) (Nat.ble de (nat_lit 255)))) <|
  lazyAnd (lazyAnd (degreesLe p dz de) (degreesLe n dz de))
  (lazyAnd (Nat.beq (Nat.pow (Nat.sub (shortPolyValue c p) (shortPolyValue c n)) k) v)
      (lazyAnd (Nat.ble (shortPolyValue c n) (shortPolyValue c p))
    (Nat.ble (Nat.pow (Nat.add (shortPolySum p) (shortPolySum n)) k) (twoPow b))))) (Fs f)) p
/-- Bits, degree in `z` and degree in `e` of a power of a factor, in fields of 20 bits. -/
def powerBounds (Fs : Nat → Factor) (p : FactorPower) : Nat := FactorPower.rec (fun f k _ b =>
    Factor.rec (fun _ _ dz de => Nat.add b
  (Nat.add (Nat.shiftLeft (Nat.mul dz k) (nat_lit 20)) (Nat.shiftLeft (Nat.mul de k) (nat_lit 40))))
      (Fs f)) p
/-- The value of a power of a factor. -/
def pv (p : FactorPower) : Nat := FactorPower.rec (fun _ _ v _ => v) p
/-- A cofactor: an integer times powers of factors -/
inductive Cofactor where | o (r b : Nat) | c (p : FactorPower) (l : Cofactor)
/-- The value of a cofactor in its class. -/
def cofactorValue (f : Cofactor) : Nat := Cofactor.rec (fun r _ => r) (fun p _ s => Nat.mul (pv p)
    s) f
/-- The bounds of a cofactor: bits, degree in `z`, degree in `e`, in fields of 20 bits. -/
def cofactorBounds (Fs : Nat → Factor) (f : Cofactor) : Nat := Cofactor.rec (fun _ b => b)
    (fun p _ s => Nat.add (powerBounds Fs p) s) f
/-- The integer of a cofactor fits its bits, and its powers pass their test. -/
def checkCofactor (Fs : Nat → Factor) (c : DigitClass) (f : Cofactor) : Bool :=
    Cofactor.rec (fun r b => lazyAnd (Nat.ble b (nat_lit 4096)) (Nat.ble r (twoPow b)))
  (fun p _ s => lazyAnd (checkPower Fs c p) s) f
/-- The power in its place, 5 bits for each factor -/
def powerDigit (p : FactorPower) : Nat := FactorPower.rec (fun f k _ _ => Nat.shiftLeft k
    (Nat.mul (nat_lit 5) f)) p
/-- The unit of the place, or `0` if the power is above `15` -/
def powerUnit (p : FactorPower) : Nat := FactorPower.rec (fun f k _ _ =>
  Nat.mul (Nat.sub (nat_lit 1) (Nat.shiftRight k (nat_lit 4))) (twoPow (Nat.mul (nat_lit 5) f))) p
/-- The powers in a cofactor -/
def cofactorPowers (f : Cofactor) : Nat := Cofactor.rec (fun _ _ => nat_lit 0) (fun p _ s =>
    Nat.add (powerDigit p) s) f
/-- The numbers of the factors decrease, the powers are at most `15` -/
def cofactorOrdered (f : Cofactor) : Bool := Cofactor.rec (fun _ _ => true) (fun p l s =>
    lazyAnd (Nat.ble (Nat.succ (cofactorPowers l)) (powerUnit p)) s) f
/-- The integer of a cofactor. -/
def cofactorInteger (f : Cofactor) : Nat := Cofactor.rec (fun r _ => r) (fun _ _ s => s) f
/-- The lanes of a stored label in a group: distance to the lane before, number of the function,
cofactor -/
inductive PlainLanes where | z | c (d p : Nat) (f : Cofactor) (l : PlainLanes)
/-- One bit above each of three fields of 19 bits. -/
def guardBits : Nat := nat_lit 576461302059761664
/-- `g` has one bit above each limit -/
def boundsLe (g q : Nat) : Bool := Nat.beq (Nat.land (Nat.sub g q) guardBits) guardBits
/-- The entry `g` of a list of parameters -/
def paramsAt (d : PackParams) (l : List PackParams) (g : Nat) : PackParams :=
  List.rec (motive := fun _ => Nat → PackParams) (fun _ => d) (fun p _ ih g => Nat.rec p (fun n _ =>
      ih n) g) l g
/-- Limit of the bounds -/
def storedLimits (P : PackParams) : Nat := PackParams.rec (fun w nz nh _ _ _ _ _ =>
    Nat.add (Nat.add (Nat.pred w) (Nat.add (Nat.shiftLeft nz (nat_lit 20)) (Nat.shiftLeft nh
    (nat_lit 40)))) guardBits) P
/-- The value of a numerator, without its sign: `b` is the sign -/
def signedDifference (b : Bool) (x y : Nat) : Nat := Bool.rec (Nat.sub y x) (Nat.sub x y) b
/-- The sum of the numerators times cofactors at their lanes, for numerators of the sign `b`. -/
def plainLanesValue (V : StoredValue) (c : DigitClass) (C : Nat) (b : Bool) (l : PlainLanes) :
    Nat := PlainLanes.rec (nat_lit 0) (fun d n f _ s =>
  Nat.shiftLeft (Nat.add (Nat.mul (signedDifference b (numeratorDigits c V n) (numeratorBias c V n))
      (cofactorValue f)) s) (Nat.mul C d)) l
/-- The number of the last lane of a list. -/
def plainLanesEnd (l : PlainLanes) : Nat := PlainLanes.rec (nat_lit 0) (fun d _ _ _ s =>
    Nat.add d s) l
/-- The sign of each numerator is `b`, and the product with its cofactor stays in the limits `G`. -/
def plainLanesBounded (Fs : Nat → Factor) (V : StoredValue) (c : DigitClass) (G : Nat) (b : Bool)
    (l : PlainLanes) : Bool := PlainLanes.rec true (fun _ n f _ s =>
    lazyAnd (lazyAnd (Bool.rec (Nat.ble (numeratorDigits c V n) (numeratorBias c V n))
  (Nat.ble (numeratorBias c V n) (numeratorDigits c V n)) b) (lazyAnd (checkCofactor Fs c f)
      (boundsLe G (Nat.add (numeratorBounds V n) (cofactorBounds Fs f))))) s) l
/-- The groups of a stored label: number, class, lanes with positive and with negative value -/
inductive PlainGroups where | z | c (g : Nat) (c : DigitClass) (p n : PlainLanes) (l : PlainGroups)
/-- A stored label -/
structure PlainLabel where
  L : Label
  V : StoredValue
  l : PlainGroups
/-- The set of the groups of a stored label, one bit for each. -/
def plainGroupSet (l : PlainGroups) : Nat := PlainGroups.rec (nat_lit 0) (fun g _ _ _ _ s =>
    Nat.lor (twoPow g) s) l
/-- The class has the digit width and the row length of the group. -/
def checkClass (P : PackParams) (c : DigitClass) : Bool := DigitClass.rec (fun w nz =>
    lazyAnd (Nat.beq P.w w) (Nat.beq P.nz nz)) c
/-- One function against its lane: `y` has the column, the integer `K` and the powers `E` of the
lane in the form of `StoredValue`. The columns are the same, the powers together are `E`, and the
cofactor times `k` is `K`. -/
def checkFunction (x y p i : Nat) (f : Cofactor) : Bool :=
  lazyAnd (Nat.beq (Nat.add (Nat.shiftLeft (cofactorPowers f) (nat_lit 64)) (columnAndPowers x p))
      (columnAndPowers y i)) (lazyAnd (lazyAnd (Nat.ble (nat_lit 1) (functionInteger y i))
      (Nat.beq (Nat.mul (cofactorInteger f) (functionInteger x p)) (functionInteger y i)))
      (cofactorOrdered f))
/-- All powers of the functions of a label are at most `15` -/
def smallPowers (n x : Nat) : Bool :=
    Nat.beq (Nat.land x
    (copies (nat_lit
    20336519327171344109563375535557994221976639623466036989908796595739727365934044186536395486392205003387124790067200) (nat_lit 512) n)) (nat_lit 0)
/-- All functions of a list of lanes; `i` is the lane before -/
def plainLanesMatch (x y : Nat) (l : PlainLanes) (i : Nat) : Bool := PlainLanes.rec (motive :=
    fun _ => Nat → Bool) (fun _ => true)
  (fun d p f _ ih i => lazyAnd (checkFunction x y p (Nat.add i d) f) (ih (Nat.add i d))) l i
/-- The numbers of the functions as a set, and how many there are -/
def plainFunctionSet (l : PlainLanes) (r : Nat) : Nat := PlainLanes.rec r (fun _ p _ _ s =>
    Nat.add (twoPow p) s) l
/-- The number of the entries of a list of lanes, plus `r`. -/
def plainLanesCount (l : PlainLanes) (r : Nat) : Nat := PlainLanes.rec r (fun _ _ _ _ s =>
    Nat.succ s) l
/-- A block: its digits fit, and it is large enough for the steps of `spread` -/
def checkBlock (B : DigitBlock) : Bool := DigitBlock.rec (fun b z l1 l2 x =>
    lazyAnd (lazyAnd (Nat.ble (nat_lit 1) b) (lazyAnd (Nat.ble b (nat_lit 65536))
    (Nat.ble z (nat_lit 65536))))
  (lazyAnd (Nat.ble (Nat.mul z (twoPow l2)) (twoPow l1)) (Nat.beq (Nat.shiftRight x
      (Nat.mul (Nat.mul b z) (twoPow l2))) (nat_lit 0)))) B
/-- All blocks of a label pass their test. -/
def checkBlocks (B : DigitBlocks) : Bool := DigitBlocks.rec true (fun b _ s =>
    lazyAnd (checkBlock b) s) B
/-- The groups are increasing, from `lo` on, and below `G` -/
def plainGroupsSorted (G : Nat) (l : PlainGroups) : Nat → Bool := PlainGroups.rec (motive :=
    fun _ => Nat → Bool) (fun _ => true) (fun g _ _ _ _ ih lo =>
  lazyAnd (lazyAnd (Nat.ble lo g) (Nat.ble (Nat.succ g) G)) (ih (Nat.succ g))) l
/-- The lanes increase: each distance after the first is positive -/
def plainLanesSorted (l : PlainLanes) : Bool := PlainLanes.rec true (fun _ _ _ l s =>
    lazyAnd (PlainLanes.rec true (fun d _ _ _ _ => Nat.ble (nat_lit 1) d) l) s) l
/-- The lanes as a set -/
def plainLaneSet (l : PlainLanes) : Nat := PlainLanes.rec (nat_lit 0) (fun d _ _ _ s =>
    Nat.shiftLeft (Nat.succ s) d) l
/-- The part of the test of a stored label without large numbers: `T g` are the lanes of the group
`g`; each function occurs once -/
def checkPlainShape (G : Nat) (T : Nat → Nat) (t : PlainLabel) : Bool := PlainLabel.rec
    (fun L V l => lazyAnd (lazyAnd (plainGroupsSorted G l (nat_lit 0)) (Nat.beq (plainGroupSet l)
    (labelGroups L))) (StoredValue.rec (fun n B x =>
  lazyAnd (checkBlocks B) <| lazyAnd (smallPowers n x) <| lazyAnd (PlainGroups.rec true (fun g _ p m
      _ s => lazyAnd (lazyAnd (lazyAnd (plainLanesMatch x (T g) p (nat_lit 0)) (plainLanesMatch x
      (T g) m (nat_lit 0)))
    (lazyAnd (lazyAnd (plainLanesSorted p) (plainLanesSorted m)) (Nat.beq (Nat.land (plainLaneSet p)
        (plainLaneSet m)) (nat_lit 0)))) s) l)
  (lazyAnd (Nat.beq (PlainGroups.rec (nat_lit 0) (fun _ _ p m _ s => plainLanesCount p
      (plainLanesCount m s)) l) n)
    (Nat.beq (Nat.succ (PlainGroups.rec (nat_lit 0) (fun _ _ p m _ s => plainFunctionSet p
        (plainFunctionSet m s)) l)) (twoPow n)))) V)) t
/-- The entry `g` of a list of numbers -/
def numberAt (l : List Nat) (g : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ =>
    nat_lit 0) (fun p _ ih g => Nat.rec p (fun n _ => ih n) g) l g
/-- The test of a stored label in the group `g` -/
def checkPlainInGroup (Fs : Nat → Factor) (P : Nat → PackParams) (g : Nat) (t : PlainLabel) :
    Bool := PlainLabel.rec (fun L V l => lazyAnd (smallLabelInGroup (P g) g L) <| PlainGroups.rec
    true (fun g' c p n _ s => Bool.rec s (lazyAnd (lazyAnd (checkClass (P g) c)
  (lazyAnd (lazyAnd (Nat.ble (Nat.succ (plainLanesEnd p)) (P g).ts)
      (Nat.ble (Nat.succ (plainLanesEnd n)) (P g).ts))
  (lazyAnd (lazyAnd (plainLanesBounded Fs V c (storedLimits (P g)) true p) (plainLanesBounded Fs V c
      (storedLimits (P g)) false n))
    (Nat.beq (Nat.add (plainLanesValue V c (C (P g)) true p) (withGroupValue L g false (fun v => v)
        (nat_lit 0)))
      (Nat.add (plainLanesValue V c (C (P g)) false n) (withGroupValue L g true (fun v => v)
          (nat_lit 0))))))) s) (Nat.beq g' g)) l) t
/-- The parameters of a sector in the form needed for stored labels -/
def checkParams (P : PackParams) : Bool := lazyAnd (paramsAdmissible (nat_lit 0) (nat_lit 0) P)
    (lazyAnd (Nat.ble (nat_lit 2) P.nr)
  (lazyAnd (Nat.ble P.w (nat_lit 262144)) (lazyAnd (Nat.ble P.nz (nat_lit 262144)) (Nat.ble P.nh
      (nat_lit 262144)))))
/-- A test for all entries of a list of lists -/
def every {α : Type} (f : α → Bool) (l : List (List α)) : Bool := List.rec true (fun r _ s =>
    lazyAnd (List.rec true (fun x _ t => lazyAnd (f x) t) r) s) l

end

end QED.Algebra.RatCert.Replay

end
