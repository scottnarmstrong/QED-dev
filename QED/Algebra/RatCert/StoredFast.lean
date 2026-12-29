/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredFun

/-!
# Relations and stored labels of a sector: the faster test

The kernel remembers the entry of a label for a group, so it goes through the list of a label once
and not once for each term. The numerators of the stored labels are read in large blocks, which many
labels share.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
noncomputable section
/-- The list from the first entry for the group `g` on -/
def fromGroup (g : Nat) (l : GroupValues) : GroupValues := GroupValues.rec .z (fun g' h s v t ih =>
    Bool.rec ih (.c g' h s v t) (Nat.beq g' g)) l
/-- The values of a label from the first entry for the group `g` on. The kernel remembers this list.
-/
def labelFromGroup (g : Nat) (L : Label) : GroupValues := Label.rec (fun _ _ vs => fromGroup g vs) L
/-- `f v` if the label has the value `v` with the sign `b` in the group `g`, else `r` -/
def withGroupValueFast (L : Label) (g : Nat) (b : Bool) (f : Nat → Nat) (r : Nat) : Nat :=
    GroupValues.rec r (fun _ _ s v _ _ => Bool.rec r (f v) (sameSign s b)) (labelFromGroup g L)
/-- The sum of the terms with the sign `b` in the group `g`. -/
def termSumFast (P : PackParams) (l : ShortTerms) (g : Nat) (b : Bool) : Nat := ShortTerms.rec
    (nat_lit 0) (fun L _ s => withGroupValueFast L g b (fun v => Nat.add v s) s)
  (fun k L _ s => withGroupValueFast L g b (fun v => Nat.add (Nat.mul (shortPolyNumber P k) v) s) s)
      l
/-- One side of a relation in the group `g`. -/
def relationSideFast (P : PackParams) (p n : ShortTerms) (g : Nat) : Nat :=
    Nat.add (termSumFast P p g true) (termSumFast P n g false)
/-- The first entry of a label for the group `g` lies in the box of this group. -/
def smallLabelFast (P : PackParams) (g : Nat) (L : Label) : Bool := GroupValues.rec true
    (fun _ h _ v _ _ => smallNumber P h v) (labelFromGroup g L)
/-- The same for all labels of a list of terms. -/
def smallTermsFast (P : PackParams) (g : Nat) (l : ShortTerms) : Bool := ShortTerms.rec true
    (fun L _ s => lazyAnd (smallLabelFast P g L) s) (fun _ L _ s => lazyAnd (smallLabelFast P g L)
    s) l
/-- The part of the test for the group `g`, with one look-up for each label. -/
def checkRelationFast (P : Nat → PackParams) (g : Nat) (r : Relation) : Bool :=
    Relation.rec (fun p n l => Bool.rec true
  (lazyAnd (smallTermsFast (P g) g p) (lazyAnd (smallTermsFast (P g) g n) (Nat.beq (relationSideFast
      (P g) p n g) (relationSideFast (P g) n p g)))) (isListedGroup g l)) r
/-- The groups of a list of values increase, from `lo` on. -/
def groupsSorted (l : GroupValues) : Nat → Bool := GroupValues.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
  (fun g _ _ _ _ ih lo => lazyAnd (Nat.ble lo g) (ih (Nat.succ g))) l
/-- The groups of a label increase, so each group occurs once. -/
def labelSorted (L : Label) : Bool := Label.rec (fun _ _ vs => groupsSorted vs (nat_lit 0)) L
/-- The same for all labels of a list of terms. -/
def termsSorted (l : ShortTerms) : Bool := ShortTerms.rec true (fun L _ s => lazyAnd (labelSorted L)
    s)
  (fun _ L _ s => lazyAnd (labelSorted L) s) l
/-- The groups of each label of a relation increase. -/
def relationSorted (r : Relation) : Bool := Relation.rec (fun p n _ => lazyAnd (termsSorted p)
    (termsSorted n)) r
/-- Blocks of the same shape one after the other, the first one in the lowest digits -/
def joinBlocks (l : List DigitBlock) : Nat := List.rec (nat_lit 0) (fun B _ s => DigitBlock.rec
    (fun b z _ l2 x =>
  Nat.add x (Nat.shiftLeft s (Nat.mul (Nat.mul b z) (twoPow l2)))) B) l
/-- The first row and the number of rows of the function `p` -/
def firstRow (V : StoredValue) (p : Nat) : Nat := StoredValue.rec (fun _ _ x => shortField x p
    (nat_lit 464)) V
/-- The number of rows of the function `p`. -/
def rowCount (V : StoredValue) (p : Nat) : Nat := StoredValue.rec (fun _ _ x => shortField x p
    (nat_lit 480)) V
/-- The block `B` is in the large block `S` from the row `r` on -/
def blockInside (S : DigitBlock) (r : Nat) (B : DigitBlock) : Bool := DigitBlock.rec (fun b z _ _
    X => DigitBlock.rec (fun b' z' _ l2 x => lazyAnd (lazyAnd (checkBlock S) (lazyAnd (Nat.beq b' b)
    (Nat.beq z' z)))
  (Nat.beq (bitField X (Nat.mul (Nat.mul b z) r) (Nat.mul (Nat.mul b z) (twoPow l2))) x)) B) S
/-- The block of the function `p` is there, and the rows of the function lie in this block -/
def functionInside (V : StoredValue) (p : Nat) (S : DigitBlock) (r : Nat) : Bool := StoredValue.rec
    (fun _ B x => withBlock B (shortField x p (nat_lit 448)) (fun b => lazyAnd (blockInside S r b)
  (DigitBlock.rec (fun _ _ _ l2 _ => Nat.ble (Nat.add (shortField x p (nat_lit 464)) (shortField x p
      (nat_lit 480))) (twoPow l2)) b)) false) V
/-- The rows `r, ..., r + a - 1` of a block at the distances of the class, each digit with its
offset. -/
def blockDigits (c : DigitClass) (S : DigitBlock) (r a : Nat) : Nat := bitField (spreadBlock c S)
    (rows c r) (rows c a)
/-- The offsets of a numerator -/
def blockDigitsBias (c : DigitClass) (S : DigitBlock) (a : Nat) : Nat := evalFirst a fun a =>
    DigitBlock.rec (fun b z _ _ _ => Nat.add (blockBias c b z a) (nat_lit 0)) S
/-- The bounds of a numerator: bits, length in `z`, length in `e`, in fields of 20 bits -/
def blockDigitsBounds (S : DigitBlock) (a : Nat) : Nat := DigitBlock.rec (fun b z _ _ _ =>
    Nat.add b (Nat.add (Nat.shiftLeft z (nat_lit 20)) (Nat.shiftLeft a (nat_lit 40)))) S
/-- The lanes of a stored label in a group: distance to the lane before, number of the function,
large block with its digits, first row of the block of the function there, cofactor -/
inductive StoredLanes where | z | c (d p : Nat) (S : DigitBlock) (r : Nat) (f : Cofactor)
    (l : StoredLanes)
/-- The sum of the numerators times cofactors at their lanes, for numerators of the sign `b`. -/
def lanesValue (V : StoredValue) (c : DigitClass) (C : Nat) (b : Bool) (l : StoredLanes) : Nat :=
    StoredLanes.rec (nat_lit 0) (fun d p S r f _ s =>
  Nat.shiftLeft (Nat.add (Nat.mul (signedDifference b (blockDigits c S (Nat.add r (firstRow V p))
      (rowCount V p)) (blockDigitsBias c S (rowCount V p))) (cofactorValue f)) s) (Nat.mul C d)) l
/-- The number of the last lane of a list. -/
def lanesEnd (l : StoredLanes) : Nat := StoredLanes.rec (nat_lit 0) (fun d _ _ _ _ _ s =>
    Nat.add d s) l
/-- The sign of each numerator is `b`, and the product with its cofactor stays in the limits `G`. -/
def lanesBounded (Fs : Nat → Factor) (V : StoredValue) (c : DigitClass) (G : Nat) (b : Bool)
    (l : StoredLanes) : Bool := StoredLanes.rec true (fun _ p S r f _ s =>
  lazyAnd (lazyAnd (functionInside V p S r)
      (lazyAnd (Bool.rec (Nat.ble (blockDigits c S (Nat.add r (firstRow V p)) (rowCount V p))
      (blockDigitsBias c S (rowCount V p)))
    (Nat.ble (blockDigitsBias c S (rowCount V p)) (blockDigits c S (Nat.add r (firstRow V p))
        (rowCount V p))) b) (lazyAnd (checkCofactor Fs c f) (boundsLe G (Nat.add (blockDigitsBounds
        S (rowCount V p)) (cofactorBounds Fs f)))))) s) l
/-- The groups of a stored label: number, class, lanes with positive and with negative value -/
inductive StoredGroups where | z | c (g : Nat) (c : DigitClass) (p n : StoredLanes)
    (l : StoredGroups)
/-- A stored label -/
structure StoredLabel where
  L : Label
  V : StoredValue
  l : StoredGroups
/-- The set of the groups of a stored label, one bit for each. -/
def storedGroupSet (l : StoredGroups) : Nat := StoredGroups.rec (nat_lit 0) (fun g _ _ _ _ s =>
    Nat.lor (twoPow g) s) l
/-- All functions of a list of lanes; `i` is the lane before -/
def lanesMatch (x y : Nat) (l : StoredLanes) (i : Nat) : Bool := StoredLanes.rec (motive := fun _ =>
    Nat → Bool) (fun _ => true)
  (fun d p _ _ f _ ih i => lazyAnd (checkFunction x y p (Nat.add i d) f) (ih (Nat.add i d))) l i
/-- The numbers of the functions as a set, and how many there are -/
def lanesFunctionSet (l : StoredLanes) (r : Nat) : Nat := StoredLanes.rec r (fun _ p _ _ _ _ s =>
    Nat.add (twoPow p) s) l
/-- The number of the entries of a list of lanes, plus `r`. -/
def lanesCount (l : StoredLanes) (r : Nat) : Nat := StoredLanes.rec r (fun _ _ _ _ _ _ s =>
    Nat.succ s) l
/-- The groups are increasing, from `lo` on, and below `G` -/
def storedGroupsSorted (G : Nat) (l : StoredGroups) : Nat → Bool := StoredGroups.rec (motive :=
    fun _ => Nat → Bool) (fun _ => true) (fun g _ _ _ _ ih lo =>
  lazyAnd (lazyAnd (Nat.ble lo g) (Nat.ble (Nat.succ g) G)) (ih (Nat.succ g))) l
/-- The lanes increase: each distance after the first is positive -/
def lanesSorted (l : StoredLanes) : Bool := StoredLanes.rec true (fun _ _ _ _ _ l s =>
    lazyAnd (StoredLanes.rec true (fun d _ _ _ _ _ _ => Nat.ble (nat_lit 1) d) l) s) l
/-- The lanes as a set -/
def laneSet (l : StoredLanes) : Nat := StoredLanes.rec (nat_lit 0) (fun d _ _ _ _ _ s =>
    Nat.shiftLeft (Nat.succ s) d) l
/-- The part of the test of a stored label without large numbers: `T g` are the lanes of the group
`g`; each function occurs once -/
def checkStoredShape (G : Nat) (T : Nat → Nat) (t : StoredLabel) : Bool := StoredLabel.rec
    (fun L V l => lazyAnd (lazyAnd (storedGroupsSorted G l (nat_lit 0)) (Nat.beq (storedGroupSet l)
    (labelGroups L))) (StoredValue.rec (fun n B x =>
  lazyAnd (checkBlocks B) <| lazyAnd (smallPowers n x) <| lazyAnd (StoredGroups.rec true
      (fun g _ p m _ s => lazyAnd (lazyAnd (lazyAnd (lanesMatch x (T g) p (nat_lit 0)) (lanesMatch x
      (T g) m (nat_lit 0)))
    (lazyAnd (lazyAnd (lanesSorted p) (lanesSorted m)) (Nat.beq (Nat.land (laneSet p) (laneSet m))
        (nat_lit 0)))) s) l)
  (lazyAnd (Nat.beq (StoredGroups.rec (nat_lit 0) (fun _ _ p m _ s => lanesCount p (lanesCount m s))
      l) n)
    (Nat.beq (Nat.succ (StoredGroups.rec (nat_lit 0) (fun _ _ p m _ s => lanesFunctionSet p
        (lanesFunctionSet m s)) l)) (twoPow n)))) V)) t
/-- The test of a stored label in the group `g` -/
def checkStoredInGroup (Fs : Nat → Factor) (P : Nat → PackParams) (g : Nat) (t : StoredLabel) :
    Bool := StoredLabel.rec (fun L V l => lazyAnd (smallLabelFast (P g) g L) <| StoredGroups.rec
    true (fun g' c p n _ s => Bool.rec s (lazyAnd (lazyAnd (checkClass (P g) c)
  (lazyAnd (lazyAnd (Nat.ble (Nat.succ (lanesEnd p)) (P g).ts) (Nat.ble (Nat.succ (lanesEnd n))
      (P g).ts))
  (lazyAnd (lazyAnd (lanesBounded Fs V c (storedLimits (P g)) true p) (lanesBounded Fs V c
      (storedLimits (P g)) false n))
    (Nat.beq (Nat.add (lanesValue V c (C (P g)) true p) (withGroupValueFast L g false (fun v => v)
        (nat_lit 0)))
      (Nat.add (lanesValue V c (C (P g)) false n) (withGroupValueFast L g true (fun v => v)
          (nat_lit 0))))))) s) (Nat.beq g' g)) l) t

end

end QED.Algebra.RatCert.Replay

end
