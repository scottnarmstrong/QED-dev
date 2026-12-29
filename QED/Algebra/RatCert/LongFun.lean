/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredFun

/-!
# Relations with long coefficients: the test

A combination of labels whose coefficients are the functions of a stored record is compared with a
cofactor times one more label, one group of columns at a time. The comparison may be restricted to
the first powers of `d - 4` in each lane. The meaning is in `Long`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
noncomputable section

/-- The terms of a long relation: number of the function, cofactor, label. -/
inductive LongTerms where | z | c (p : Nat) (f : Cofactor) (L : Label) (l : LongTerms)

/-- A relation with long coefficients. The functions of the record `V` are the coefficients of the
labels in `p` (positive numerators) and `n` (negative ones), `K` and the powers `E` are the common
denominator, and the sum is the cofactor `v` times the label `M`, divided by this denominator. -/
structure LongRelation where
  V : StoredValue
  K : Nat
  E : Nat
  v : Cofactor
  M : Label
  p : LongTerms
  n : LongTerms

/-- One product in the group `g`: `x` times the value of the label, if this has the sign `s`, plus
`r`. -/
def productInGroup (L : Label) (g : Nat) (s : Bool) (x r : Nat) : Nat := withGroupValue L g s
    (fun v => Nat.add (Nat.mul x v) r) r

/-- The sum of the products with the sign `s`; all numerators in the list have the sign `b`. -/
def longSum (V : StoredValue) (c : DigitClass) (g : Nat) (b s : Bool) (l : LongTerms) (r : Nat) :
    Nat := LongTerms.rec r
  (fun p f L _ r => productInGroup L g (sameSign b s) (Nat.mul (signedDifference b (numeratorDigits
      c V p) (numeratorBias c V p)) (cofactorValue f)) r) l

/-- The bits of a cofactor. -/
def cofactorBits (Fs : Nat → Factor) (f : Cofactor) : Nat := Nat.mod (cofactorBounds Fs f)
    (twoPow (nat_lit 20))

/-- The norm of a numerator: number of its places times the largest digit. -/
def numeratorNorm (V : StoredValue) (p b' : Nat) : Nat := StoredValue.rec (fun _ B x =>
    withBlock B (shortField x p (nat_lit 448)) (fun b => DigitBlock.rec (fun b z _ _ _ =>
  Nat.mul (Nat.mul z (shortField x p (nat_lit 480))) (twoPow (Nat.add (Nat.pred b) b'))) b)
      (nat_lit 0)) V

/-- The sum of the norms of the coefficients. -/
def longNorm (Fs : Nat → Factor) (V : StoredValue) (l : LongTerms) (r : Nat) : Nat :=
    LongTerms.rec r (fun p f _ _ r => Nat.add (numeratorNorm V p (cofactorBits Fs f)) r) l

/-- The limits for the bits and the degrees of a coefficient. -/
def longLimits (P : PackParams) : Nat := PackParams.rec (fun w nz nh _ zm em _ _ =>
    Nat.add (Nat.add w (Nat.add
  (Nat.shiftLeft (Nat.succ (Nat.sub nz zm)) (nat_lit 20)) (Nat.shiftLeft (Nat.succ (Nat.sub nh em))
      (nat_lit 40)))) guardBits) P

/-- The sign of each numerator, and the bounds of each numerator and cofactor. -/
def longBounded (Fs : Nat → Factor) (V : StoredValue) (c : DigitClass) (G : Nat) (b : Bool)
    (l : LongTerms) : Bool := LongTerms.rec true
  (fun p f _ _ s => lazyAnd (lazyAnd (Bool.rec (Nat.ble (numeratorDigits c V p) (numeratorBias c V
      p)) (Nat.ble (numeratorBias c V p) (numeratorDigits c V p)) b)
    (lazyAnd (checkCofactor Fs c f) (boundsLe G (Nat.add (numeratorBounds V p) (cofactorBounds Fs
        f))))) s) l

/-- The number of powers of `e` that are compared in the lane `t`. -/
def comparedPowers (q t : Nat) : Nat := Nat.mod (Nat.shiftRight q (Nat.mul (nat_lit 16) t))
    (nat_lit 65536)
/-- The mask of the powers that are compared. -/
def comparedMask (P : PackParams) (q : Nat) : Nat := Nat.rec (nat_lit 0)
  (fun t s => Nat.add s (Nat.shiftLeft (ones (Nat.mul (rowBits P) (comparedPowers q t)))
      (Nat.mul (C P) t))) P.ts
/-- The number of compared powers of `e` is at most the number of rows in each lane. -/
def comparedLe (P : PackParams) (q : Nat) : Bool := Nat.rec true (fun t s =>
    lazyAnd (Nat.ble (comparedPowers q t) P.nh) s) P.ts
/-- `2 ^ (w - 1)` in each place. -/
def digitBias (P : PackParams) : Nat := copies (twoPow (Nat.pred P.w)) P.w
    (Nat.mul (Nat.mul P.nz P.nh) P.ts)

/-- The comparison: all places for `q = 0`, otherwise only the first powers of `e` in each lane. -/
def compareLanes (P : PackParams) (q a b : Nat) : Bool := Nat.rec (Nat.beq a b)
  (fun _ _ => lazyAnd (comparedLe P q) (Nat.beq (Nat.land (Nat.sub (Nat.add a (digitBias P)) b)
      (comparedMask P q)) (Nat.land (digitBias P) (comparedMask P q)))) q

/-- **The test of a long relation in the group `g`.** -/
def checkLongInGroup (Fs : Nat → Factor) (P : PackParams) (c : DigitClass) (q g : Nat)
    (r : LongRelation) : Bool := LongRelation.rec (fun V _ _ v M p n =>
  lazyAnd (lazyAnd (checkClass P c) (lazyAnd (lazyAnd (Nat.ble (nat_lit 1) P.zm)
      (Nat.ble (nat_lit 1) P.em)) (lazyAnd (Nat.ble P.zm P.nz) (Nat.ble P.em P.nh)))) <|
  lazyAnd (lazyAnd (longBounded Fs V c (longLimits P) true p) (longBounded Fs V c (longLimits P)
      false n)) <|
  lazyAnd (lazyAnd (checkCofactor Fs c v) (boundsLe (longLimits P)
      (Nat.add (Nat.add (twoPow (nat_lit 20)) (twoPow (nat_lit 40))) (cofactorBounds Fs v)))) <|
  lazyAnd (Nat.blt (Nat.mul (longNorm Fs V p (longNorm Fs V n (twoPow (cofactorBits Fs v))))
      (twoPow P.ht)) (twoPow (Nat.pred P.w)))
    (compareLanes P q (longSum V c g true true p (longSum V c g false true n (productInGroup M g
        false (cofactorValue v) (nat_lit 0))))
      (longSum V c g true false p (longSum V c g false false n (productInGroup M g true
          (cofactorValue v) (nat_lit 0)))))) r

/-- One function against the common denominator, and its column against the label. -/
def checkLongTerm (x K E p : Nat) (f : Cofactor) (L : Label) : Bool :=
  lazyAnd (lazyAnd (Nat.beq (Nat.add (cofactorPowers f) (Nat.shiftRight (columnAndPowers x p)
      (nat_lit 64))) E) (Nat.beq (Nat.mul (cofactorInteger f) (functionInteger x p)) K))
    (lazyAnd (cofactorOrdered f) (Nat.beq (Nat.mod (columnAndPowers x p) (twoPow (nat_lit 64)))
        (Label.rec (fun _ k _ => k) L)))
/-- Every function of a list agrees with the common denominator and with its label. -/
def longTermsMatch (x K E : Nat) (l : LongTerms) : Bool := LongTerms.rec true (fun p f L _ s =>
    lazyAnd (checkLongTerm x K E p f L) s) l
/-- The numbers of the functions as a set, and how many there are. -/
def longFunctionSet (l : LongTerms) (r : Nat) : Nat := LongTerms.rec r (fun p _ _ _ s =>
    Nat.add (twoPow p) s) l
/-- The number of the terms, plus `r`. -/
def longCount (l : LongTerms) (r : Nat) : Nat := LongTerms.rec r (fun _ _ _ _ s => Nat.succ s) l

/-- **The part of the test without large numbers**: each function of the record occurs once. -/
def checkLongShape (r : LongRelation) : Bool := LongRelation.rec (fun V K E v _ p n =>
    StoredValue.rec (fun N B x =>
  lazyAnd (lazyAnd (checkBlocks B) (smallPowers N x)) <|
  lazyAnd (lazyAnd (Nat.ble (nat_lit 1) K) (lazyAnd (Nat.blt E (twoPow (nat_lit 320)))
      (lazyAnd (cofactorOrdered v) (Nat.blt (cofactorPowers v) (twoPow (nat_lit 320)))))) <|
  lazyAnd (lazyAnd (longTermsMatch x K E p) (longTermsMatch x K E n)) <|
  lazyAnd (Nat.beq (longCount p (longCount n (nat_lit 0))) N) (Nat.beq (Nat.succ (longFunctionSet p
      (longFunctionSet n (nat_lit 0)))) (twoPow N))) V) r

end
end QED.Algebra.RatCert.Replay

end
