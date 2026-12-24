/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertPoly

/-!
# Packed sparse polynomials for the set (d) domination check

A monomial in the eleven variables `s₁₁, s₂₂, s₁₂, t₁, t₂, u, B₅, B₇, B₈, H, d₀` is a natural
number whose base-32 digits are the exponents, in this order. The first five variables stand for
the two-loop scalar products, `u` for the inverse closed-loop parameter sum, `Bᵢ` for the ratios
`xᵢ u`, `H` for half the Gaussian dimension and `d₀` for the coefficient dimension. All
arithmetic is on natural numbers and integers, so the kernel evaluates it quickly.

The operators `domOp i` represent the negative Schwinger derivatives after the closed loop has
been integrated out: multiplication by the shifted denominator together with the trace term
`H u`, and the derivation of the coefficient variables. The letters 3, 4 and 8 stand for the
differences of the lines 3 and 0, 4 and 2, 8 and 5. These are linear in the loop momenta.
-/




@[expose] public section

namespace QED.ChainProof.SetDModel

open QED.Algebra.IBPCert (intIsZero Poly)

/-- A packed sparse polynomial. -/
abbrev DomPoly := List (ℕ × ℤ)

/-- The exponent of variable `k` in a packed monomial. -/
def domDigit (k m : ℕ) : ℕ := Nat.mod (Nat.div m (Nat.pow 32 k)) 32

/-- The packed variable `k`. -/
def domVar (k : ℕ) : ℕ := Nat.pow 32 k

/-- All digits of a packed monomial with at most eleven digits are below 16. -/
def domSmall (m : ℕ) : Bool := Nat.beq (Nat.land m 18595508138820112) 0

/-- Merge two sorted packed polynomials, with fuel. -/
def domMerge : ℕ → DomPoly → DomPoly → DomPoly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, a :: p, [] => a :: p
  | n + 1, a :: p, b :: q =>
    bif Nat.blt a.1 b.1 then a :: domMerge n p (b :: q)
    else bif Nat.beq a.1 b.1 then
      bif intIsZero (Int.add a.2 b.2) then domMerge n p q
      else (a.1, Int.add a.2 b.2) :: domMerge n p q
    else b :: domMerge n (a :: p) q

/-- Sum of two packed polynomials. -/
def domAdd (p q : DomPoly) : DomPoly := domMerge 1000000 p q

/-- Add neighbours in a list of packed polynomials. -/
def domPairs : List DomPoly → List DomPoly
  | p :: q :: l => domAdd p q :: domPairs l
  | l => l

/-- Balanced sum of a list of packed polynomials, with fuel. -/
def domSum : ℕ → List DomPoly → DomPoly
  | 0, l => l.foldr domAdd []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, p :: q :: l => domSum n (domPairs (p :: q :: l))

/-- Multiply a packed polynomial by one term. -/
def domShift (t : ℕ × ℤ) (p : DomPoly) : DomPoly :=
  p.map fun s => (Nat.add s.1 t.1, Int.mul s.2 t.2)

/-- Product of packed polynomials; the first factor should be the short one. -/
def domMul (m p : DomPoly) : DomPoly := domSum 40 (m.map fun t => domShift t p)

/-- The multipliers of the nine letters after the closed loop has been integrated out. -/
def domDen : ℕ → DomPoly
  | 0 =>
      [(1, 1)]
  | 1 =>
      [(32, 1)]
  | 2 =>
      [(1, 1), (32, 1), (1024, 2)]
  | 3 =>
      [(32768, -2)]
  | 4 =>
      [(32768, -2), (1048576, -2)]
  | 5 =>
      [(0, 1), (1, 1), (1073741825, -2), (2147483649, 1), (34359739392, 2), (35433481216, -2),
      (68719476768, 1), (1099511627777, -2), (1099511660544, 2), (1100585369601, 2),
      (1100585402368, -2), (1133871367168, -2), (1133872414720, 2), (2199023255552, -1),
      (2199023255553, 1), (2199023288320, -2), (35184405643264, 1)]
  | 6 =>
      [(0, 1), (2147483649, 1), (35433481216, -2), (68719476768, 1), (1100585369601, 2),
      (1100585402368, -2), (1133871367168, -2), (1133872414720, 2), (2199023255552, -1),
      (2199023255553, 1), (2199023288320, -2), (35184405643264, 1)]
  | 7 =>
      [(0, 1), (32, 1), (1073742848, 2), (2147483649, 1), (34359738400, -2), (35433481216, -2),
      (68719476768, 1), (1099511628800, 2), (1099512676352, -2), (1100585369601, 2),
      (1100585402368, -2), (1133871367168, -2), (1133872414720, 2), (2199023255552, -1),
      (2199023255553, 1), (2199023288320, -2), (35184405643264, 1)]
  | 8 =>
      [(0, -2), (32768, -2), (1073774592, 2), (34360786944, -2), (1099511627776, 2),
      (1099511660544, 2)]
  | _ => []

/-- The terms `n · s · u` for `n` the total exponent of the coefficient variables. -/
def domEuler (p : DomPoly) : DomPoly := p.filterMap fun s =>
  let n := Nat.add (Nat.add (domDigit 5 s.1) (domDigit 6 s.1))
    (Nat.add (domDigit 7 s.1) (domDigit 8 s.1))
  bif Nat.beq n 0 then none else some (Nat.add s.1 (domVar 5), Int.mul s.2 (Int.ofNat n))

/-- The term `c u ∂` for the variable `k`. -/
def domLower (k : ℕ) (c : ℤ) (p : DomPoly) : DomPoly := p.filterMap fun s =>
  bif Nat.beq (domDigit k s.1) 0 then none
  else some (Nat.add (Nat.sub s.1 (domVar k)) (domVar 5),
    Int.mul s.2 (Int.mul c (Int.ofNat (domDigit k s.1))))

/-- The derivation of the coefficient variables attached to a letter. -/
def domDer : ℕ → DomPoly → DomPoly
  | 5, p => domAdd (domEuler p) (domLower 6 (-1) p)
  | 6, p => domEuler p
  | 7, p => domAdd (domEuler p) (domLower 7 (-1) p)
  | 8, p => domAdd (domLower 6 1 p) (domLower 8 (-1) p)
  | _, _ => []

/-- The packed form of the operator attached to a letter. -/
def domOp (i : ℕ) (p : DomPoly) : DomPoly := domAdd (domMul (domDen i) p) (domDer i p)

/-- Monomials which the margin estimate accepts, or which contain `B₈`, after at most `r / 2`
further operators. -/
def domSafe (r m : ℕ) : Bool :=
  Nat.ble 1 (domDigit 8 m) ||
  (let a := Nat.add (Nat.mul 2 (domDigit 0 m)) (Nat.add (domDigit 2 m) (domDigit 3 m))
  let b := Nat.add (Nat.mul 2 (domDigit 1 m)) (Nat.add (domDigit 2 m) (domDigit 4 m))
  Nat.ble (Nat.add a r) (Nat.add (Nat.mul 2 (domDigit 6 m)) 7) &&
  Nat.ble (Nat.add b r) (Nat.add (Nat.mul 2 (domDigit 7 m)) 5) &&
  Nat.ble (Nat.add (Nat.add (Nat.add a b) (Nat.mul 2 (domDigit 5 m))) r) 9 &&
  Nat.ble (Nat.add (Nat.mul 2 (domDigit 5 m)) r) 7 &&
  Nat.ble 1 (Nat.add a b))

/-- The monomials which are not accepted. -/
def domKeep (r : ℕ) (p : DomPoly) : DomPoly := p.filter fun s => !domSafe r s.1

/-- Whether all monomials are small enough for digitwise multiplication. -/
def domValid (p : DomPoly) : Bool := p.all fun s => domSmall s.1

/-- The degree by which the letters of a word can raise the weights. -/
def domWeight (m : ℕ) : ℕ :=
  Nat.add (Nat.add (domDigit 3 m) (domDigit 4 m))
    (Nat.mul 2 (Nat.add (Nat.add (Nat.add (domDigit 0 m) (domDigit 1 m))
      (Nat.add (domDigit 2 m) (domDigit 5 m))) (Nat.add (domDigit 6 m) (domDigit 7 m))))

/-- The largest weight in a list of words. -/
def domMaxWeight (l : DomPoly) : ℕ := l.foldr (fun s r => Nat.max (domWeight s.1) r) 0

/-- Checked product. -/
def domMulO (m p : DomPoly) : Option DomPoly :=
  bif domValid m && domValid p then some (domMul m p) else none

/-- Checked product with a power. -/
def domPowO (q : DomPoly) : ℕ → DomPoly → Option DomPoly
  | 0, p => some p
  | n + 1, p => match domPowO q n p with
    | none => none
    | some r => domMulO q r

/-- Checked successive products with powers. -/
def domPowersO : List (DomPoly × ℕ) → DomPoly → Option DomPoly
  | [], p => some p
  | a :: l, p => match domPowersO l p with
    | none => none
    | some r => domPowO a.1 a.2 r

/-- All values of a list of optional polynomials. -/
def domAllO : List (Option DomPoly) → Option (List DomPoly)
  | [] => some []
  | none :: _ => none
  | some p :: l => match domAllO l with
    | none => none
    | some r => some (p :: r)

/-- A word in the letters 0 to 4, 9 and 10 as a polynomial. -/
def domOuter (s : ℕ × ℤ) : Option DomPoly :=
  domPowersO [(domDen 0, domDigit 0 s.1), (domDen 1, domDigit 1 s.1), (domDen 2, domDigit 2 s.1),
    (domDen 3, domDigit 3 s.1), (domDen 4, domDigit 4 s.1), ([(domVar 9, 1)], domDigit 9 s.1),
    ([(domVar 10, 1)], domDigit 10 s.1)] [(0, s.2)]

/-- Whether no monomial contains one of the variables in `ks`. -/
def domAvoid (ks : List ℕ) (l : DomPoly) : Bool :=
  l.all fun s => ks.all fun k => Nat.beq (domDigit k s.1) 0

/-- Whether removing one variable from `ks` leaves small digits. -/
def domLowOk (ks : List ℕ) (p : DomPoly) : Bool :=
  p.all fun s => ks.all fun k =>
    Nat.beq (domDigit k s.1) 0 || domSmall (Nat.sub s.1 (domVar k))

/-- The words containing the letter `k`, with one copy removed. -/
def domPeel (k : ℕ) (l : DomPoly) : DomPoly := l.filterMap fun s =>
  bif Nat.beq (domDigit k s.1) 0 then none else some (Nat.sub s.1 (domVar k), s.2)

/-- The words without the letter `k`. -/
def domRest (k : ℕ) (l : DomPoly) : DomPoly := l.filter fun s => Nat.beq (domDigit k s.1) 0

/-- Drop the accepted monomials once the letter 8 has been used up. -/
def domPrune (l p : DomPoly) : DomPoly :=
  bif domAvoid [8] l then domKeep (domMaxWeight l) p else p

/-- The unaccepted part of a product of the outer words with the current polynomial. -/
def domLeaf (p l acc : DomPoly) : Option DomPoly :=
  bif domAvoid [5, 6, 7, 8] l then
    match domAllO (l.map domOuter) with
    | none => none
    | some r =>
      let r' := domSum 40 r
      bif domValid r' then
        some (domAdd (domSum 40 (r'.map fun t => domKeep 0 (domShift t p))) acc)
      else none
  else none

/-- Accumulate the unaccepted part of the numerator, one letter of `ks` at a time. The words
containing the letter 8 must come first in `ks`. -/
def domRun : ℕ → List ℕ → DomPoly → DomPoly → DomPoly → Option DomPoly
  | 0, _, _, _, _ => none
  | n + 1, ks, p, l, acc =>
    bif l.isEmpty then some acc else
    let p' := bif Nat.beq ks.length 4 then p else domPrune l p
    bif p'.isEmpty then some acc else
    bif domValid p' && (domValid l && (domLowOk [6, 7, 8] p' && domLowOk [5, 6, 7, 8] l)) then
      match ks with
      | [] => domLeaf p' l acc
      | k :: ks =>
        bif Nat.ble 5 k && Nat.ble k 8 then
          match domRun n ks p' (domRest k l) acc with
          | none => none
          | some acc => domRun n (k :: ks) (domOp k p') (domPeel k l) acc
        else none
    else none

/-- The original line `i` in terms of the letters. -/
def domLine : ℕ → DomPoly
  | 3 => [(1, 1), (32768, 1)]
  | 4 => [(1024, 1), (1048576, 1)]
  | 8 => [(33554432, 1), (1099511627776, 1)]
  | i => [(domVar i, 1)]

/-- The coefficient polynomial in `d₀`, without its zero terms. -/
def domCoeff : ℕ → Poly → DomPoly
  | _, [] => []
  | n, c :: p => bif intIsZero c then domCoeff (Nat.succ n) p
    else (Nat.mul n (domVar 10), c) :: domCoeff (Nat.succ n) p

/-- The word with multiplicities `a` in the relabelled lines `ks`. -/
def domTerm (ks a : List ℕ) (c : Poly) : Option DomPoly :=
  bif Nat.ble c.length 16 then
    domPowersO (List.zipWith (fun k n => (domLine k, n)) ks a) (domCoeff 0 c)
  else none

/-- The complete check for a list of terms and a relabelling of the lines. -/
def domCheck (ks : List ℕ) (l : List (List ℕ × Poly)) : Bool :=
  match domAllO (l.map fun t => domTerm ks t.1 t.2) with
  | none => false
  | some r => match domRun 14 [8, 7, 6, 5] [(0, 1)] (domSum 40 r) [] with
    | some [] => true
    | _ => false

end QED.ChainProof.SetDModel
