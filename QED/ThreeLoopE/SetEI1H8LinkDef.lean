/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.ThreeLoopE.SetEI1H8Word
public import QED.Polylog.MovingWordPackedTable

/-!
# The kernel check from the tables of the `u` step to packed sums

The sum over the rows `(A, j, k, T)` of `A * h8TabV ... j k T s g` is a combination of prefactors
`e` with packed sums `E` of products of words at infinity. The kernel checks this in two steps.

* `uRow`, `gRow`: rows of a table with the values of single words in `u` and in `g`, `24` times the
  value as a packed sum.
* `unitChk`: for one prefactor, the terms of all rows add up to the sums `E`.

The soundness is in `SetEI1H8Link`.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H8

/-! ### Data -/

/-- Search tree for the numbers of the letters. -/
inductive NTree
  | leaf
  | node (l : NTree) (k v : ℕ) (r : NTree)

/-- The number of the letter `n`, or `n` itself. -/
def NTree.look (n : ℕ) : NTree → ℕ
  | .leaf => n
  | .node l k v r => bif Nat.beq n k then v else bif Nat.ble n k then l.look n else r.look n

/-- The pairs of a tree. -/
def NTree.toList : NTree → List (ℕ × ℕ)
  | .leaf => []
  | .node l k v r => l.toList ++ (k, v) :: r.toList

/-- Search tree for the values of words; the key is the word in base 16. -/
inductive WTab
  | leaf
  | node (l : WTab) (k : ℕ) (S : MwordPacked.Sum) (r : WTab)

/-- The value of the word `k`; the answer is `false` if the word is not in the table. -/
noncomputable def WTab.get (k : ℕ) (K : MwordPacked.Sum → Bool) (T : WTab) : Bool :=
  WTab.rec (motive := fun _ => Bool) false (fun _ q S _ il ir =>
    cond (Nat.beq k q) (K S) (cond (Nat.ble k q) il ir)) T

/-- A property of all rows. -/
def WTab.All (p : ℕ → MwordPacked.Sum → Prop) : WTab → Prop
  | .leaf => True
  | .node l k S r => p k S ∧ l.All p ∧ r.All p

/-- A check of all rows. -/
def WTab.all (p : ℕ → MwordPacked.Sum → Bool) : WTab → Bool
  | .leaf => true
  | .node l k S r => p k S && (l.all p && r.all p)

/-- A word as a number in base 16. -/
def code16 : List ℕ → ℕ
  | [] => 0
  | a :: w => a + 1 + 16 * code16 w

/-- The word of a number in base 16. -/
def dec16 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else (c % 16 - 1) :: dec16 f (c / 16)

/-- Code of the word with number `id`: the table `W` of the check by derivatives, and from `2048`
on the table `X` of further words. -/
noncomputable def codeOf (W X : Table) (id : ℕ) : ℕ :=
  bif Nat.blt id 2048 then W.code id else X.code (id - 2048)

/-- Value of the word with number `id`. -/
noncomputable def wval (Λ : ℕ → ℝ) (W X : Table) (id : ℕ) : ℝ :=
  mwordInf ((dec 5 (codeOf W X id)).map Λ)

/-! ### The value of one word -/

/-- The length of a power of a logarithm, or `0`. -/
def powLen : List ℕ → ℕ
  | [] => 0
  | n :: t => bif Nat.ble 512 n && (Nat.blt n 1024 && t.all (Nat.beq n)) then t.length + 1 else 0

/-- A power of a logarithm as a product. -/
def splitW (w : List ℕ) : List (List ℕ) :=
  bif Nat.beq (powLen w) 0 then [w] else List.replicate (powLen w) [w.headD 0 - 512]

/-- `24` times a term, with powers of logarithms as products. -/
def norm24 (p : ℤ × List (List ℕ)) : ℤ × List (List ℕ) :=
  bif Nat.beq (24 % (p.2.map fun w => (powLen w).factorial).prod) 0 then
    (p.1 * (24 / (p.2.map fun w => (powLen w).factorial).prod : ℕ), p.2.flatMap splitW)
  else (24 * p.1, p.2)

/-- Insert in a sorted list. -/
def insSort (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => bif Nat.ble a b then a :: b :: l else b :: insSort a l

/-- Equality of lists of numbers. -/
def eqList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && eqList l m
  | _, _ => false

/-- Add a term to a list. -/
def addTerm (k : List ℕ) (z : ℤ) : List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | [] => [(k, z)]
  | p :: l => bif eqList k p.1 then (p.1, z + p.2) :: l else p :: addTerm k z l

/-- The codes of the words of a product. -/
def codesOf (ws : List (List ℕ)) : List ℕ := ws.foldr (fun w l => insSort (MwordPacked.enc w) l) []

/-- The words of a product have letters of the table and can be read from their codes. -/
def codable (ws : List (List ℕ)) : Bool := ws.all fun w =>
  w.all (Nat.blt · 512) && eqList (dec 5 (MwordPacked.enc w)) w

/-- The codes of the words of a packed product. -/
noncomputable def idCodes (W X : Table) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, p => bif Nat.beq p 0 then [] else
      insSort (codeOf W X (p % 4096)) (idCodes W X f (p / 4096))

/-- Subtract a packed sum. -/
noncomputable def subSum (W X : Table) : MwordPacked.Sum → List (List ℕ × ℤ) → List (List ℕ × ℤ)
  | .nil, l => l
  | .cons p a b S, l => subSum W X S (addTerm (idCodes W X 5 p) (Int.subNatNat b a) l)

/-- All keys have at most five words. -/
def keysLt : MwordPacked.Sum → Bool
  | .nil => true
  | .cons p _ _ S => Nat.blt p (4096 ^ 5) && keysLt S

/-- A formal sum in words is `S / 24`. -/
noncomputable def eqSum (W X : Table) (F : WordSum) (S : MwordPacked.Sum) : Bool :=
  (F.all fun p => codable (norm24 p).2) && (keysLt S && (subSum W X S (F.foldr (fun p l =>
    addTerm (codesOf (norm24 p).2) (norm24 p).1 l) [])).all fun p => p.2 == 0)

/-- Check of a word in `u`. -/
noncomputable def uRow (W X : Table) (O : List ℕ) (P : List (ℕ × ℕ)) (N : NTree) (one k : ℕ)
    (S : MwordPacked.Sum) : Bool :=
  wordOk O P (dec16 5 k) && eqSum W X
    (symPrune one (wordSym (N.look ·) one O 0 ((dec16 5 k).map (enc 0)))) S

/-- Check of a word in `g`; the number of the root is `15`. -/
noncomputable def gRow (W X : Table) (N : NTree) (one k : ℕ) (S : MwordPacked.Sum) : Bool :=
  (dec16 5 k).all (Nat.blt · 15) && eqSum W X
    (symPrune one (symAt (rootTab (N.look ·) one 0 15) ((dec16 5 k).map (enc 0)))) S

/-! ### The terms of one prefactor -/

/-- The words for a double pole with letter `j`: letter of the prefactor, sign, word. -/
def expW (j : ℕ) : List ℕ → List (ℕ × Bool × List ℕ)
  | [] => [(0, false, [])]
  | x :: w => bif Nat.beq x j then expW j w else [(x, false, x :: w), (x, true, j :: w)]

/-- The words for a pole of order `k`. -/
def expK (j k : ℕ) (w : List ℕ) : List (ℕ × Bool × List ℕ) :=
  bif Nat.beq k 1 then [(0, false, j :: w)] else expW j w

/-- The coefficient, positive and negative part, that belongs to the letter `x`. -/
def coefOf (x : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | p :: C => bif Nat.beq x p.1 then p.2 else coefOf x C

/-- The word in `s` as a key. -/
def yKey (κ : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: w => κ i + 64 * yKey κ w

/-- Add `(a - b) * J * v` with the word in `s` and the constant in `off`. -/
noncomputable def addJ (off v a b : ℕ) (J : MwordPacked.Sum) : Tree → (Tree → Bool) → Bool :=
  MwordPacked.Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun u r d _ ih t K => insDigits 5 v u fun p => cond (Nat.blt p (4096 ^ 5))
      (mwpForce (Nat.add off (Nat.mul 16777216 p)) fun key =>
        mwpForce (Nat.add (Nat.mul a r) (Nat.mul b d)) fun a' =>
        mwpForce (Nat.add (Nat.mul a d) (Nat.mul b r)) fun b' =>
        t.ins key a' b' fun t => ih t K) false) J

/-- Add `(a - b) * J * G`. -/
noncomputable def addG (off a b : ℕ) (J G : MwordPacked.Sum) : Tree → (Tree → Bool) → Bool :=
  MwordPacked.Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun v r d _ ih t K =>
      mwpForce (Nat.add (Nat.mul a r) (Nat.mul b d)) fun a' =>
      mwpForce (Nat.add (Nat.mul a d) (Nat.mul b r)) fun b' =>
      addJ off v a' b' J t fun t => ih t K) G

/-- Add the words of one term with coefficient `m - n`. -/
noncomputable def addExp (JT : WTab) (C : List (ℕ × ℕ × ℕ)) (off m n : ℕ) (G : MwordPacked.Sum)
    (l : List (ℕ × Bool × List ℕ)) : Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun e _ ih t K =>
      mwpForce (Nat.add (Nat.mul (coefOf e.1 C).1 m) (Nat.mul (coefOf e.1 C).2 n)) fun a =>
      mwpForce (Nat.add (Nat.mul (coefOf e.1 C).1 n) (Nat.mul (coefOf e.1 C).2 m)) fun b =>
      cond (Nat.beq a b) (ih t K) (mwpForce (code16 e.2.2) fun k =>
        cond (eqList (dec16 5 k) e.2.2) (JT.get k fun J =>
          cond e.2.1 (addG off b a J G t fun t => ih t K) (addG off a b J G t fun t => ih t K))
          false)) l

/-- Add the terms of a row. -/
noncomputable def addRow (JT GT : WTab) (κ : ℕ → ℕ) (C : List (ℕ × ℕ × ℕ)) (j k : ℕ)
    (T : List I1B1Term) : Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun c _ ih t K => mwpForce (yKey κ c.2.2.2.1) fun y => cond (Nat.blt y 16777216)
      (mwpForce (Nat.add y (Nat.mul (2 ^ 84) c.2.1)) fun off =>
        mwpForce c.1.toNat fun m => mwpForce (-c.1).toNat fun n =>
        mwpForce (code16 c.2.2.2.2) fun q => cond (eqList (dec16 5 q) c.2.2.2.2)
          (GT.get q fun G => addExp JT C off m n G (expK j k c.2.2.1) t fun t => ih t K) false)
      false) T

/-- Add the terms of all rows `(j, k, T)`; `C` has the coefficients of every row. -/
noncomputable def addRows (JT GT : WTab) (κ : ℕ → ℕ) (R : List (ℕ × ℕ × List I1B1Term)) :
    List (List (ℕ × ℕ × ℕ)) → Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => List (List (ℕ × ℕ × ℕ)) → Tree → (Tree → Bool) → Bool)
    (fun _ t K => K t) (fun ρ _ ih C t K =>
      cond (C.headD []).isEmpty (ih C.tail t K)
        (addRow JT GT κ (C.headD []) ρ.1 ρ.2.1 ρ.2.2 t fun t => ih C.tail t K)) R

/-- All words of a packed product have numbers below `2048`. -/
def lowIds : ℕ → ℕ → Bool
  | 0, p => Nat.beq p 0
  | f + 1, p => Nat.beq p 0 || (Nat.blt (p % 4096) 2048 && lowIds f (p / 4096))

/-- Subtract `n` times a sum with the constant number `m`. -/
noncomputable def subE (n m : ℕ) (E : MwordPacked.Sum) : Tree → (Tree → Bool) → Bool :=
  MwordPacked.Sum.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun key a b _ ih t K => cond (Nat.blt key (2 ^ 84)) (cond (lowIds 5 (Nat.div key 16777216))
      (mwpForce (Nat.add key (Nat.mul (2 ^ 84) m)) fun key => mwpForce (Nat.mul n b) fun a' =>
        mwpForce (Nat.mul n a) fun b' => t.ins key a' b' fun t => ih t K) false) false) E

/-- Subtract the sums `(m, E)`, times `n`. -/
noncomputable def subEs (n : ℕ) (Es : List (ℕ × MwordPacked.Sum)) :
    Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t K => K t)
    (fun e _ ih t K => subE n e.1 e.2 t fun t => ih t K) Es

/-- One prefactor: the coefficients `C` of the rows, the sums `E` with the numbers of their
constants, and the common factor `n`. -/
structure Unit where
  /-- The coefficients: for every row, letter of the prefactor and coefficient. -/
  C : List (List (ℕ × ℕ × ℕ))
  /-- The sums. -/
  Es : List (ℕ × MwordPacked.Sum)
  /-- The factor. -/
  n : ℕ

/-- The terms of one prefactor add up to its sums. -/
noncomputable def unitChk (JT GT : WTab) (κ : ℕ → ℕ) (R : List (ℕ × ℕ × List I1B1Term))
    (u : Unit) : Bool :=
  addRows JT GT κ R u.C .nil fun t => subEs u.n u.Es t fun t => (t.toSum .nil).isNil

/-- The letters of the prefactors of a row. -/
def headsOk (R : List (ℕ × ℕ × List I1B1Term)) (H : List (List ℕ)) : Bool :=
  match R, H with
  | [], _ => true
  | ρ :: R, H => (ρ.2.2.all fun c => (expK ρ.1 ρ.2.1 c.2.2.1).all fun e =>
      (H.headD []).any (Nat.beq e.1)) && headsOk R H.tail

end QED.ThreeLoopE.H8

end
