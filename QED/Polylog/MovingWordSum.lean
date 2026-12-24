/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-!
# Formal sums of moving words: computation

A formal sum is a list of terms: an integer polynomial in one auxiliary parameter (its list of
coefficients) times a key. The head of the key is a word in the current variable, its tail a
sorted list of atoms, words whose values do not depend on the current variable.

The file defines the computation only, by structural recursion so that the kernel can run it:
collection in a search tree, products by shuffles, the limit of a word at the base point by
scale splitting, and the fibration of a word in the current variable.
-/

@[expose] public section

namespace QED.Polylog

/-- Key of a term: the word in the current variable followed by the atoms. -/
abbrev MwordKey := List (List ℕ)

/-- Formal sum: keys with integer polynomials as coefficients. -/
abbrev MwordSum := List (MwordKey × List ℤ)

namespace MwordSum

/-- Three-way comparison of words, `0` for equal, `1` for less, `2` for greater. -/
def cmpWord : List ℕ → List ℕ → ℕ
  | [], [] => 0
  | [], _ :: _ => 1
  | _ :: _, [] => 2
  | a :: u, b :: v => bif Nat.beq a b then cmpWord u v else bif Nat.ble a b then 1 else 2

/-- Three-way comparison of keys. -/
def cmpKey : MwordKey → MwordKey → ℕ
  | [], [] => 0
  | [], _ :: _ => 1
  | _ :: _, [] => 2
  | a :: u, b :: v =>
    match cmpWord a b with
    | 0 => cmpKey u v
    | n + 1 => n + 1

/-- Sum of coefficient lists. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Product of coefficient lists. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (q.map (a * ·)) (0 :: polyMul p q)

/-- All coefficients vanish. -/
def polyZero : List ℤ → Bool
  | [] => true
  | a :: p => (match a with | Int.ofNat 0 => true | _ => false) && polyZero p

section Force

variable {α R : Type}

/-! The kernel evaluates lazily. The functions `force x k` equal `k x` and make it evaluate `x`
completely first. -/

/-- Evaluate a natural number. -/
def forceNat (n : ℕ) (k : ℕ → R) : R :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Evaluate an integer. -/
def forceInt (a : ℤ) (k : ℤ → R) : R :=
  match a with
  | .ofNat n => forceNat n fun n => k (.ofNat n)
  | .negSucc n => forceNat n fun n => k (.negSucc n)

/-- Evaluate a list. -/
def forceList (f : α → (α → R) → R) : List α → (List α → R) → R
  | [], k => k []
  | a :: l, k => f a fun a => forceList f l fun l => k (a :: l)

/-- Evaluate a term. -/
def forceTerm (p : MwordKey × List ℤ) (k : MwordKey × List ℤ → R) : R :=
  forceList (forceList forceNat) p.1 fun u => forceList forceInt p.2 fun c => k (u, c)

/-- Evaluate a sum. -/
def forceSum (S : MwordSum) (k : MwordSum → R) : R := forceList forceTerm S k

end Force

/-- Search tree of collected terms. -/
inductive Tree
  | nil
  | node (l : Tree) (k : MwordKey) (c : List ℤ) (r : Tree)

/-- Insert a term, adding coefficients of equal keys, and continue with the result. -/
def Tree.ins {R : Type} (k : MwordKey) (c : List ℤ) : Tree → (Tree → R) → R
  | .nil, K => K (.node .nil k c .nil)
  | .node l k' c' r, K =>
    match cmpKey k k' with
    | 0 => forceList forceInt (polyAdd c c') fun c => K (.node l k' c r)
    | 1 => l.ins k c fun l => K (.node l k' c' r)
    | _ => r.ins k c fun r => K (.node l k' c' r)

/-- Insert all terms of a sum, multiplied by a coefficient. -/
def Tree.addSum (c : List ℤ) : MwordSum → Tree → Tree
  | [], t => t
  | p :: S, t => forceTerm (p.1, polyMul c p.2) fun p => t.ins p.1 p.2 (Tree.addSum c S)

/-- The terms of a tree with nonzero coefficient, in front of a list. -/
def Tree.toSum : Tree → MwordSum → MwordSum
  | .nil, S => S
  | .node l k c r, S =>
    l.toSum (bif polyZero c then r.toSum S else (k, c) :: r.toSum S)

/-- Collected form of a sum. -/
def collect (S : MwordSum) : MwordSum :=
  forceSum ((Tree.addSum [1] S .nil).toSum []) id

/-- The sum `1`. -/
def one : MwordSum := [([[]], [1])]

/-- Insert an atom in a sorted list. -/
def insAtom (a : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [a]
  | b :: l => bif Nat.beq (cmpWord a b) 2 then b :: insAtom a l else a :: b :: l

/-- Product of two terms. -/
def mulTerm (p q : MwordKey × List ℤ) : MwordSum :=
  (HPL.shuffle (p.1.headD []) (q.1.headD [])).map fun w =>
    (w :: p.1.tail.foldr insAtom q.1.tail, polyMul p.2 q.2)

/-- All products of terms of two sums. -/
def mulAll (S T : MwordSum) : MwordSum := S.flatMap fun p => T.flatMap (mulTerm p)

/-- Collected product. -/
def mul (S T : MwordSum) : MwordSum := collect (mulAll S T)

/-- Every coefficient of the difference vanishes. -/
def equal (S T : MwordSum) : Bool :=
  match (Tree.addSum [-1] T (Tree.addSum [1] S .nil)).toSum [] with
  | [] => true
  | _ :: _ => false

/-- Prefix a letter to the word in the current variable, multiplying by an integer. -/
def push (k : ℕ) (m : ℤ) (S : MwordSum) : MwordSum :=
  S.map fun p => ((k :: p.1.headD []) :: p.1.tail, p.2.map (m * ·))

end MwordSum

/-- Tables describing a finite family of moving letters. Letter `0` is the zero letter, in the
moving letters, in the limit letters and in the letters of the current variable. -/
structure MwordTable where
  /-- `(i, j, l)`: the logarithmic derivative of `cᵢ - cⱼ` is the sum over `l` of an integer
  times a kernel. The pair is unordered. -/
  gaps : List (ℕ × ℕ × List (ℕ × ℤ))
  /-- Exponent and limit letter of each moving letter at the base point. -/
  lead : List (ℤ × ℕ)
  /-- The exponents that occur, increasing. -/
  scales : List ℤ
  /-- Values of atoms as sums of other atoms. -/
  atoms : List (List ℕ × MwordSum)

namespace MwordTable

/-- Look up a pair. -/
def findGap (i j : ℕ) : List (ℕ × ℕ × List (ℕ × ℤ)) → Option (List (ℕ × ℤ))
  | [] => none
  | g :: l => bif (Nat.beq g.1 i && Nat.beq g.2.1 j) || (Nat.beq g.1 j && Nat.beq g.2.1 i)
      then some g.2.2 else findGap i j l

/-- Logarithmic derivative of the difference of two letters. -/
def gap (T : MwordTable) (i j : ℕ) : List (ℕ × ℤ) :=
  bif Nat.beq i j then [] else (findGap i j T.gaps).getD []

/-- Every pair of different letters of the word is in the table. -/
def okWord (T : MwordTable) : List ℕ → Bool
  | [] => true
  | a :: w => w.all (fun b => Nat.beq a b || (findGap a b T.gaps).isSome) && okWord T w

/-- Value of an atom from the table. -/
def findAtom (w : List ℕ) : List (List ℕ × MwordSum) → MwordSum
  | [] => [([[], w], [1])]
  | p :: l => bif Nat.beq (MwordSum.cmpWord p.1 w) 0 then p.2 else findAtom w l

/-- The regularized value at infinity of a limit word, as a sum of atoms. -/
def atom (T : MwordTable) (w : List ℕ) : MwordSum :=
  match w with
  | [] => MwordSum.one
  | _ :: _ => bif w.all (Nat.beq 0) then [] else findAtom w T.atoms

/-- Exponent and limit letter of a moving letter. -/
def leadOf (T : MwordTable) (i : ℕ) : ℤ × ℕ := T.lead.getD i (0, 0)

/-- Cut a word over the scales, largest letters first: in the segment of scale `p` a smaller
letter becomes `0`, a letter of scale `p` its limit letter, and a larger letter is not allowed.
`u` is the reversed current segment. -/
def limit (T : MwordTable) : List ℤ → List ℕ → MwordSum
  | [], w => match w with
    | [] => MwordSum.one
    | _ :: _ => []
  | p :: ps, w => go p (limit T ps) [] w
where
  /-- The cuts of one scale. -/
  go (p : ℤ) (next : List ℕ → MwordSum) (u : List ℕ) : List ℕ → MwordSum
    | [] => MwordSum.mul (T.atom u.reverse) (next [])
    | i :: w => MwordSum.mul (T.atom u.reverse) (next (i :: w)) ++
        (bif Nat.beq i 0 then go p next (0 :: u) w else
          bif (T.leadOf i).1 = p then go p next ((T.leadOf i).2 :: u) w else
          bif p < (T.leadOf i).1 then go p next (0 :: u) w else [])

/-- Terms of one deletion: a sum of kernels times the fibration of the shorter word. -/
def gapTerms (m : ℤ) (S : MwordSum) : List (ℕ × ℤ) → MwordSum
  | [] => []
  | k :: l => S.push k.1 (m * k.2) ++ gapTerms m S l

/-- The deletions of one letter, with the previous letter and the prefix reversed. -/
def deletions (T : MwordTable) (F : List ℕ → MwordSum) :
    Option ℕ → List ℕ → List ℕ → MwordSum
  | _, _, [] => []
  | p, u, a :: w =>
    (MwordSum.forceSum (F (u.reverse ++ w)) fun S =>
      (match p with
        | none => []
        | some b => gapTerms 1 S (T.gap b a)) ++ gapTerms (-1) S (T.gap a (w.headD 0))) ++
      deletions T F (some a) (a :: u) w

/-- Fibration of the word in the current variable; the first argument bounds its length. -/
def fib (T : MwordTable) : ℕ → List ℕ → MwordSum
  | 0, _ => MwordSum.one
  | n + 1, w => match w with
    | [] => MwordSum.one
    | _ :: _ => MwordSum.collect (limit T T.scales w ++ deletions T (fib T n) none [] w)

/-- A product: coefficient, words with moving letters, word in the current variable. -/
abbrev Input := List (List ℤ × List (List ℕ) × List ℕ)

/-- Expansion of one product. -/
def expandTerm (T : MwordTable) (q : List ℤ × List (List ℕ) × List ℕ) : MwordSum :=
  q.2.1.foldr (fun w S => MwordSum.mul (fib T w.length w) S) [([q.2.2], q.1)]

/-- Expansion of a sum of products. -/
def expand (T : MwordTable) (F : Input) : MwordSum := MwordSum.collect (F.flatMap (expandTerm T))

/-- Every letter of the input is in the table, and so are all pairs that are needed. -/
def okInput (T : MwordTable) (F : Input) : Bool :=
  F.all fun q => q.2.1.all fun w =>
    w.all (fun i => Nat.blt i T.lead.length) && okWord T (w ++ [0])

/-- Consistency of the table: letter `0` comes first, the scales increase and contain every
exponent, and the values of atoms do not contain the current variable. -/
def ok (T : MwordTable) : Bool :=
  Nat.blt 0 T.lead.length &&
  T.lead.tail.all (fun e => T.scales.any fun p => decide (p = e.1)) &&
  decide (T.scales.Pairwise (· < ·)) &&
  T.atoms.all fun p => p.2.all fun q => match q.1 with
    | [] :: _ => true
    | _ => false

end MwordTable

end QED.Polylog

end
