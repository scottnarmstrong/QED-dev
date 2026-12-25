/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblStartPoly

/-!
# Contraction of chiral trace words, evaluated by the kernel

In the Weyl representation a Euclidean gamma matrix is off-diagonal with the `2 × 2` blocks `e μ`
and `adj (e μ)`. The Fierz identities `∑ μ, e μ ⊗ adj (e μ)` and `∑ μ, e μ ⊗ e μ` remove a repeated
index from a product of traces and only reconnect the words.

A letter is `2 * id + flag`; flag `1` is the adjugate. The ids `0, …, 6` are summation indices
(`a 0, a 1, a 2, u, ρ, ν, τ`), `7, 8` the two electron lines and `9, 10, 11` the three loop lines.
-/

@[expose] public section

namespace QED.TotalProof.Lbl.Tr

open QED.ChainProof.SetDModel
open QED.Algebra.IBPCert (intIsZero)

/-- A word of letters. -/
abbrev Word := List ℕ

/-- The other flag. -/
def flip (l : ℕ) : ℕ := bif Nat.beq (Nat.mod l 2) 0 then Nat.succ l else Nat.pred l

/-- The adjugate of a word in front of another word. -/
def adjOnto : Word → Word → Word
  | [], v => v
  | l :: w, v => adjOnto w (flip l :: v)

/-- Split a word at the first letter with the id `i`. -/
def findL (i : ℕ) : Word → Option (Word × ℕ × Word)
  | [] => none
  | l :: w => bif Nat.beq (Nat.div l 2) i then some ([], l, w) else
    match findL i w with
    | none => none
    | some (x, f, y) => some (l :: x, f, y)

/-- Open the first word which contains the id `i`. -/
def findWs (i : ℕ) : List Word → Option (Word × ℕ × List Word)
  | [] => none
  | w :: ws => match findL i w with
    | some (x, f, y) => some (y ++ x, f, ws)
    | none => match findWs i ws with
      | none => none
      | some (r, f, vs) => some (r, f, w :: vs)

/-- The id `i` does not occur. -/
def freeW (i : ℕ) : Word → Bool
  | [] => true
  | l :: w => bif Nat.beq (Nat.div l 2) i then false else freeW i w

/-- The id `i` does not occur in a list of words. -/
def freeWs (i : ℕ) : List Word → Bool
  | [] => true
  | w :: ws => freeW i w && freeWs i ws

/-- Remove the summation index `i` from a product of traces. -/
def contract (i : ℕ) (c : ℤ) (ws : List Word) : Option (ℤ × List Word) :=
  match findWs i ws with
  | none => none
  | some (r, f, vs) => match findL i r with
    | some (x, f', y) =>
      bif freeW i x && (freeW i y && freeWs i vs) then
        bif Nat.beq f f' then some (Int.mul 2 c, adjOnto x y :: vs)
        else some (Int.mul (-2) c, x :: y :: vs)
      else none
    | none => match findWs i vs with
      | none => none
      | some (r', f', us) =>
        bif freeW i r && (freeW i r' && freeWs i us) then
          some (Int.mul (-2) c, (bif Nat.beq f f' then adjOnto r r' else r ++ r') :: us)
        else none

/-- Remove several summation indices. -/
def contracts : List ℕ → ℤ → List Word → Option (ℤ × List Word)
  | [], c, ws => some (c, ws)
  | i :: is, c, ws => match contract i c ws with
    | none => none
    | some (c', vs) => contracts is c' vs

/-! ### Collecting equal products -/

/-- A sum of products of traces. -/
abbrev TSum := List (List Word × ℤ)

/-- Comparison of words: `0` for less, `1` for equal, `2` for greater. -/
def cmpW : Word → Word → ℕ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | a :: v, b :: w => bif Nat.blt a b then 0 else bif Nat.beq a b then cmpW v w else 2

/-- Comparison of lists of words. -/
def cmpWs : List Word → List Word → ℕ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | a :: v, b :: w => match cmpW a b with
    | 1 => cmpWs v w
    | n => n

/-- Merge two sorted sums, with fuel. -/
def tMerge : ℕ → TSum → TSum → TSum
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, a :: p, [] => a :: p
  | n + 1, a :: p, b :: q => match cmpWs a.1 b.1 with
    | 0 => a :: tMerge n p (b :: q)
    | 1 => bif intIsZero (Int.add a.2 b.2) then tMerge n p q
      else (a.1, Int.add a.2 b.2) :: tMerge n p q
    | _ => b :: tMerge n (a :: p) q

/-- Add neighbours. -/
def tPairs : List TSum → List TSum
  | p :: q :: l => tMerge 100000 p q :: tPairs l
  | l => l

/-- Balanced sum, with fuel. -/
def tSum : ℕ → List TSum → TSum
  | 0, l => l.foldr (tMerge 100000) []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, p :: q :: l => tSum n (tPairs (p :: q :: l))

/-- The smallest of a word and its next rotations. -/
def rotMin : ℕ → Word → Word → Word
  | 0, _, b => b
  | _ + 1, [], b => b
  | n + 1, l :: w, b =>
    let v := w ++ [l]
    rotMin n v (match cmpW v b with | 0 => v | _ => b)

/-- A normal form of a word up to rotation and adjugate. -/
def canonW (w : Word) : Word :=
  let v := adjOnto w []
  rotMin w.length v (rotMin w.length w w)

/-- Insert a word in a sorted list. -/
def insW (w : Word) : List Word → List Word
  | [] => [w]
  | v :: ws => match cmpW w v with
    | 2 => v :: insW w ws
    | _ => w :: v :: ws

/-- Normal form of a product; the empty word has trace two. -/
def canonWs : List Word → ℤ × List Word
  | [] => (1, [])
  | [] :: ws => let r := canonWs ws; (Int.mul 2 r.1, r.2)
  | w :: ws => let r := canonWs ws; (r.1, insW (canonW w) r.2)

/-! ### From `4 × 4` words to chiral words -/

/-- A factor: a gamma matrix with a summation index, or a propagator `M ^ p + s • (line)`. -/
inductive Fac
  | idx (i : ℕ)
  | prop (p : ℕ) (s : ℤ) (id : ℕ)

/-- A chiral path: end flag, coefficient, mass power, word. -/
abbrev Path := ℕ × ℤ × ℕ × Word

/-- All chiral paths through a list of factors. -/
def paths : List Fac → ℕ → List Path
  | [], f => [(f, 1, 0, [])]
  | .idx i :: l, f => (paths l (Nat.sub 1 f)).map fun t =>
      (t.1, t.2.1, t.2.2.1, Nat.add (Nat.mul 2 i) f :: t.2.2.2)
  | .prop p s i :: l, f =>
    ((paths l f).map fun t => (t.1, t.2.1, Nat.add p t.2.2.1, t.2.2.2)) ++
      (paths l (Nat.sub 1 f)).map fun t =>
        (t.1, Int.mul s t.2.1, t.2.2.1, Nat.add (Nat.mul 2 i) f :: t.2.2.2)

/-- The closed paths. -/
def closed (l : List Fac) : List Path :=
  ((paths l 0).filter fun t => Nat.beq t.1 0) ++ (paths l 1).filter fun t => Nat.beq t.1 1

/-- All values of a list of optional values. -/
def allO {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: l => match allO l with
    | none => none
    | some r => some (a :: r)

/-- One term with its words in normal form. -/
def term : Option (ℤ × List Word) → Option TSum
  | none => none
  | some (c, ws) => let r := canonWs ws; some [(r.2, Int.mul c r.1)]

/-- The sum of optional terms. -/
def gather (l : List (Option TSum)) : Option TSum :=
  match allO l with
  | none => none
  | some r => some (tSum 40 r)

/-- The loop words of one contraction pattern, with the indices `is` removed. -/
def loopTerms (is : List ℕ) (l : List Fac) : List (Option TSum) :=
  (closed l).map fun t => term (contracts is t.2.1 [t.2.2.2])

/-! ### Loop words -/

/-- Ids of the vertices for the order `σ` and the slot `j`. -/
def vertIds (σ j : ℕ) : List ℕ :=
  let h := 3 :: ([[2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1], [1, 0, 2], [0, 1, 2]].getD σ [])
  h.take (j + 1) ++ 4 :: h.drop (j + 1)

/-- The loop lines of the word. -/
def lineIds (σ j : ℕ) : List ℕ :=
  let h := [[0, 2, 1, 0], [1, 2, 0, 1], [2, 0, 1, 2], [1, 0, 2, 1], [2, 1, 0, 2],
    [0, 1, 2, 0]].getD σ []
  h.take (j + 1) ++ h.drop j

/-- The factors of a word whose lines at the places in `P` are replaced by gamma matrices. -/
def facs (P : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ → List Fac
  | n, h :: hs, q :: qs => .idx h ::
      (match P.lookup n with
        | some i => .idx i
        | none => .prop 0 (-1) (9 + q)) :: facs P (n + 1) hs qs
  | _, _, _ => []

/-- The contraction patterns of the three degrees. -/
def patterns : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | 1 => [[(0, 5), (1, 5)], [(0, 5), (2, 5)], [(0, 5), (3, 5)], [(0, 5), (4, 5)], [(1, 5), (2, 5)],
      [(1, 5), (3, 5)], [(1, 5), (4, 5)], [(2, 5), (3, 5)], [(2, 5), (4, 5)], [(3, 5), (4, 5)]]
  | _ => (List.range 5).flatMap fun k => match (List.range 5).filter (· != k) with
      | [a, b, c, d] => [[(a, 5), (b, 5), (c, 6), (d, 6)], [(a, 5), (c, 5), (b, 6), (d, 6)],
          [(a, 5), (d, 5), (b, 6), (c, 6)]]
      | _ => []

/-- The loop for the order `σ`, the slot `j` and the degree `2 * n`. -/
def loopSum (σ j n : ℕ) : Option TSum :=
  gather ((patterns n).flatMap fun P =>
    loopTerms ([[], [5], [5, 6]].getD n []) (facs P 0 (vertIds σ j) (lineIds σ j)))

/-! ### The electron line -/

/-- Remove the only letter with the id `i`. -/
def delWs (i : ℕ) (ws : List Word) : Option (List Word) :=
  match findWs i ws with
  | none => none
  | some (r, _, vs) => bif freeW i r && freeWs i vs then some (r :: vs) else none

/-- Contraction with the unit vector of the axis: the letter with id `i` is deleted. -/
def del (i : ℕ) (l : TSum) : Option TSum :=
  gather (l.map fun t => match delWs i t.1 with
    | none => none
    | some ws => term (some (Int.mul (-2) t.2, ws)))

/-- The trace over the indices `u` and `ρ`. -/
def dlt (l : TSum) : Option TSum :=
  gather (l.map fun t => term (contracts [4] t.2 (t.1.map fun w => w.map fun k =>
    bif Nat.beq (Nat.div k 2) 3 then Nat.add k 2 else k)))

/-- Contraction with a word. -/
def pair (is : List ℕ) (c : ℤ) (w : Word) (l : TSum) : List (Option TSum) :=
  l.map fun t => term (contracts is (Int.mul c t.2) (w :: t.1))

/-- The part with two photon momenta of the electron line, twice for one flag. -/
def part₀ (l d : TSum) : Option TSum :=
  gather (pair [0, 1, 2, 3, 4] 4 [0, 15, 2, 17, 4, 8, 7] l ++
    (pair [0, 1, 2, 3, 4] 4 [0, 15, 2, 17, 4, 9, 6] l ++ pair [0, 1, 2] 8 [0, 15, 2, 17, 4] d))

/-- The part with one photon momentum and one power of the mass, twice for one flag. The arguments
are the loop without the index `a 0`, without `a 2`, and the same after the trace over `u, ρ`. -/
def part₁ (la lc da dc : TSum) : Option TSum :=
  gather (pair [1, 2, 3, 4] 4 [2, 17, 4, 8, 7] la ++ (pair [1, 2, 3, 4] 4 [2, 17, 4, 9, 6] la ++
    (pair [0, 1, 3, 4] 4 [0, 15, 2, 8, 7] lc ++ (pair [0, 1, 3, 4] 4 [0, 15, 2, 9, 6] lc ++
    (pair [1, 2] 8 [2, 17, 4] da ++ pair [0, 1] 8 [0, 15, 2] dc)))))

/-- Both parts. -/
def parts (l : TSum) : Option (TSum × TSum) :=
  match dlt l with
  | none => none
  | some d => match part₀ l d with
    | none => none
    | some p => match del 0 l, del 2 l, del 0 d, del 2 d with
      | some la, some lc, some da, some dc => match part₁ la lc da dc with
        | none => none
        | some q => some (p, q)
      | _, _, _, _ => none

/-! ### Evaluation of the traces -/

/-- The scalar products of the letters `K₁ = V₁ - V₀`, `K₃ = V₂ - V₀`, `V₀, V₁, V₂` and the axis `N`.
The packed variables are `N · V₀, N · V₁, N · V₂`, then `V₀²`, `V₀ · V₁`, `V₀ · V₂`, `V₁²`,
`V₁ · V₂`, `V₂²`. -/
def dots : List (List DomPoly) := [
    [[(32768, 1), (1048576, -2), (1073741824, 1)], [(32768, 1), (1048576, -1), (33554432, -1),
      (34359738368, 1)], [(32768, -1), (1048576, 1)], [(1048576, -1), (1073741824, 1)],
      [(33554432, -1), (34359738368, 1)], [(1, -1), (32, 1)]],
    [[(32768, 1), (1048576, -1), (33554432, -1), (34359738368, 1)], [(32768, 1), (33554432, -2),
      (1099511627776, 1)], [(32768, -1), (33554432, 1)], [(1048576, -1), (34359738368, 1)],
      [(33554432, -1), (1099511627776, 1)], [(1, -1), (1024, 1)]],
    [[(32768, -1), (1048576, 1)], [(32768, -1), (33554432, 1)], [(32768, 1)], [(1048576, 1)],
      [(33554432, 1)], [(1, 1)]],
    [[(1048576, -1), (1073741824, 1)], [(1048576, -1), (34359738368, 1)], [(1048576, 1)],
      [(1073741824, 1)], [(34359738368, 1)], [(32, 1)]],
    [[(33554432, -1), (34359738368, 1)], [(33554432, -1), (1099511627776, 1)], [(33554432, 1)],
      [(34359738368, 1)], [(1099511627776, 1)], [(1024, 1)]],
    [[(1, -1), (32, 1)], [(1, -1), (1024, 1)], [(1, 1)], [(32, 1)], [(1024, 1)], [(0, -1)]]]

/-- The scalar product of two letters. -/
def dotL (a b : ℕ) : DomPoly := (dots.getD (Nat.sub a 7) []).getD (Nat.sub b 7) []

/-- Insert the axis so that the flags alternate, starting with the flag `f`. -/
def alt : Word → ℕ → Word
  | [], f => bif Nat.beq f 0 then [] else [12]
  | l :: w, f => bif Nat.beq (Nat.mod l 2) f then Nat.div l 2 :: alt w (Nat.sub 1 f)
    else 12 :: Nat.div l 2 :: alt w f

/-- All ways to take one letter out of a word, with alternating signs. -/
def picks : ℤ → Word → Word → List (ℤ × ℕ × Word)
  | _, _, [] => []
  | s, p, l :: w => (s, l, p ++ w) :: picks (Int.neg s) (p ++ [l]) w

/-- The trace of an alternating word, with fuel. -/
def pf : ℕ → Word → Option DomPoly
  | _, [] => some [(0, 2)]
  | 0, _ :: _ => none
  | n + 1, a :: w =>
    match allO ((picks (-1) [] w).map fun t => match pf n t.2.2 with
      | none => none
      | some q => domMulO (domShift (0, t.1) (dotL a t.2.1)) q) with
    | none => none
    | some r => some (domSum 40 r)

/-- Only letters of vectors occur. -/
def okW : Word → Bool
  | [] => true
  | l :: w => Nat.ble 14 l && (Nat.ble l 23 && okW w)

/-- The product of the traces of the words with a polynomial. -/
def pfs : List Word → DomPoly → Option DomPoly
  | [], p => some p
  | w :: ws, p => bif okW w then
      match pf 6 (alt w 0), pfs ws p with
      | some q, some r => domMulO q r
      | _, _ => none
    else none

/-- The value of a sum of products of traces. -/
def value (l : TSum) : Option DomPoly :=
  match allO (l.map fun t => pfs t.1 [(0, t.2)]) with
  | none => none
  | some r => some (domSum 40 r)

/-- The two parts of the contraction for the order `σ`, the slot `j` and the degree `2 * n`. -/
def slot (σ j n : ℕ) : Option (DomPoly × DomPoly) :=
  match loopSum σ j n with
  | none => none
  | some l => match parts l with
    | none => none
    | some (p, q) => match value p, value q with
      | some F, some G => some (F, G)
      | _, _ => none

end QED.TotalProof.Lbl.Tr

end
