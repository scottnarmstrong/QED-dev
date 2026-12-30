/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Packed
public import QED.FourLoop.GroupV.Path.FormC.Quotient

/-!
# Insertion and merge certificates

An insertion matches source terms to solved labels, groups the resulting pairs
into dots and compares the partial sums with the proposed row. Permutations
record full lists of occurrences, including repeated terms.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open QED.Algebra.RowCert (Side Pol2 ev py)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour)

noncomputable section

/-- An integral label with a coefficient given by a numerator and denominator. -/
structure Term where
  key : ℕ
  num : Num
  den : Den
  deriving Inhabited

def Term.coeff (A : Bank) (t : Term) : Fn := ratio A t.num.pol t.den

def Term.val (A : Bank) (t : Term) : Fn := t.coeff A * integral t.key

def sumFn {α : Type} (f : α → Fn) (ts : List α) : Fn :=
  fun d z => (ts.map fun t => f t d z).sum

def value (A : Bank) (ts : List Term) : Fn := sumFn (Term.val A) ts

/-- Enumerate the slots `i < v.n` and multiply each denominator by the supplied denominator. -/
def record (c : ℕ → ℕ) (D : Den) (v : StoredValue) : List Term :=
  (List.range v.n).map fun i =>
    let x := columnAndPowers v.x i
    ⟨x % 2 ^ 64, .slot v i, D.times (fromWord c (functionInteger v.x i) (x / 2 ^ 64))⟩

/-- At generic path parameters the integral eventually equals the given term sum. -/
def Known (A : Bank) (k : ℕ) (ts : List Term) : Prop :=
  Gen toFour fun d z => integral k d z = value A ts d z

/-- At generic path parameters the side eventually equals the given term sum. -/
def Origin (A : Bank) (S : Side) (ts : List Term) : Prop :=
  Gen toFour fun d z => sideVal S d z = value A ts d z

/-- Check the number of indices and the sum of their corresponding powers of two. -/
def positions (n : ℕ) (p : List ℕ) : Bool :=
  p.length == n && (p.map (fun i => Nat.shiftLeft 1 i)).sum == Nat.shiftLeft 1 n - 1

/-- Source term, cleared numerator, supplied cofactor and the grid for this link. -/
structure Link where
  src : Term
  out : Num
  gap : Den
  g : Grid

/-- Check an upper numerator after changing to a denominator that divides the source. -/
def Link.up (A : Bank) (K : Den) (a : Link) : Bool :=
  safe a.src.key && a.src.den.good A && K.good A && K.fits a.gap a.src.den &&
    5 + a.src.den.pole ≤ a.g.q &&
    a.g.equal (a.src.num.read a.g) (scale a.g A a.gap (a.out.read a.g))

structure Cell extends Link where
  H : Den

/-- Check a lower coefficient at a depth that also covers the given upper pole order. -/
def Cell.ok (A : Bank) (r : ℕ) (b : Cell) : Bool :=
  safe b.src.key && b.src.den.good A && b.H.good A && b.src.den.fits b.gap b.H &&
    5 + r + b.H.pole ≤ b.g.q &&
    b.g.equal (scale b.g A b.gap (b.src.num.read b.g)) (b.out.read b.g)

structure Pair where
  key : ℕ
  den : Den
  x : Num
  y : Num
  deriving Inhabited

def Pair.pol (p : Pair) : Pol2 := p.x.pol * p.y.pol

def Pair.val (A : Bank) (p : Pair) : Fn := ratio A p.pol p.den * integral p.key

structure Line where
  a : Link
  cells : List Cell

def Line.pairs (K : Den) (l : Line) : List Pair :=
  l.cells.map fun b => ⟨b.src.key, K.times b.H, l.a.out, b.out⟩

structure Line.Valid (A : Bank) (K : Den) (l : Line) : Prop where
  upper : l.a.up A K = true
  lower : ∀ b ∈ l.cells, b.ok A K.pole = true
  known : Known A l.a.src.key (l.cells.map fun b => b.src)

/-- A list of numerator products with a common column and denominator. -/
structure Dot where
  dst : Term
  g : Grid
  xy : List (Num × Num)

def Dot.pairs (u : Dot) : List Pair :=
  u.xy.map fun t => ⟨u.dst.key, u.dst.den, t.1, t.2⟩

def Dot.code (u : Dot) : Code :=
  total u.g (u.xy.map fun t => Code.mul u.g (t.1.read u.g) (t.2.read u.g))

def Dot.ok (A : Bank) (u : Dot) : Bool :=
  safe u.dst.key && u.dst.den.good A && 5 + u.dst.den.pole ≤ u.g.q &&
    u.g.equal u.code (u.dst.num.read u.g)

/-- Certify a dot by direct polynomial divisibility at the required depth. -/
structure Dot.Shared (A : Bank) (u : Dot) : Prop where
  label : safe u.dst.key = true
  good : u.dst.den.good A = true
  depth : 5 + u.dst.den.pole ≤ u.g.q
  identity : py ^ u.g.q ∣ (u.xy.map (fun t => t.1.pol * t.2.pol)).sum - u.dst.num.pol

structure Part where
  K : Den
  lines : List Line
  dots : List Dot

def Part.input (s : Part) := s.lines.map fun t => t.a.src

def Part.output (s : Part) := s.dots.map Dot.dst

/-- Check the source lines, the permutation of all pairs and the dot results. -/
structure Part.Valid (A : Bank) (s : Part) : Prop where
  sources : ∀ l ∈ s.lines, l.Valid A s.K
  cover : (s.lines.flatMap (Line.pairs s.K)).Perm (s.dots.flatMap Dot.pairs)
  tests : ∀ t ∈ s.dots, t.ok A = true ∨ t.Shared A

/-- Two lists for the same column with supplied cofactors for their common denominator. -/
structure Merge where
  key : ℕ
  W : Den
  g : Grid
  lhs : List (Term × Den)
  rhs : List (Term × Den)

def Merge.code (A : Bank) (m : Merge) (xs : List (Term × Den)) : Code :=
  total m.g (xs.map fun x => scale m.g A x.2 (x.1.num.read m.g))

def Merge.links (A : Bank) (m : Merge) (xs : List (Term × Den)) : Bool :=
  xs.all fun x => x.1.key == m.key && x.1.den.good A && x.1.den.fits x.2 m.W

def Merge.ok (A : Bank) (m : Merge) : Bool :=
  safe m.key && m.W.good A && 5 + m.W.pole ≤ m.g.q &&
    m.links A m.lhs && m.links A m.rhs && m.g.equal (m.code A m.lhs) (m.code A m.rhs)

structure Row where
  parts : List Part
  merges : List Merge

/-- Check the origin, parts, both covers and every merge of the row. -/
structure Row.Valid (A : Bank) (S : Side) (target : List Term) (r : Row) : Prop where
  origin : Origin A S (r.parts.flatMap Part.input)
  parts : ∀ s ∈ r.parts, s.Valid A
  inserted : (r.parts.flatMap Part.output).Perm (r.merges.flatMap fun m => m.lhs.map Prod.fst)
  proposed : target.Perm (r.merges.flatMap fun m => m.rhs.map Prod.fst)
  tests : ∀ m ∈ r.merges, m.ok A = true

/-- There is a row witness that checks against the side and the proposed terms. -/
def Certified (A : Bank) (S : Side) (target : List Term) : Prop :=
  ∃ r : Row, r.Valid A S target

end

end QED.FourLoop.GroupV.Path.FormC

end
