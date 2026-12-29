/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.ReadingTerms

/-!
# The terms of the six sets as a list

The renormalized moment is evaluated once and for all as a finite list. All 24 names of the photons
are free, so a term is written with the letters 0, 1, 2, ... in the order of their first occurrence
through its factors. A series is a list of terms for each number of photons; in a product the
letters of the second factor are moved up. The side of each letter (crossing, before or behind the
external vertex) is recorded, and the sets are told apart at the end by counting the sides.

`termsOfSet s` is the list of the set `s`.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- An integer, the sides of the letters 0, 1, 2, ..., and factors. -/
abbrev SidedTerm := ℤ × List Side × List ReadingFactor

/-- The terms with 0, 1, 2, 3 and 4 photons. -/
abbrev TermSeries := List (List SidedTerm)

/-- The series with the terms `f n` for `n` photons. -/
def TermSeries.ofSizes (f : ℕ → List SidedTerm) : TermSeries := [f 0, f 1, f 2, f 3, f 4]

/-- The pairs of numbers with the sum `n ≤ 4`. -/
def sizePairs (n : ℕ) : List (ℕ × ℕ) :=
  [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (1, 1), (2, 0)], [(0, 3), (1, 2), (2, 1), (3, 0)],
    [(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)]].getD n []

/-- Products of terms: the first factor has `i` photons, so the letters of the second one move up by
`i`. -/
def joinTerms (i : ℕ) (a b : List SidedTerm) : List SidedTerm := a.flatMap fun x => b.map fun y =>
  (x.1 * y.1, x.2.1 ++ y.2.1, x.2.2 ++ y.2.2.map (ReadingFactor.rename fun l => Fin.ofNat 4 (l.val +
      i)))

/-- The product of two series. -/
def TermSeries.mul (a b : TermSeries) : TermSeries := TermSeries.ofSizes fun n =>
    (sizePairs n).flatMap fun (i, j) =>
  match a.getD i [] with
  | [] => []
  | y :: l => match b.getD j [] with
    | [] => []
    | z :: m => joinTerms i (y :: l) (z :: m)

/-- The series 1. -/
def TermSeries.one : TermSeries := TermSeries.ofSizes fun n => if n = 0 then [(1, [], [])] else []

/-- The sum of a list of series. -/
def TermSeries.sum (l : List TermSeries) : TermSeries := TermSeries.ofSizes fun n =>
    l.flatMap fun a => a.getD n []

/-- The negative of a series. -/
def TermSeries.neg (a : TermSeries) : TermSeries := TermSeries.ofSizes fun n =>
    (a.getD n []).map fun x => (-x.1, x.2)

/-- Powers of a series without terms of size 0. -/
def TermSeries.pow (a : TermSeries) : ℕ → TermSeries
  | 0 => TermSeries.one
  | m + 1 => let b := TermSeries.mul a (TermSeries.pow a m); TermSeries.ofSizes fun n => if n < m +
      1 then [] else b.getD n []

/-- The powers with the exponents 0 to 4. -/
def TermSeries.powers (a : TermSeries) : List TermSeries := (List.range 5).map (TermSeries.pow a)

/-- `1 / (1 + c)` for a series `c` without terms of size 0. -/
def TermSeries.invOneAdd (c : TermSeries) : TermSeries :=
    TermSeries.sum (TermSeries.powers (TermSeries.neg c))

/-- The series `p` at the mass shift `m`. -/
def TermSeries.subst (p : ℕ → TermSeries) (m : TermSeries) : TermSeries :=
    TermSeries.sum ((List.range 5).map fun k => TermSeries.mul (p k) (TermSeries.pow m k))

/-- The iteration that solves `m = -p(m)`. -/
def TermSeries.massSolution (p : ℕ → TermSeries) : ℕ → TermSeries
  | 0 => TermSeries.ofSizes fun _ => []
  | n + 1 => TermSeries.neg (TermSeries.subst p (TermSeries.massSolution p n))

/-- Continue an irreducible word: `n` letters are missing, `o` are the open photons, `k` is the next
new letter, `N` is the number of photons. -/
def extendWord (N : ℕ) : ℕ → List Photon → List Photon → ℕ → List (List Photon)
  | 0, w, o, k => if o.isEmpty && k == N then [w] else []
  | n + 1, w, o, k => (if h : k < 4 then
      if k < N then extendWord N n (w ++ [⟨k, h⟩]) (o ++ [⟨k, h⟩]) (k + 1) else [] else []) ++
      o.flatMap fun i => if o.length = 1 && n ≠ 0 then [] else extendWord N n (w ++
          [i]) (o.erase i) k

/-- The irreducible words with `N` photons, letters in the order of first occurrence. -/
def wordList (N : ℕ) : List (List Photon) := if N = 0 then [] else extendWord N (2 * N) [] [] 0

/-- The words with a place of the external vertex. -/
def wordPlaces (N : ℕ) : List (List Photon × ℕ) :=
  (wordList N).flatMap fun w => (List.range (2 * N - 1)).map fun p => (w, p + 1)

/-- The self-energy with `j` mass insertions. -/
def TermSeries.selfEnergy (a : Side) (j : ℕ) : TermSeries :=
  TermSeries.ofSizes fun n => (wordList n).map fun w => (1, List.replicate n a, [.mass w j])

/-- The vertex with `j` and `k` mass insertions before and behind the external vertex. -/
def TermSeries.vertex (mag : Bool) (j k : ℕ) : TermSeries := TermSeries.ofSizes fun n =>
    (wordPlaces n).map fun x =>
  (1, ((List.finRange 4).take n).map (sidesAt x.1 x.2), [.vertex mag x.1 x.2 j k])

/-- The vertex with the mass shifts, without the constant 1 of the charge. -/
def TermSeries.vertexSeries (mag : Bool) : TermSeries :=
  let a := TermSeries.powers (TermSeries.massSolution (TermSeries.selfEnergy Side.before) 4)
  let b := TermSeries.powers (TermSeries.massSolution (TermSeries.selfEnergy Side.after) 4)
  TermSeries.sum ((List.range 5).flatMap fun j => (List.range 5).map fun k =>
    TermSeries.mul (TermSeries.vertex mag j k) (TermSeries.mul (a.getD j []) (b.getD k [])))

/-- **All terms with four photons.** -/
def fourthOrderTerms : List SidedTerm :=
    (TermSeries.mul (TermSeries.vertexSeries true) (TermSeries.invOneAdd (TermSeries.vertexSeries
        false))).getD 4 []

/-- The digit of a side in base 8. -/
def sideWeight : Side → ℕ
  | 0 => 1
  | 1 => 8
  | 2 => 64

/-- The test for the set, by the numbers of photons on each side. -/
def isInSetB (s : SetIndex) (c : List Side) : Bool :=
  let x := (c.map sideWeight).foldr Nat.add 0
  let y := (![(25, 193), (18, 130), (81, 137), (74, 74), (11, 67), (4, 4)] : Fin 6 → ℕ × ℕ) s
  Nat.beq x y.1 || Nat.beq x y.2

/-- The terms of the set `s` with integer coefficients. -/
def integerTerms (s : SetIndex) : List (ℤ × List ReadingFactor) :=
  (fourthOrderTerms.filter fun x => isInSetB s x.2.1).map fun x => (x.1, x.2.2)

/-- **The terms of the set `s`.** -/
def termsOfSet (s : SetIndex) : List ReadingTerm := (integerTerms s).map fun x => ((x.1 : ℚ), x.2)

/-- The letter `i < n` is the photon `β i`. -/
def extendNames {n : ℕ} (β : Fin n ↪ Photon) : Photon → Photon := fun i => if h :
    i.val < n then β ⟨i.val, h⟩ else 0

/-- The value of a term with the names `f` of its letters. -/
def SidedTerm.val (W : WordValues) (d : ℝ) (t : Times) (f : Photon → Photon) (x : SidedTerm) : ℂ :=
  (x.1 : ℂ) * (x.2.2.map fun q => (q.rename f).val W d t).prod

/-- The sum over all names in `T` that agree with the sides `c`. -/
def sumOverNames (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (T : Finset Photon) (l :
    List SidedTerm) : ℂ :=
  ∑ β : Fin T.card ↪ Photon, if Finset.univ.map β = T then
    (l.map fun x => if (List.finRange T.card).map (fun i => c (β i)) = x.2.1
      then x.val W d t (extendNames β) else 0).sum else 0

/-- **The list `a` represents the series `b`**: terms of size `n` have `n` sides and letters below
`n`, and summed over the names they are the coefficients of `b`. -/
structure Represents (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : TermSeries) (b :
    Series) : Prop where
  size : ∀ n, ∀ x ∈ a.getD n [], x.2.1.length = n ∧ ∀ q ∈ x.2.2, ∀ i ∈ q.word, i.val < n
  sum : ∀ T : Finset Photon, sumOverNames W d t c T (a.getD T.card []) = b T

end

end QED.FourLoop.GroupV.Word

end
