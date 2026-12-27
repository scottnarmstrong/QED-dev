/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronLink
public import QED.FourLoop.SetOneD.InnerTerms

/-!
# The check of the subtraction terms with two photons

The Boolean functions `frameOK`, `atomsOK`, `loopsOK` and `numOK` check that term `k` of a table is
a sum of weights times loops; that this suffices is `termForm_of_check` in
`QED.FourLoop.SetOneD.InnerCheckProof`.

All quantities are polynomials in *letters*. A letter is a quotient `N / (D ^ i * U ^ j)` of
polynomials in the nine variables of the table, where `D` is the determinant of the inner loops and
`U` that of the remaining loop. Letter `0` is the rate of the remaining loop, letter `1` the squared
external momentum; the others are block variables divided by `D`, covariances and means.

* In the nine variables: every atom of the table, every covariance and mean of a loop and every
  weight is the given polynomial in the letters.
* In the letters: the numerator of the table is the sum over the loops of the weight times 8 times
  the second derivative of the exponential times the Gaussian means.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron

open Sparse

/-! ### A word with any lines -/

section Word

variable (l : List (Letter 2)) (V : Fin 9 → Sparse)

/-- The matrix of the quadratic form of the loop momenta. -/
def matV (a b : Fin 3) : Sparse :=
  Sparse.total (List.finRange 9) fun i => scale (lineRow l i a * lineRow l i b) [] (V i)

/-- The vector of the linear form of the loop momenta. -/
def vecV (a : Fin 3) : Sparse :=
  Sparse.total (List.finRange 9) fun i => scale (lineExt l i * lineRow l i a) [] (V i)

/-- The adjugate of `matV`. -/
def adjV (a b : Fin 3) : Sparse :=
  let A := matV l V
  match a, b with
  | 0, 0 => cross (A 1 1) (A 2 2) (A 1 2) (A 2 1)
  | 0, 1 => cross (A 0 2) (A 2 1) (A 0 1) (A 2 2)
  | 0, 2 => cross (A 0 1) (A 1 2) (A 0 2) (A 1 1)
  | 1, 0 => cross (A 1 2) (A 2 0) (A 1 0) (A 2 2)
  | 1, 1 => cross (A 0 0) (A 2 2) (A 0 2) (A 2 0)
  | 1, 2 => cross (A 0 2) (A 1 0) (A 0 0) (A 1 2)
  | 2, 0 => cross (A 1 0) (A 2 1) (A 1 1) (A 2 0)
  | 2, 1 => cross (A 0 1) (A 2 0) (A 0 0) (A 2 1)
  | 2, 2 => cross (A 0 0) (A 1 1) (A 0 1) (A 1 0)

/-- The determinant. -/
def detV : Sparse := Sparse.total (List.finRange 3) fun b => mul (matV l V 0 b) (adjV l V b 0)

/-- Twice the covariance of two lines, times the determinant. -/
def covV (i j : Fin 9) : Sparse :=
  Sparse.total (List.finRange 3) fun a => Sparse.total (List.finRange 3) fun b =>
    scale (lineRow l i a * lineRow l j b) [] (adjV l V a b)

/-- The adjugate applied to the linear form. -/
def solV (a : Fin 3) : Sparse :=
  Sparse.total (List.finRange 3) fun b => mul (adjV l V a b) (vecV l V b)

/-- The mean of a line, times the determinant. -/
def meanV (i : Fin 9) : Sparse :=
  scale (lineExt l i) [] (detV l V) ++
    Sparse.total (List.finRange 3) fun a => scale (-lineRow l i a) [] (solV l V a)

/-- The rate, times the determinant. -/
def radV : Sparse :=
  mul (Sparse.total (List.finRange 9) fun i => scale (lineExt l i ^ 2) [] (V i)) (detV l V) ++
    scale (-1) [] (Sparse.total (List.finRange 3) fun a => mul (vecV l V a) (solV l V a))

end Word

/-! ### Polynomials in letters -/

/-- A power of a polynomial. -/
def powS (p : Sparse) : ℕ → Sparse
  | 0 => [(1, [])]
  | n + 1 => mul p (powS p n)

/-- The product of the polynomials `f i` over the entries of a list. -/
def prodS {A : Type} (f : A → Sparse) : List A → Sparse
  | [] => [(1, [])]
  | i :: v => mul (f i) (prodS f v)

/-- All coefficients are positive, and there is at least one. -/
def posS (p : Sparse) : Bool := !p.isEmpty && p.all fun m => decide (0 < m.1)

/-- A letter: a polynomial in the nine variables and the powers of the two determinants in the
denominator. -/
structure LetterOf where
  num : Sparse
  inn : ℕ
  out : ℕ

/-- The data of a loop with its weight: the word, the lines as sums of lines of the table, the
photon, the covariances and means as polynomials in the letters, the weight times `D ^ 2` as a
polynomial in the letters, and the weight times `D ^ (deg + 2)` as a polynomial in the nine
variables. -/
structure LoopData where
  word : List (Letter 2)
  table : Pairs
  lines : List (List ℕ)
  light : List ℕ
  cov : List (List Sparse)
  mean : List Sparse
  weight : Sparse
  deg : ℕ
  full : Sparse

namespace LoopData

variable (P : LoopData)

/-- The sum of lines that is the line `i`. -/
def lineSum (i : ℕ) : Sparse := (P.lines.getD i []).map fun v => (1, [v])

/-- The parameter of the photon `i`; `1` if it does not occur. -/
def lightVar (i : ℕ) : Sparse := match P.light[i]? with
  | some v => [(1, [v])]
  | none => [(1, [])]

/-- The parameters of the nine lines. -/
def var : Fin 9 → Sparse := ![P.lineSum 0, P.lineSum 1, P.lineSum 2, P.lineSum 3, P.lineSum 4,
  P.lineSum 5, P.lightVar 0, P.lightVar 1, []]

/-- The covariance of two lines in the letters. -/
def covAt (i j : Fin 9) : Sparse := (P.cov.getD i []).getD j []

/-- The mean of a line in the letters. -/
def meanAt (i : Fin 9) : Sparse := P.mean.getD i []

end LoopData

/-- The data of a subtraction term: the determinants of the inner loops and of the remaining loop,
the letters, the atoms of the table in the letters, the atom for the external momentum, the
parameters of the inner photons, and the loops. -/
structure TermData where
  inn : Sparse
  out : Sparse
  letters : List LetterOf
  atoms : List (Option Sparse)
  y : ℕ
  energy : Sparse
  loops : List LoopData

namespace TermData

variable (S : Data) (k : ℕ) (C : TermData)

/-- A letter. -/
def letter (i : ℕ) : LetterOf := C.letters.getD i ⟨[], 0, 0⟩

/-- A monomial in the letters times `inn ^ i * out ^ j`, if this is a polynomial. -/
def clearMono : List ℕ → ℕ → ℕ → Option Sparse
  | [], i, j => some (mul (powS C.inn i) (powS C.out j))
  | a :: v, i, j => if (C.letter a).inn ≤ i ∧ (C.letter a).out ≤ j then
      (clearMono v (i - (C.letter a).inn) (j - (C.letter a).out)).map (mul (C.letter a).num)
    else none

/-- A polynomial in the letters times `inn ^ i * out ^ j`, if this is a polynomial. -/
def clear (i j : ℕ) : Sparse → Option Sparse
  | [] => some []
  | m :: p => match C.clearMono m.2 i j, clear i j p with
    | some a, some b => some (scale m.1 [] a ++ b)
    | _, _ => none

/-- The polynomial `g` in the letters, times `inn ^ i * out ^ j` and `q`, is `p`. -/
def isClear (g : Sparse) (i j : ℕ) (q p : Sparse) : Bool := match C.clear i j g with
  | some h => Sparse.same (mul h q) p
  | none => false

/-- The atom `a` in the letters. -/
def atomOK (a : ℕ) (g : Sparse) : Bool :=
  let P := ofPoly (S.p (S.at a).2)
  posS P && (C.isClear g 1 1 P (mul (ofPoly (S.at a).1) (mul C.inn C.out)) ||
    C.isClear g 2 1 P (mul (ofPoly (S.at a).1) (mul (powS C.inn 2) C.out)))

/-- All atoms of the numerator are known. -/
def atomsOK : Bool :=
  ((List.range C.atoms.length).all fun a => match C.atoms.getD a none with
    | some g => C.atomOK S a g
    | none => true) &&
  (S.tm k).num.all fun m => m.2.all fun p =>
    (p.1 == C.y && p.2 % 2 == 0) || (C.atoms.getD p.1 none).isSome

/-- A loop: its determinant, its rate, its covariances and means, and its weight. -/
def loopOK (P : LoopData) : Bool :=
  let m := P.lines.length
  Sparse.same (detV P.word P.var) C.out && Sparse.same (radV P.word P.var) (C.letter 0).num &&
    ((List.finRange 9).all fun i => !decide ((i : ℕ) < m) ||
      (C.isClear (P.meanAt i) 0 1 [(1, [])] (meanV P.word P.var i) &&
        (List.finRange 9).all fun j => !decide ((j : ℕ) < m) ||
          C.isClear (P.covAt i j) 0 1 [(1, [])] (covV P.word P.var i j))) &&
    C.isClear P.weight P.deg 0 [(1, [])] P.full &&
    P.table.all fun r => decide (r.2.length ≤ 3) &&
      r.2.all fun p => decide ((p.1 : ℕ) < m ∧ (p.2 : ℕ) < m)

/-- All loops. -/
def loopsOK : Bool := C.loops.all C.loopOK

/-- The determinants, the exponent and the first two letters. -/
def frameOK : Bool :=
  decide (S.nu = [1, 1, 1, 1, 1, 1, 1, 1, 1]) && posS C.inn && posS C.out &&
    Sparse.same (ofPoly (S.p (S.tm k).u)) (mul C.inn C.out) &&
    decide ((C.letter 0).inn = 0 ∧ (C.letter 0).out = 1 ∧ (C.letter 1).inn = 0 ∧
      (C.letter 1).out = 0) && Sparse.same (C.letter 1).num [(1, [8, 8])] &&
    Sparse.same (ofPoly (S.at C.y).1) [(1, [8])] &&
    Sparse.same (ofPoly (S.p (S.at C.y).2)) [(1, [])] &&
    match (S.tm k).ex with
    | [(a, b), (c, d)] =>
      (C.loops.all fun P => Sparse.same (ofPoly (S.p a))
        (C.energy ++ Sparse.total (List.range P.lines.length) P.lineSum)) &&
        Sparse.same (ofPoly (S.p b)) [(1, [])] &&
        Sparse.same (mul (ofPoly (S.p c)) C.out)
          (mul (scale 1 [8, 8] (C.letter 0).num) (ofPoly (S.p d))) &&
        posS (ofPoly (S.p d))
    | _ => false

/-- A power of an atom in the letters; only even powers of the external momentum occur. -/
def atomPow (p : ℕ × ℕ) : Sparse :=
  if p.1 = C.y ∧ p.2 % 2 = 0 then [(1, List.replicate (p.2 / 2) 1)]
  else powS ((C.atoms.getD p.1 none).getD []) p.2

/-- The second derivative of `expCurve` without the exponential, for the variables `r` of the rate
and `z`. -/
def secondAt (r z : ℕ) (q : Sparse × Sparse × Sparse × Sparse) : Sparse :=
  scale 1 [r, r] q.1 ++ (scale 1 [r, r, z] q.2.1 ++ scale (-2) [r] q.2.1) ++
    (scale 1 [r, r, z, z] q.2.2.1 ++ (scale (-4) [r, z] q.2.2.1 ++ scale 2 [] q.2.2.1)) ++
    (scale 1 [r, r, z, z, z] q.2.2.2 ++ (scale (-6) [r, z, z] q.2.2.2 ++ scale 6 [z] q.2.2.2))

/-- The value of a loop with its weight in the letters. -/
def loopSum (P : LoopData) : Sparse := mul P.weight (Sparse.total P.table fun r =>
  scale r.1 [] (secondAt 0 1 (coeffS P.covAt P.meanAt r.2)))

/-- A monomial of the numerator of the table in the letters. -/
def numMono (m : List ℤ × List (ℕ × ℕ)) : Sparse := scale (atFour m.1) [] (prodS C.atomPow m.2)

/-- The numerator. -/
def numOK : Bool :=
  Sparse.sameTotal (S.tm k).num C.numMono (Sparse.total C.loops loopSum)

end TermData

end QED.FourLoop.QuenchedLoop.Electron
end
