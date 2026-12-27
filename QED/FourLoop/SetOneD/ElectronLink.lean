/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronPieces
public import QED.FourLoop.SetOneD.SparsePoly

/-!
# The check that a word is term 0 of a table

The four Boolean functions `expOK`, `meanOK`, `covOK` and `numOK` check that term 0 of the table `S`
is the word `l`, `LinkA S l`; that this suffices is `linkA_of_check` in
`QED.FourLoop.SetOneD.ElectronLinkProof`. There are two kinds of identities.

* In the nine variables of the table: the determinant, the covariances, the means and the rate of
  the word are the quotients `N / P` ("atoms") of the table that are named in `D`, up to sign.
* In the atoms as variables: 8 times the second derivative of the exponential times the Gaussian
  means of the trace table is the numerator of term 0, at `d = 4`.

Both are identities of polynomials with integer coefficients, checked by `Sparse.same`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron

/-! ### The word as polynomials in the nine variables -/

section Symbolic

open Sparse

/-- The parameter of a line as a variable of the table; `0` for the line `8`. -/
def lineVar : Fin 9 → Sparse :=
  ![[(1, [2])], [(1, [3])], [(1, [4])], [(1, [5])], [(1, [6])], [(1, [7])], [(1, [0])], [(1, [1])],
    []]

variable (l : List (Letter 2))

/-- The matrix of the quadratic form of the loop momenta. -/
def matS (a b : Fin 3) : Sparse :=
  total (List.finRange 9) fun i => scale (lineRow l i a * lineRow l i b) [] (lineVar i)

/-- The vector of the linear form of the loop momenta. -/
def vecS (a : Fin 3) : Sparse :=
  total (List.finRange 9) fun i => scale (lineExt l i * lineRow l i a) [] (lineVar i)

/-- The difference of two products. -/
def cross (a b c d : Sparse) : Sparse := mul a b ++ scale (-1) [] (mul c d)

/-- The adjugate of `matS`. -/
def adjS (a b : Fin 3) : Sparse :=
  let A := matS l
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
def detS : Sparse := total (List.finRange 3) fun b => mul (matS l 0 b) (adjS l b 0)

/-- Twice the covariance of two lines, times the determinant. -/
def covS (i j : Fin 9) : Sparse :=
  total (List.finRange 3) fun a => total (List.finRange 3) fun b =>
    scale (lineRow l i a * lineRow l j b) [] (adjS l a b)

/-- The adjugate applied to the linear form. -/
def solS (a : Fin 3) : Sparse := total (List.finRange 3) fun b => mul (adjS l a b) (vecS l b)

/-- The mean of a line, times the determinant. -/
def meanS (i : Fin 9) : Sparse :=
  scale (lineExt l i) [] (detS l) ++
    total (List.finRange 3) fun a => scale (-lineRow l i a) [] (solS l a)

/-- The rate, times the determinant. -/
def radS : Sparse :=
  mul (total (List.finRange 9) fun i => scale (lineExt l i ^ 2) [] (lineVar i)) (detS l) ++
    scale (-1) [] (total (List.finRange 3) fun a => mul (vecS l a) (solS l a))

/-! ### The numerator as a polynomial in the atoms -/

section Means

variable (C : Fin 9 → Fin 9 → Sparse) (M : Fin 9 → Sparse)

/-- The connected part of two scalar products without the external momentum. -/
def freeS (p q : Fin 9 × Fin 9) : Sparse :=
  mul (C p.1 q.1) (C p.2 q.2) ++ mul (C p.1 q.2) (C p.2 q.1)

/-- Twice the connected part of two scalar products with the external momentum. -/
def linkS (p q : Fin 9 × Fin 9) : Sparse :=
  mul (C p.1 q.1) (mul (M p.2) (M q.2)) ++ mul (C p.1 q.2) (mul (M p.2) (M q.1)) ++
    (mul (C p.2 q.1) (mul (M p.1) (M q.2)) ++ mul (C p.2 q.2) (mul (M p.1) (M q.1)))

/-- Four times `chain`. -/
def chainS (p q r : Fin 9 × Fin 9) : Sparse :=
  mul (mul (C p.1 q.1) (M p.2) ++ mul (C p.2 q.1) (M p.1))
      (mul (C q.2 r.1) (M r.2) ++ mul (C q.2 r.2) (M r.1)) ++
    mul (mul (C p.1 q.2) (M p.2) ++ mul (C p.2 q.2) (M p.1))
      (mul (C q.1 r.1) (M r.2) ++ mul (C q.1 r.2) (M r.1))

/-- Eight times `circle`. -/
def circleS (p q r : Fin 9 × Fin 9) : Sparse :=
  mul (C p.1 q.1) (mul (C q.2 r.1) (C r.2 p.2) ++ mul (C q.2 r.2) (C r.1 p.2)) ++
    mul (C p.1 q.2) (mul (C q.1 r.1) (C r.2 p.2) ++ mul (C q.1 r.2) (C r.1 p.2)) ++
    (mul (C p.2 q.1) (mul (C q.2 r.1) (C r.2 p.1) ++ mul (C q.2 r.2) (C r.1 p.1)) ++
      mul (C p.2 q.2) (mul (C q.1 r.1) (C r.2 p.1) ++ mul (C q.1 r.2) (C r.1 p.1)))

/-- Eight times `pairCoeff`; the entries of `C` are twice the covariances. -/
def coeffS : List (Fin 9 × Fin 9) → Sparse × Sparse × Sparse × Sparse
  | [] => ([(8, [])], [], [], [])
  | [p] => (scale 16 [] (C p.1 p.2), scale 8 [] (mul (M p.1) (M p.2)), [], [])
  | [p, q] =>
      let a := scale 2 [] (C p.1 p.2)
      let b := scale 2 [] (C q.1 q.2)
      let a' := mul (M p.1) (M p.2)
      let b' := mul (M q.1) (M q.2)
      (scale 8 [] (mul a b ++ freeS C p q),
        scale 8 [] (mul a b' ++ mul a' b) ++ scale 4 [] (linkS C M p q),
        scale 8 [] (mul a' b'), [])
  | [p, q, s] =>
      let a := scale 2 [] (C p.1 p.2)
      let b := scale 2 [] (C q.1 q.2)
      let d := scale 2 [] (C s.1 s.2)
      let a' := mul (M p.1) (M p.2)
      let b' := mul (M q.1) (M q.2)
      let d' := mul (M s.1) (M s.2)
      (scale 8 [] (mul (mul a b ++ freeS C p q) d ++
          (mul (freeS C p s) b ++ mul (freeS C q s) a)) ++ scale 4 [] (circleS C p q s),
        scale 8 [] (mul (mul a b ++ freeS C p q) d' ++ mul (mul a b' ++ mul a' b) d ++
            (mul (freeS C p s) b' ++ mul (freeS C q s) a')) ++
          (scale 4 [] (mul (linkS C M p q) d ++ (mul (linkS C M p s) b ++
              mul (linkS C M q s) a)) ++
            scale 2 [] (chainS C M p q s ++ (chainS C M q p s ++ chainS C M p s q))),
        scale 8 [] (mul (mul a b' ++ mul a' b) d' ++ mul (mul a' b') d) ++
          scale 4 [] (mul (linkS C M p q) d' ++ (mul (linkS C M p s) b' ++
            mul (linkS C M q s) a')),
        scale 8 [] (mul (mul a' b') d'))
  | _ => ([], [], [], [])

end Means

/-- The second derivative of `expCurve` without the exponential, for the variables `r` of the rate
and `y`, at `z = y ^ 2`. -/
def secondS (r y : ℕ) (q : Sparse × Sparse × Sparse × Sparse) : Sparse :=
  scale 1 [r, r] q.1 ++ (scale 1 [r, r, y, y] q.2.1 ++ scale (-2) [r] q.2.1) ++
    (scale 1 [r, r, y, y, y, y] q.2.2.1 ++ (scale (-4) [r, y, y] q.2.2.1 ++
      scale 2 [] q.2.2.1)) ++
    (scale 1 [r, r, y, y, y, y, y, y] q.2.2.2 ++ (scale (-6) [r, y, y, y, y] q.2.2.2 ++
      scale 6 [y, y] q.2.2.2))

/-! ### The tables -/

/-- The variables of a monomial given by its exponents, beginning with the variable `i`. -/
def expand : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, e :: m => List.replicate e i ++ expand (i + 1) m

/-- A polynomial of a table. -/
def ofPoly (p : Poly) : Sparse := p.map fun m => (m.2, expand 0 m.1)

/-- The value of a coefficient at `d = 4`. -/
def atFour : List ℤ → ℤ
  | [] => 0
  | a :: c => a + 4 * atFour c

/-- The numerator of a term at `d = 4`, as a polynomial in the atoms. -/
def ofNum (n : List (List ℤ × List (ℕ × ℕ))) : Sparse :=
  n.map fun m => (atFour m.1, m.2.flatMap fun p => List.replicate p.2 p.1)

end Symbolic

/-- The atoms of term 0: for two lines their covariance, for a line its mean, each with a sign (`0`
if the value is zero), and the atoms for `y` and for the rate. -/
structure LinkData where
  cov : List (List (ℤ × ℕ))
  mean : List (ℤ × ℕ)
  y : ℕ
  rate : ℕ

namespace LinkData

variable (D : LinkData)

/-- The sign and the atom of a covariance. -/
def covAt (i j : ℕ) : ℤ × ℕ := (D.cov.getD i []).getD j (0, 0)

/-- The sign and the atom of a mean. -/
def meanAt (i : ℕ) : ℤ × ℕ := D.mean.getD i (0, 0)

/-- Twice the covariance of two different electron lines, as a polynomial in the atoms. -/
def covVar (i j : Fin 9) : Sparse :=
  if i < 6 ∧ j < 6 ∧ i ≠ j then [((D.covAt i j).1, [(D.covAt i j).2])] else []

/-- The mean of an electron line, as a polynomial in the atoms. -/
def meanVar (i : Fin 9) : Sparse :=
  if i < 6 then [((D.meanAt i).1, [(D.meanAt i).2])] else []

end LinkData

section Check

variable (S : Data) (l : List (Letter 2)) (D : LinkData)

/-- `c.1` times the atom `c.2` is the polynomial `p` over the denominator of term 0. -/
def atomOK (c : ℤ × ℕ) (p : Sparse) : Bool :=
  (decide (c.1 = 0) || decide ((S.at c.2).2 = (S.tm 0).u)) &&
    Sparse.same (Sparse.scale c.1 [] (ofPoly (S.at c.2).1)) p

/-- The covariances of the electron lines are atoms. -/
def covOK : Bool := (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
  if i < 6 ∧ j < 6 ∧ i ≠ j then atomOK S (D.covAt i j) (covS l i j) else true

/-- The means of the electron lines are atoms. -/
def meanOK : Bool := (List.finRange 9).all fun i =>
  if i < 6 then atomOK S (D.meanAt i) (meanS l i) else true

/-- The determinant, the exponent and the atoms for `y` and for the rate. -/
def expOK : Bool :=
  decide (S.nu = [1, 1, 1, 1, 1, 1, 1, 1, 1]) &&
    Sparse.same (ofPoly (S.p (S.tm 0).u)) (detS l) &&
    atomOK S (1, D.rate) (radS l) &&
    Sparse.same (ofPoly (S.at D.y).1) [(1, [8])] &&
    Sparse.same (ofPoly (S.p (S.at D.y).2)) [(1, [])] &&
    match (S.tm 0).ex with
    | [(a, b), (c, d)] =>
      Sparse.same (ofPoly (S.p a)) [(1, [2]), (1, [3]), (1, [4]), (1, [5]), (1, [6]), (1, [7])] &&
        Sparse.same (ofPoly (S.p b)) [(1, [])] &&
        Sparse.same (ofPoly (S.p c)) (Sparse.scale 1 [8, 8] (radS l)) &&
        decide (d = (S.tm 0).u)
    | _ => false

/-- The numerator. -/
def numOK : Bool :=
  Sparse.sameTotal (traceTable l) (fun r =>
    Sparse.scale r.1 [] (secondS D.rate D.y (coeffS D.covVar D.meanVar r.2))) (ofNum (S.tm 0).num)

end Check

end QED.FourLoop.QuenchedLoop.Electron
end
