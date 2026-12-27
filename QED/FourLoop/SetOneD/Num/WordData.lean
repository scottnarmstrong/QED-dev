/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordWick
public import QED.FourLoop.SetOneD.ElectronLink

/-!
# The data of a word as a combination of values, and their checks

`WordData`: for one word the lines of its loop at the external momentum and at rest, and the list
of coefficients of the labels in `H s`, `H 0` and `H' 0`, where `H` is the function of the word.

`WordData.ok S`: the data belong to term 0 of the table `S`. This is a list of identities between
polynomials, which are computed. The variables of these polynomials are those of `env`: the entries
of `covE` (0 to 5), the entries of `meanE` (6 to 8), `s` (9), `d` (10) and `schur` (11); the
parameter of the line `i` is the variable `i`, or `12 + i` if it occurs together with the others.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop

namespace Sparse

/-- The polynomial `p` with the polynomials `τ i` for the variables. -/
def substMon (τ : ℕ → Sparse) : List ℕ → Sparse
  | [] => [(1, [])]
  | i :: v => mul (τ i) (substMon τ v)

/-- The polynomial `p` with the polynomials `τ i` for the variables. -/
def subst (τ : ℕ → Sparse) (p : Sparse) : Sparse :=
  p.flatMap fun m => scale m.1 [] (substMon τ m.2)

/-- The monomials without the variable `9`. -/
def atZero (p : Sparse) : Sparse := p.filter fun m => !m.2.contains 9

end Sparse

namespace Num

open Sparse

/-! ### The form of a sector as polynomials in the parameters -/

/-- The coefficient of the momentum `a` in the line `k`. -/
def Sector.row (S : Sector) (k a : ℕ) : ℤ := (S.lines.getD k (0, [])).2.getD a 0

/-- The entry `a b` of the form of the lines. -/
def Sector.formX (S : Sector) (a b : ℕ) : Sparse :=
  total (List.range S.lines.length) fun k => scale (S.row k a * S.row k b) [k] [(1, [])]

/-- The determinant of a matrix with at most three rows. -/
def detX (L : ℕ) (M : ℕ → ℕ → Sparse) : Sparse := match L with
  | 0 => [(1, [])]
  | 1 => M 0 0
  | 2 => cross (M 0 0) (M 1 1) (M 0 1) (M 1 0)
  | _ => mul (M 0 0) (cross (M 1 1) (M 2 2) (M 1 2) (M 2 1)) ++
      (scale (-1) [] (mul (M 0 1) (cross (M 1 0) (M 2 2) (M 1 2) (M 2 0))) ++
        mul (M 0 2) (cross (M 1 0) (M 2 1) (M 1 1) (M 2 0)))

/-- The adjugate of a matrix with at most three rows. -/
def adjX (L : ℕ) (M : ℕ → ℕ → Sparse) (a b : ℕ) : Sparse := match L with
  | 0 => []
  | 1 => [(1, [])]
  | 2 => if a = b then M (1 - a) (1 - a) else scale (-1) [] (M a b)
  | _ => match a, b with
    | 0, 0 => cross (M 1 1) (M 2 2) (M 1 2) (M 2 1)
    | 0, 1 => cross (M 0 2) (M 2 1) (M 0 1) (M 2 2)
    | 0, 2 => cross (M 0 1) (M 1 2) (M 0 2) (M 1 1)
    | 1, 0 => cross (M 1 2) (M 2 0) (M 1 0) (M 2 2)
    | 1, 1 => cross (M 0 0) (M 2 2) (M 0 2) (M 2 0)
    | 1, 2 => cross (M 0 2) (M 1 0) (M 0 0) (M 1 2)
    | 2, 0 => cross (M 1 0) (M 2 1) (M 1 1) (M 2 0)
    | 2, 1 => cross (M 0 1) (M 2 0) (M 0 0) (M 2 1)
    | _, _ => cross (M 0 0) (M 1 1) (M 0 1) (M 1 0)

/-- The entry `a` of `meanE`, times the determinant `U`. -/
def Sector.meanX (S : Sector) (U : Sparse) (a : ℕ) : Sparse :=
  if a < S.loops then total (List.range S.loops) fun b =>
    scale (-1) [] (mul (adjX S.loops S.formX a b) (S.formX b S.loops))
  else U

/-- The values of the variables of `env`, times the determinant `U`. -/
def Sector.envX (S : Sector) (U : Sparse) : ℕ → Sparse
  | 0 => adjX S.loops S.formX 0 0
  | 1 => if 1 < S.loops then adjX S.loops S.formX 0 1 else []
  | 2 => if 2 < S.loops then adjX S.loops S.formX 0 2 else []
  | 3 => if 1 < S.loops then adjX S.loops S.formX 1 1 else []
  | 4 => if 2 < S.loops then adjX S.loops S.formX 1 2 else []
  | 5 => if 2 < S.loops then adjX S.loops S.formX 2 2 else []
  | 6 => S.meanX U 0
  | 7 => S.meanX U 1
  | 8 => S.meanX U 2
  | 11 => mul (S.formX S.loops S.loops) U ++ total (List.range S.loops) fun a =>
      mul (S.formX a S.loops) (S.meanX U a)
  | _ => []

/-! ### The data -/

/-- **The data of a word.**
* `loop`, `rest`: the lines of the loop at the external momentum, and at rest.
* `den`: the powers of the lines of `loop`.
* `line`: the line of each parameter of the table; `join`: the line of `rest` for each line of
  `loop`.
* `H`: the powers of the scalar products of `loop` and the coefficients, as polynomials in `s` and
  `d`.
* `H₀`, `H₁`: monomials in the parameters of the lines of `loop`, the powers of the scalar products
  of `rest`, and the coefficients, as polynomials in `d`; `H₁` has the common denominator `2 d`.
* `det`: the determinant as a polynomial with positive coefficients.
* `atom`: the atoms of the table as linear functions of the variables of `env`; `y`: the atom for
  the external momentum. -/
structure WordData where
  loop : Sector
  rest : Sector
  den : List ℕ
  line : List ℕ
  join : List ℕ
  H : List (List ℕ × Sparse)
  H₀ : List (List ℕ × List ℕ × Sparse)
  H₁ : List (List ℕ × List ℕ × Sparse)
  det : Sparse
  atom : List Sparse
  y : ℕ

/-- The scalar products of a monomial, each as often as its power. -/
def Sector.pairs (S : Sector) (num : List ℕ) : List (ℕ × ℕ) :=
  (List.range num.length).flatMap fun k => List.replicate (num.getD k 0) (S.dots.getD k (0, 0))

namespace WordData

variable (W : WordData) (S : Data)

/-- Sixteen times the polynomial of one label of `H`. -/
def labelPoly (t : List ℕ × Sparse) : Sparse := let l := W.loop.pairs t.1
  mul (scale (2 ^ (4 - l.length)) [] t.2) (wick W.loop.loops l)

/-- The derivative in `s` of a polynomial times the exponential of `- s * schur`. -/
def slope (p : Sparse) : Sparse :=
  diffS (fun i => if i = 9 then [(1, [])] else []) p ++ scale (-1) [11] p

/-! ### The table -/

/-- The parameter of a line of `loop` as a sum of parameters of the table. -/
def split (i : ℕ) : Sparse :=
  ((List.range W.line.length).filter fun j => W.line.getD j 0 = i).map fun j => (1, [j])

/-- A linear function of the variables of `env`, times the determinant. -/
def lift (p : Sparse) : Sparse := p.flatMap fun m => match m.2 with
  | [] => scale m.1 [] W.det
  | v :: _ => scale m.1 [] (W.loop.envX W.det v)

/-- The atom `a` of the table is the linear function `W.atom a`. -/
def atomOK (a : ℕ) : Bool :=
  let A := W.atom.getD a []
  decide ((S.at a).2 = (S.tm 0).u) &&
    (A.all fun m => match m.2 with
      | [] => true
      | [v] => decide (v ≤ 8 ∨ v = 11)
      | _ => false) &&
    same (subst W.split (W.lift A)) (ofPoly (S.at a).1)

/-- A power of an atom; the atom for the external momentum has even powers. -/
def atomPow (p : ℕ × ℕ) : Sparse :=
  if p.1 = W.y then [(1, List.replicate (p.2 / 2) 9)]
  else substMon (fun _ => W.atom.getD p.1 []) (List.replicate p.2 0)

/-- A coefficient as a polynomial in `d`. -/
def coeffD : List ℤ → ℕ → Sparse
  | [], _ => []
  | a :: c, k => (a, List.replicate k 10) :: coeffD c (k + 1)

/-- A monomial of the numerator of term 0. -/
def numMon (m : List ℤ × List (ℕ × ℕ)) : Sparse :=
  mul (coeffD m.1 0) (m.2.foldr (fun p r => mul (W.atomPow p) r) [(1, [])])

/-- The determinant and the exponent of term 0. -/
def expOK : Bool :=
  let N := W.line.length
  decide (S.nu = List.replicate (N + 1) 1) &&
    (W.line.all fun i => decide (i < W.loop.lines.length)) &&
    W.det.all (fun m => decide (0 < m.1) && m.2.all fun i => decide (i < W.loop.lines.length)) &&
    !W.det.isEmpty &&
    same (detX W.loop.loops W.loop.formX) W.det &&
    same (subst W.split W.det) (ofPoly (S.p (S.tm 0).u)) &&
    same (ofPoly (S.at W.y).1) [(1, [N])] &&
    same (ofPoly (S.p (S.at W.y).2)) [(1, [])] &&
    match (S.tm 0).ex with
    | [(a, b), (c, d)] =>
      same (ofPoly (S.p a)) (subst W.split (total (List.range W.loop.lines.length) fun k =>
          scale (W.loop.lines.getD k (0, [])).1 [k] [(1, [])])) &&
        same (ofPoly (S.p b)) [(1, [])] &&
        same (ofPoly (S.p c)) (scale 1 [N, N] (subst W.split (W.loop.envX W.det 11))) &&
        decide (d = (S.tm 0).u)
    | _ => false

/-- The numerator of term 0. -/
def numOK : Bool :=
  ((List.range W.atom.length).all fun a => (W.atom.getD a []).isEmpty || W.atomOK S a) &&
    ((S.tm 0).num.all fun m => m.2.all fun p =>
      if p.1 = W.y then decide (p.2 % 2 = 0) else !(W.atom.getD p.1 []).isEmpty) &&
    sameTotal ((S.tm 0).num.map Sum.inl ++ W.H.map Sum.inr)
      (Sum.elim (fun m => scale (-2) [] (W.numMon m)) fun t => slope (slope (W.labelPoly t))) []

/-! ### The values at rest -/

/-- The parameters of the lines with the external momentum, as in `Sector.formX`. -/
def formR (a b : ℕ) : Sparse := (W.loop.formX a b).map fun m => (m.1, m.2.map (12 + ·))

/-- An entry of `meanE` as a function of `covE`. -/
def meanR (a : ℕ) : Sparse :=
  if a < W.loop.loops then total (List.range W.loop.loops) fun b =>
    scale (-1) [] (mul (covV W.loop.loops a b) (W.formR b W.loop.loops))
  else [(1, [])]

/-- The variables of `env` as functions of `covE` and of the parameters of the lines. -/
def envR : ℕ → Sparse
  | 6 => W.meanR 0
  | 7 => W.meanR 1
  | 8 => W.meanR 2
  | 11 => W.formR W.loop.loops W.loop.loops ++ total (List.range W.loop.loops) fun a =>
      mul (W.formR a W.loop.loops) (W.meanR a)
  | i => [(1, [i])]

/-- The variables of a monomial in the parameters of the lines. -/
def raise (r : List ℕ) : List ℕ :=
  (List.range r.length).flatMap fun i => List.replicate (r.getD i 0) (12 + i)

/-- Sixteen times the polynomial of a term at rest. -/
def restMon (t : List ℕ × List ℕ × Sparse) : Sparse := let l := W.rest.pairs t.2.1
  mul (scale (2 ^ (4 - l.length)) (raise t.1) t.2.2) (atZero (wick W.rest.loops l))

/-- The powers of the lines at rest: the sums of the powers of the lines of `loop`, raised by
`r`. -/
def restDen (r : List ℕ) : List ℕ := (List.range W.rest.lines.length).map fun j =>
  ((List.range W.loop.lines.length).map fun i =>
    if W.join.getD i 0 = j then W.den.getD i 0 + r.getD i 0 else 0).sum

/-- The lines at rest are those of the loop without the external momentum. -/
def linesOK : Bool :=
  decide (W.rest.loops = W.loop.loops) && decide (W.join.length = W.loop.lines.length) &&
    (List.range W.loop.lines.length).all fun i =>
      let j := W.join.getD i 0
      decide (j < W.rest.lines.length) &&
        decide ((W.loop.lines.getD i (0, [])).1 = (W.rest.lines.getD j (0, [])).1) &&
        (List.range W.loop.loops).all fun a => (List.range W.loop.loops).all fun b =>
          decide (W.loop.row i a * W.loop.row i b = W.rest.row j a * W.rest.row j b)

/-- A term at rest has only entries of `covE` and `d` as variables, and at most four scalar
products of loop momenta. -/
def termOK (t : List ℕ × List ℕ × Sparse) : Bool :=
  decide (t.1.length = W.loop.lines.length) && ((W.restDen t.1).all fun k => decide (1 ≤ k)) &&
    decide ((W.rest.pairs t.2.1).length ≤ 4) &&
    decide (t.2.1.length = W.rest.dots.length) &&
    (t.2.2.all fun m => m.2.all fun i => decide (i = 10)) &&
    (atZero (wick W.rest.loops (W.rest.pairs t.2.1))).all fun m =>
      m.2.all fun i => decide (i ≤ 5 ∨ i = 10)

/-- **The value at rest.** -/
def zeroOK : Bool :=
  sameTotal (W.H.map Sum.inl ++ W.H₀.map Sum.inr)
    (Sum.elim (fun t => atZero (W.labelPoly t)) fun t => scale (-1) [] (W.restMon t)) []

/-- **The derivative at rest.** -/
def slopeOK : Bool :=
  sameTotal (W.H.map Sum.inl ++ W.H₁.map Sum.inr)
    (Sum.elim (fun t => scale 2 [10] (subst W.envR (atZero (slope (W.labelPoly t)))))
      fun t => scale (-1) [] (W.restMon t)) []

/-- The lines and the variables at rest. -/
def restOK : Bool := W.linesOK && W.H₀.all W.termOK && W.H₁.all W.termOK

/-- The sectors have at most three loops, and the lists have the right lengths. -/
def shapeOK : Bool :=
  W.loop.ok && W.rest.ok && decide (1 ≤ W.loop.loops) &&
    decide (W.den.length = W.loop.lines.length) && (W.den.all fun k => decide (1 ≤ k)) &&
    ((List.range W.loop.lines.length).all fun i =>
      decide ((W.line.filter fun j => j = i).length = W.den.getD i 0)) &&
    W.H.all fun t => decide (t.1.length = W.loop.dots.length) &&
      decide ((W.loop.pairs t.1).length ≤ 4) &&
      t.2.all fun m => m.2.all fun i => decide (i = 9 ∨ i = 10)

end WordData

end Num

end QED.FourLoop.QuenchedLoop
end
