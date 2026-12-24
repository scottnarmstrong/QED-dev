/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomPoly
public import QED.Algebra.IBPCertSector

/-!
# Truncated expansions for the Gaussian mean: the kernel functions

This file is independent of the family. Polynomials are packed lists (`DomPoly`): the digits `0`–`8`
are the scalar products `u_a`, `q_ab` or, after integration, `s_a`, `c_ab`; the digit `9` is `d`,
and the digit `10` records the weight of the monomial, so that a truncation reads one digit.

* `eRun` evaluates a polynomial in letters, one letter at a time by the Horner scheme, and drops
  monomials which a test `keep` does not keep.
* `eMat` packs the labels as a polynomial in the nine `Dᵢ`, with coefficients in `d`.
* `eExpand` expands the labels in the scalar products, up to monomials outside a range of weights.
* `eMean` applies the insertions of the scalar products to such a polynomial, modulo the monomials
  which contain a variable of `ks`.

The proofs of correctness are in `SetEGaussRunSound.lean`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEGauss

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel

/-! ### Lists of terms

The functions are written with recursors, which the kernel evaluates faster. -/

/-- Multiply by the term `(k, c)` and keep the monomials which pass a test. -/
noncomputable def eShift (keep : ℕ → Bool) (k : ℕ) (c : ℤ) (l : DomPoly) : DomPoly :=
  List.rec [] (fun t _ ih => bif keep (Nat.add t.1 k) then (Nat.add t.1 k, Int.mul t.2 c) :: ih
    else ih) l

/-- The derivative in the variable `y`, multiplied by the term `(k, c)`; the monomials which pass a
test are kept. -/
noncomputable def eLow (keep : ℕ → Bool) (y k : ℕ) (c : ℤ) (l : DomPoly) : DomPoly :=
  List.rec [] (fun t _ ih => bif Nat.beq (domDigit y t.1) 0 then ih else
    bif keep (Nat.add (Nat.sub t.1 (domVar y)) k) then
      (Nat.add (Nat.sub t.1 (domVar y)) k, Int.mul t.2 (Int.mul c (Int.ofNat (domDigit y t.1)))) ::
        ih
    else ih) l

/-- All packed monomials are small. -/
noncomputable def eSmall (l : DomPoly) : Bool :=
  List.rec true (fun t _ ih => bif domSmall t.1 then ih else false) l

/-- Polynomials in the letters with packed coefficients. -/
abbrev EMat := List (ℕ × DomPoly)

/-- The terms without the letter `v`. -/
noncomputable def eRest (v : ℕ) (l : EMat) : EMat :=
  List.rec [] (fun t _ ih => bif Nat.beq (domDigit v t.1) 0 then t :: ih else ih) l

/-- The terms with the letter `v`, with one factor removed. -/
noncomputable def ePeel (v : ℕ) (l : EMat) : EMat :=
  List.rec [] (fun t _ ih => bif Nat.beq (domDigit v t.1) 0 then ih else
    (Nat.sub t.1 (domVar v), t.2) :: ih) l

/-- All letters have been used. -/
noncomputable def eDone (l : EMat) : Bool :=
  List.rec true (fun t _ ih => bif Nat.beq t.1 0 then ih else false) l

/-! ### The Horner scheme -/

/-- Evaluate the polynomial `M` in the letters `vs`: `act rem v` is the action of the letter `v`, up
to dropped terms, and `ok v` tests its argument. The number `r` attached to a letter is added to the
bound `rem` for its argument. -/
noncomputable def eRun (act : ℕ → ℕ → DomPoly → DomPoly) (ok : ℕ → DomPoly → Bool)
    (keep : ℕ → ℕ → Bool) : ℕ → List (ℕ × ℕ) → ℕ → EMat → Option DomPoly
  | 0, _, _, _ => none
  | n + 1, vs, rem, M =>
    bif M.isEmpty then some [] else
    match vs with
    | [] => bif eDone M then some (tree 40 (M.map fun t => eShift (keep rem) 0 1 t.2)) else none
    | (v, r) :: vs =>
      match eRun act ok keep n vs rem (eRest v M) with
      | none => none
      | some a =>
        match eRun act ok keep n ((v, r) :: vs) (Nat.add rem r) (ePeel v M) with
        | none => none
        | some b => bif ok v b then some (addE a (act rem v b)) else none

/-! ### The labels -/

/-- The power of `Dᵢ` when the label `t` is lifted to the powers `ν`. -/
def gPow (ν t : List ℤ) (i : Fin 9) : ℕ := (ν.getD i 0 - t.getD i 0).toNat

/-- The packed powers. -/
def eKey : List ℤ → List ℤ → ℕ
  | n :: ν, t :: ts => Nat.add (Int.toNat (Int.sub n t)) (Nat.mul 32 (eKey ν ts))
  | _, _ => 0

/-- The powers can be packed. -/
def eKeyOk : ℕ → List ℤ → List ℤ → Bool
  | 0, [], [] => true
  | l + 1, n :: ν, t :: ts => Nat.blt (Int.toNat (Int.sub n t)) 32 && eKeyOk l ν ts
  | _, _, _ => false

/-- The terms of a polynomial in `d`, times `sg`; `n` is the packed power of `d`. -/
def eCo (sg : ℤ) : ℕ → Poly → DomPoly
  | _, [] => []
  | n, a :: p => bif intIsZero a then eCo sg (Nat.add n (domVar 9)) p else
      (n, Int.mul sg a) :: eCo sg (Nat.add n (domVar 9)) p

/-- The labels as a polynomial in the nine `Dᵢ`. -/
def eMat (sg : List ℤ → ℤ) (ν : List ℤ) (T : LinComb) : EMat :=
  T.map fun t => (eKey ν t.1, eCo (sg t.1) 0 t.2)

/-- The labels can be packed. -/
def eMatOk (ν : List ℤ) (T : LinComb) : Bool :=
  T.all fun t => eKeyOk 9 ν t.1 && Nat.blt t.2.length 16

/-! ### The expansion in the scalar products -/

/-- The scalar product `x` with its weight `w`. -/
def eVar (x w : ℕ) : ℕ := Nat.add (domVar x) (Nat.mul w (domVar 10))

/-- One term, or none if the coefficient vanishes. -/
def eOne (m : ℕ) (c : ℤ) : DomPoly := bif intIsZero c then [] else [(m, c)]

/-- The packed polynomial `(v·k)² - 2 e v·k·p`, with the weights `ω` of the loop momenta. -/
def eDen (v : Fin 3 → ℤ) (e : ℤ) (ω : Fin 3 → ℕ) : DomPoly :=
  domSum 40 [eOne (eVar 0 (ω 0)) (-2 * e * v 0), eOne (eVar 1 (ω 1)) (-2 * e * v 1),
    eOne (eVar 2 (ω 2)) (-2 * e * v 2), eOne (eVar 3 (ω 0 + ω 0)) (v 0 * v 0),
    eOne (eVar 4 (ω 0 + ω 1)) (2 * (v 0 * v 1)), eOne (eVar 5 (ω 0 + ω 2)) (2 * (v 0 * v 2)),
    eOne (eVar 6 (ω 1 + ω 1)) (v 1 * v 1), eOne (eVar 7 (ω 1 + ω 2)) (2 * (v 1 * v 2)),
    eOne (eVar 8 (ω 2 + ω 2)) (v 2 * v 2)]

/-- The table of the nine packed `Dᵢ`. -/
def eDens (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (ω : Fin 3 → ℕ) : List DomPoly :=
  (List.finRange 9).map fun i => eDen (L i) (e i) ω

/-- The dropped weights: for `up`, those which stay below `T` after an increase by `rem`; otherwise
those which are at least `T`. -/
def eDrop (up : Bool) (T rem a : ℕ) : Bool := bif up then Nat.blt (Nat.add a rem) T else Nat.ble T a

/-- The kept monomials of the expansion. -/
def eKeep (up : Bool) (T rem m : ℕ) : Bool := !eDrop up T rem (domDigit 10 m)

/-- The product with a short packed polynomial, up to dropped terms. -/
noncomputable def eMul (keep : ℕ → Bool) (D p : DomPoly) : DomPoly :=
  tree 40 (D.map fun t => eShift keep t.1 t.2 p)

/-- The table of the `Dᵢ` is valid, and the numbers `r` bound their weights. -/
def eDensOk (D : List DomPoly) (vs : List (ℕ × ℕ)) : Bool :=
  (D.all domValid) && vs.all fun v => Nat.blt v.1 9 &&
    (D.getD v.1 []).all fun s => Nat.ble (domDigit 10 s.1) v.2

/-- The expansion of a polynomial in the `Dᵢ`. -/
noncomputable def eExpand (D : List DomPoly) (up : Bool) (T : ℕ) (vs : List (ℕ × ℕ)) (M : EMat) :
    Option DomPoly :=
  eRun (fun rem v p => eMul (eKeep up T rem) (D.getD v []) p) (fun _ p => eSmall p) (eKeep up T)
    300 vs 0 M

/-! ### The Gaussian mean -/

/-- The packed variable `s_a`. -/
def eS (a : Fin 3) : ℕ := domVar a.val

/-- The packed variable `c_ab`. -/
def eC (a b : Fin 3) : ℕ :=
  domVar ((![![3, 4, 5], ![4, 6, 7], ![5, 7, 8]] : Fin 3 → Fin 3 → ℕ) a b)

/-- A first-order operator on packed polynomials: a multiplier and, for some variables, the
coefficient of the derivative. -/
abbrev EOp := DomPoly × List (ℕ × DomPoly)

/-- The insertion of `u_a`. -/
def eOpU (a : Fin 3) : EOp :=
  ([(eS a, -1)], [(0, [(eC a 0, 1)]), (1, [(eC a 1, 1)]), (2, [(eC a 2, 1)])])

/-- The insertion of `q_ab`. -/
def eOpQ (a b : Fin 3) : EOp :=
  let f : Fin 3 → DomPoly := fun j => [(eC a j + eS b, 1), (eC b j + eS a, 1)]
  let g : Fin 3 → Fin 3 → DomPoly := fun j k => [(eC a j + eC b k, 1), (eC b j + eC a k, 1)]
  ([(domVar 9 + eC a b, 1), (eS a + eS b, -1)],
    [(0, f 0), (1, f 1), (2, f 2), (3, g 0 0), (4, g 0 1), (5, g 0 2), (6, g 1 1), (7, g 1 2),
      (8, g 2 2)])

/-- The insertions of the nine scalar products. -/
def eOps : List EOp := [eOpU 0, eOpU 1, eOpU 2, eOpQ 0 0, eOpQ 0 1, eOpQ 0 2, eOpQ 1 1, eOpQ 1 2,
  eOpQ 2 2]

/-- The action of a first-order operator, up to dropped terms. -/
noncomputable def eAct (keep : ℕ → Bool) (o : EOp) (p : DomPoly) : DomPoly :=
  tree 40 (o.1.map (fun t => eShift keep t.1 t.2 p) ++
    o.2.flatMap fun y => y.2.map fun t => eLow keep y.1 t.1 t.2 p)

/-- The monomial contains none of the variables `ks`. -/
def eAvoid (ks : List ℕ) (m : ℕ) : Bool := ks.all fun k => Nat.beq (domDigit k m) 0

/-- The kept monomials: those without a variable of `ks`, once no letter with `r = 1` is left. -/
def eKeepM (ks : List ℕ) : ℕ → ℕ → Bool
  | 0, m => eAvoid ks m
  | _ + 1, _ => true

/-- No monomial of the list contains one of the variables `ks`. -/
def eAvoidAll (ks : List ℕ) (p : DomPoly) : Bool := p.all fun s => eAvoid ks s.1

/-- The letters `v < 9` with `r = 0` map the ideal of the variables `ks` to itself, and all other
letters have `r = 1`. -/
def eIdealOk (ks : List ℕ) (vs : List (ℕ × ℕ)) : Bool :=
  (ks.all fun k => Nat.blt k 9) && vs.all fun v => Nat.blt v.1 9 && (Nat.beq v.2 1 ||
    Nat.beq v.2 0 && ks.all fun k => (eOps.getD v.1 ([], [])).2.all fun y =>
      !Nat.beq y.1 k || y.2.all fun t => !eAvoid ks t.1)

/-- Forget the recorded weight, and separate `d` from the letters. -/
def eForget (p : DomPoly) : EMat := p.map fun s =>
  (Nat.mod s.1 (Nat.pow 32 9), [(Nat.mul (domDigit 9 s.1) (Nat.pow 32 9), s.2)])

/-- The Gaussian mean of a packed polynomial, modulo the monomials containing a variable of
`ks`. -/
noncomputable def eMean (ks : List ℕ) (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun rem v p => eAct (eKeepM ks rem) (eOps.getD v ([], [])) p) (fun _ p => eSmall p)
    (eKeepM ks) 300 vs 0 (eForget p)

/-- All monomials have weight `T`, and the recorded weight is the weight for `ω`. -/
def eWtOk (ω : Fin 3 → ℕ) (T : ℕ) (p : DomPoly) : Bool := p.all fun s =>
  Nat.beq (domDigit 10 s.1) T && Nat.beq T
    (domDigit 0 s.1 * ω 0 + domDigit 1 s.1 * ω 1 + domDigit 2 s.1 * ω 2 +
      domDigit 3 s.1 * (ω 0 + ω 0) + domDigit 4 s.1 * (ω 0 + ω 1) +
      domDigit 5 s.1 * (ω 0 + ω 2) + domDigit 6 s.1 * (ω 1 + ω 1) +
      domDigit 7 s.1 * (ω 1 + ω 2) + domDigit 8 s.1 * (ω 2 + ω 2))

/-! ### The contraction of two scalar products with the external momentum -/

/-- The terms with the letter `v`, with one factor removed. -/
noncomputable def ePeelP (v : ℕ) (l : DomPoly) : DomPoly :=
  List.rec [] (fun t _ ih => bif Nat.beq (domDigit v t.1) 0 then ih else
    (Nat.sub t.1 (domVar v), t.2) :: ih) l

/-- The terms without the letter `v`. -/
noncomputable def eRestP (v : ℕ) (l : DomPoly) : DomPoly :=
  List.rec [] (fun t _ ih => bif Nat.beq (domDigit v t.1) 0 then t :: ih else ih) l

/-- No term contains one of the letters `u_a`. -/
noncomputable def eFreeU (l : DomPoly) : Bool :=
  List.rec true (fun t _ ih => bif Nat.beq (Nat.mod t.1 32768) 0 then ih else false) l

/-- For `R = R₀ + Σ u_a u_b R_ab` with `R₀`, `R_ab` free of the `u_a`, check that
`d R₀ = Σ q_ab R_ab`. -/
noncomputable def eContr (R : DomPoly) : Bool :=
  let R0 := eRestP 2 R
  let R1 := ePeelP 2 R
  let R00 := eRestP 1 R0
  let R01 := ePeelP 1 R0
  let B := ePeelP 0 R00
  let G := eRestP 2 R1
  let P : List DomPoly := [eRestP 0 R00, ePeelP 0 B, ePeelP 0 (eRestP 1 R01),
    ePeelP 0 (eRestP 1 G), ePeelP 1 R01, ePeelP 1 G, ePeelP 2 R1]
  P.all (fun p => eSmall p && eFreeU p) &&
    ([eRestP 0 B, eRestP 0 (eRestP 1 R01), eRestP 0 (eRestP 1 G)].all List.isEmpty &&
    (tree 5 (List.zipWith (fun k p => eShift (fun _ => true) k.1 k.2 p)
      [(domVar 9, 1), (domVar 3, -1), (domVar 4, -1), (domVar 5, -1), (domVar 6, -1),
        (domVar 7, -1), (domVar 8, -1)] P)).isEmpty)

/-! ### The checks -/

/-- The weights `ω` of all monomials of the integrand are below `T` (`up`), or at least `T`. -/
noncomputable def eBound (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (T : LinComb) (ω : Fin 3 → ℕ) (up : Bool) (N : ℕ) (vs : List (ℕ × ℕ)) : Bool :=
  let D := eDens L e ω
  eMatOk ν T && (eDensOk D vs &&
    match eExpand D up N vs (eMat sg ν T) with
    | some [] => true
    | _ => false)

/-- The weights `ω` are at most `N`, and the Gaussian mean of the part of weight `N` is `q` modulo
the monomials containing a variable of `ks`. -/
noncomputable def eTop (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (T : LinComb) (ω : Fin 3 → ℕ) (N : ℕ) (vs : List (ℕ × ℕ)) (ks : List ℕ)
    (us : List (ℕ × ℕ)) (q : DomPoly) : Bool :=
  let D := eDens L e ω
  eMatOk ν T && (eDensOk D vs &&
    match eExpand D true N vs (eMat sg ν T) with
    | none => false
    | some R => eWtOk ω N R && (eSmall R && (eIdealOk ks us && (eAvoidAll ks q && (eSmall q &&
      match eMean ks us R with
      | none => false
      | some R => (addE R (eShift (fun _ => true) 0 (-1) q)).isEmpty)))))

/-- The total weight is at most `14`, and in the Gaussian mean of the part of weight `14` every
monomial contains one of the means `s_a`. -/
noncomputable def eSeven (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (T : LinComb) (vs : List (ℕ × ℕ)) : Bool :=
  let D := eDens L e fun _ => 1
  eMatOk ν T && (eDensOk D vs &&
    match eExpand D true 14 vs (eMat sg ν T) with
    | none => false
    | some R => eWtOk (fun _ => 1) 14 R && eContr R)

end QED.ThreeLoopE.SetEGauss
