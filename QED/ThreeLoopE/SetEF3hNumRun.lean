/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetEF3hSharpDefs

/-!
# The numerator of f3h in block variables: the kernel functions

`hChk n` checks at the dimension `d = n` that the Gaussian mean of the lifted labels of f3h is
`d - 2` times the table `fhTabN`. The labels are taken at `d = n`, expanded (`eExpand`, nothing
dropped), averaged (`hMean`) and written in block variables (`hSub`). Digits `0`–`5` are then
`w₁ / 2`, `x₁`, `w₂ / 2`, `x₂`, `r / 2`, `y`. The other side is `hRhs`. Soundness is in
`SetEF3hNumSound.lean`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3h

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel SetEGauss

/-- The value of a polynomial at the integer `n`. -/
def hPoly (n : ℤ) (p : Poly) : ℤ := p.foldr (fun a q => Int.add a (Int.mul n q)) 0

/-- The labels at `d = n`. -/
def hLab (n : ℤ) (T : LinComb) : LinComb := T.map fun t => (t.1, [hPoly n t.2])

/-- Replace one factor `d` of each term by `n`. -/
def hAt (n : ℤ) (p : DomPoly) : DomPoly := p.map fun t =>
  bif Nat.beq (domDigit 9 t.1) 0 then t else (Nat.sub t.1 (domVar 9), Int.mul t.2 n)

/-- The Gaussian mean at `d = n`. -/
noncomputable def hMean (n : ℤ) (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun _ v p => eAct (fun _ => true) (hAt n (eOps.getD v ([], [])).1,
    (eOps.getD v ([], [])).2) p) (fun _ p => eSmall p) (fun _ _ => true) 300 vs 0 (eForget p)

/-- The means and half covariances in block variables. -/
def hB : List DomPoly :=
  let v := domVar
  [[(v 5, 1)], [(v 1, 1), (v 1 + v 5, -1)], [(v 3, 1), (v 3 + v 5, -1)], [(v 4, 1)],
    [(v 1 + v 4, -1)], [(v 3 + v 4, -1)], [(v 0, 1), (2 * v 1 + v 4, 1)],
    [(v 1 + v 3 + v 4, 1)], [(v 2, 1), (2 * v 3 + v 4, 1)]]

/-- The substitution of the block variables. -/
noncomputable def hSub (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun _ v p => eMul (fun _ => true) (hB.getD v []) p) (fun _ p => eSmall p)
    (fun _ _ => true) 300 vs 0 (eForget p)

/-! ### The table -/

/-- The sum. -/
noncomputable def oAdd : Option DomPoly → Option DomPoly → Option DomPoly
  | some a, some b => some (addE a b)
  | _, _ => none

/-- The product, if all monomials are small. -/
noncomputable def oMul : Option DomPoly → Option DomPoly → Option DomPoly
  | some a, some b => bif eSmall a && eSmall b then some (eMul (fun _ => true) a b) else none
  | _, _ => none

/-- One term in the first five variables. -/
def oTerm (a k b l j : ℕ) (c : ℤ) : Option DomPoly :=
  bif Nat.blt a 32 && (Nat.blt k 32 && (Nat.blt b 32 && (Nat.blt l 32 && Nat.blt j 32))) then
    some (eOne (a + 32 * (k + 32 * (b + 32 * (l + 32 * j)))) c) else none

/-- `(-1) ^ k (2 k - 1)!!`. -/
def hOdd : ℕ → ℤ
  | 0 => 1
  | k + 1 => hOdd k * -(2 * k + 1)

/-- `(n + 2 k) (n + 2 k + 2) ⋯`, with `m` factors. -/
def hRis (n : ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => hRis n k m * (n + 2 * k + 2 * m)

/-- The packed form of `fhMomA` with first index `0`. -/
noncomputable def hMom0 (n : ℤ) : ℕ → ℕ → ℕ → Option DomPoly
  | 0, m, l => bif Nat.beq (l % 2) 0 then
      oTerm 0 0 0 0 (m + l / 2) (hOdd (l / 2) * hRis n (l / 2) m) else some []
  | j + 1, m, l => oAdd (hMom0 n j (m + 1) l) (oAdd
      (oMul (some [(0, 2), (domVar 5, -2)]) (hMom0 n j m (l + 1)))
      (oMul (some [(domVar 5, 2), (2 * domVar 5, -1)]) (hMom0 n j m l)))

/-- The packed form of `fhMomA`. -/
noncomputable def hMom (n : ℤ) : ℕ → ℕ → ℕ → ℕ → Option DomPoly
  | 0, j, m, l => hMom0 n j m l
  | i + 1, j, m, l => oAdd (hMom n i j (m + 1) l) (oAdd
      (oMul (some [(domVar 5, -2)]) (hMom n i j m (l + 1)))
      (oMul (some [(2 * domVar 5, -1)]) (hMom n i j m l)))

/-- A row of the part `D₀ ^ i D₃ ^ j` of the table. -/
def hRow (n : ℤ) (i j : ℕ) (t : List ℤ × Poly) : Option DomPoly :=
  match t.1 with
  | [a, k, b, l, i', j'] => bif Nat.beq i'.toNat i && Nat.beq j'.toNat j then
      oTerm a.toNat k.toNat b.toNat l.toNat 0 (2 ^ (a.toNat + b.toNat) * hPoly n t.2) else none
  | _ => none

/-- The parts of the table `fhTabN`. -/
def hTabs : List ((ℕ × ℕ) × LinComb) :=
  [((0, 1), fhTabN01), ((0, 2), fhTabN02), ((1, 0), fhTabN10), ((0, 3), fhTabN03),
    ((1, 1), fhTabN11), ((0, 4), fhTabN04), ((1, 2), fhTabN12), ((2, 0), fhTabN20),
    ((0, 5), fhTabN05), ((1, 3), fhTabN13), ((2, 1), fhTabN21), ((0, 6), fhTabN06),
    ((1, 4), fhTabN14), ((2, 2), fhTabN22), ((1, 5), fhTabN15), ((2, 3), fhTabN23),
    ((2, 4), fhTabN24)]

/-- `d - 2` times the value of the table, at `d = n`. -/
noncomputable def hRhs (n : ℤ) : Option DomPoly :=
  oMul (some (eOne 0 (n - 2))) (hTabs.foldr (fun b o => oAdd (oMul (hMom n b.1.1 b.1.2 0 0)
    (b.2.foldr (fun t o => oAdd (hRow n b.1.1 b.1.2 t) o) (some []))) o) (some []))

/-! ### The check -/

/-- The order of the letters in the expansion. -/
def hOrd : List (ℕ × ℕ) :=
  [(5, 0), (8, 0), (4, 0), (3, 0), (6, 0), (1, 0), (2, 0), (0, 0), (7, 0)]

/-- The expanded labels at `d = n`. -/
noncomputable def hExp (n : ℤ) : Option DomPoly :=
  eExpand (eDens fhLine fhExt fun _ => 0) true 0 hOrd (eMat fhLiftSign fhNuL (hLab n fhLabels))

/-- **The check at `d = n`.** -/
noncomputable def hChk (n : ℤ) : Bool :=
  match hExp n with
  | none => false
  | some R => eSmall R &&
    match hMean n [(6, 0), (2, 0), (8, 0), (5, 0), (7, 0), (3, 0), (0, 0), (1, 0), (4, 0)] R with
    | none => false
    | some Q => eSmall Q &&
      match hSub [(6, 0), (1, 0), (4, 0), (8, 0), (2, 0), (0, 0), (5, 0), (3, 0), (7, 0)] Q with
      | none => false
      | some Z => match hRhs n with
        | none => false
        | some T => eSmall T && (addE Z (eShift (fun _ => true) 0 (-1) T)).isEmpty

end QED.ThreeLoopE.SetEF3h
