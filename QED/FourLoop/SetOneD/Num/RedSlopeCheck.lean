/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedRel

/-!
# The kernel checks of the derivatives of the masters

`slopeItems a` is a combination of the values of labels. It contains the derivative of the relation
of the master `a`, with the derivatives of the old labels inserted, minus the claimed derivative,
and multiples of the relations of the masters. The checks that this combination is
zero are in `RedSlopeRun`.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The polynomial one. -/
def pOne : List (ℕ × ℕ × ℤ) := [(0, 0, 1)]

/-- The derivative in the second variable. -/
def pDer (l : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  l.map fun u => (u.1, u.2.1 - 1, (u.2.1 : ℤ) * u.2.2)

/-- An integer and the powers of factors. -/
abbrev Fc := ℤ × List ℕ

/-- The quotient of factored numbers. -/
noncomputable def Fc.cut (q r : Fc) : Fc := (q.1 / r.1, subE q.2 r.2)

/-- The quotient is exact. -/
noncomputable def Fc.dvd (q r : Fc) : Bool :=
  decide (r.1 ∣ q.1) && leE q.2 r.2

/-- The denominator of a relation. -/
def Rcomb.den (r : Rcomb) : Fc := (r.con, r.x)

/-- The denominator of an entry. -/
def Ent.den (E : Ent) : Fc := (E.con, E.exp)

/-- More powers of the first factor. -/
def Fc.up (k : ℕ) : Fc → Fc
  | (c, a :: x) => (c, (a + k) :: x)
  | (c, []) => (c, [k])

/-- The derivative of an old label. -/
def oldAt (κ : ℕ) : Rcomb :=
  oldRel.foldr (fun r o => bif Nat.beq r.key κ then r else o) ⟨0, 1, [], []⟩

/-- A multiplier from a factored number, a sign and two polynomials. -/
def Fc.mt (q : Fc) (c : ℤ) (p : List (ℕ × ℕ × ℤ)) (u : List (List ℤ)) : Mt := ⟨c * q.1, p, u, q.2⟩

/-- The common denominator of the row `a`. -/
def rowDen (a : ℕ) : Fc := (rowCon.getD a 0, rowExp.getD a [])

/-- The coefficient of the label `b` in the derivative of the master `a`. -/
def slopeE (a b : ℕ) : Ent := (slopes.getD a []).getD b .o

/-- The relation of a master. -/
def relAt (b : ℕ) : Rcomb := newRel.getD b ⟨0, 1, [], []⟩

/-- The terms with the derivatives of the old labels in a list, with the denominator `q`. -/
noncomputable def derItems (q : Fc) (c : ℤ) (k : ℕ) (l : Row) : List (Mt × Row) :=
  l.map fun p => (((q.cut (oldAt p.1).den).up k).mt c p.2 [[1]], (oldAt p.1).E)

/-- The terms of the derivative of a master, times the denominator. -/
noncomputable def headItems (q : Fc) (k : ℕ) (r : Rcomb) : List (Mt × Row) :=
  match r.E with
  | [] => derItems q 1 k [(r.key, pOne)]
  | (κ, p) :: l =>
    ((q.cut r.den).up k |>.mt (-1) pOne [[1]], ((κ, p) :: l).map fun p => (p.1, pDer p.2)) ::
      ((((q.cut r.den).cut r.den).up k).mt 1 (pDer p) [[1]], (κ, p) :: l) ::
        derItems (q.cut r.den) (-1) k l

/-- The terms of a label `b` with a coefficient, times the denominator. -/
noncomputable def tailItems (q : Fc) (k : ℕ) (E : Ent) (r : Rcomb) : List (Mt × Row) :=
  bif E.num.isEmpty then [] else
    (((q.cut E.den).up k).mt (-1) pOne E.num, [(r.key, pOne)]) ::
      match r.E with
      | [] => []
      | p :: l => [((((q.cut E.den).cut r.den).up k).mt 1 pOne E.num, p :: l)]

/-- The combination of the row `a`. -/
noncomputable def slopeItems (a : ℕ) : List (Mt × Row) :=
  headItems (rowDen a) (scale.getD a 0) (relAt a) ++ (List.range 36).flatMap fun b =>
    tailItems (rowDen a) (scale.getD b 0) (slopeE a b) (relAt b)

/-- The denominators of the terms with derivatives divide. -/
noncomputable def derOk (q : Fc) (l : Row) : Bool :=
  l.all fun p => q.dvd (oldAt p.1).den && Nat.beq (oldAt p.1).key p.1 &&
    decide (p.1 ≠ 0)

/-- The denominators divide the common denominator of the row. -/
noncomputable def slopeOk (a : ℕ) : Bool :=
  (decide ((rowDen a).1 ≠ 0) && (match (relAt a).E with
    | [] => derOk (rowDen a) [((relAt a).key, pOne)]
    | (κ, _) :: l => Nat.beq κ (relAt a).key && (decide ((relAt a).con ≠ 0) &&
      ((rowDen a).dvd (relAt a).den && derOk ((rowDen a).cut (relAt a).den) l)))) &&
    (List.range 36).all fun b => (slopeE a b).num.isEmpty || (rowDen a).dvd (slopeE a b).den

/-- The check that a polynomial is the product of the integer `c` and the powers `x`. -/
noncomputable def facK (p : List (ℕ × ℕ × ℤ)) (c : ℤ) (x : List ℕ) : Bool :=
  linK relW relD (.lf 0 0 0) fac₂ [(⟨1, p, [[1]], []⟩, [(0, pOne)]),
    (⟨Int.neg c, pOne, [[1]], x⟩, [(0, pOne)])]

/-- The first coefficient of a relation is its denominator. -/
noncomputable def relOk (r : Rcomb) : Bool :=
  match r.E with
  | [] => true
  | (_, p) :: _ => facK p r.con r.x

theorem rel_ok : ∀ a < 36, relOk (relAt a) = true := by decide +kernel

theorem slope_ok : ∀ a < 36, slopeOk a = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Red
