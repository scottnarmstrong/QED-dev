/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CutDigits
public import QED.FourLoop.GroupV.Path.ChosenEntries

/-!
# Rows with inserted values: only the digits of a function are widened

The tests of `ChosenEntries` with `cutDigits` in place of `blockDigits`: the digits of a function
are cut out of their block before they get the distances of the class. Widening whole blocks needs
too much memory when the lanes are long.

* `cutInGroup`: `chosenInGroup` with the cut digits.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-! ### The labels -/

/-- The digits of the function `p`, cut out of the block `S`. -/
def functionDigitsCut (V : StoredValue) (c : DigitClass) (p : ℕ) (S : DigitBlock) (r : ℕ) : ℕ :=
  cutDigits c S (Nat.add r (firstRowNamed V p)) (rowCountNamed V p)

/-- `lanesValueNamed` with the cut digits. -/
def lanesValueCut (V : StoredValue) (c : DigitClass) (C : ℕ) (b : Bool) (l : StoredLanes) : ℕ :=
  StoredLanes.rec (nat_lit 0) (fun d p S r f _ s =>
    Nat.shiftLeft (Nat.add (Nat.mul (signedDifference b (functionDigitsCut V c p S r)
      (blockDigitsBias c S (rowCountNamed V p))) (cofactorValue f)) s) (Nat.mul C d)) l

/-- `lanesBoundedNamed` with the cut digits. -/
def lanesBoundedCut (F : ℕ → Factor) (V : StoredValue) (c : DigitClass) (G : ℕ) (b : Bool)
    (l : StoredLanes) : Bool :=
  StoredLanes.rec true (fun _ p S r f _ s => lazyAnd (lazyAnd (functionInsideNamed V p S r)
    (lazyAnd (Bool.rec
      (Nat.ble (functionDigitsCut V c p S r) (blockDigitsBias c S (rowCountNamed V p)))
      (Nat.ble (blockDigitsBias c S (rowCountNamed V p)) (functionDigitsCut V c p S r)) b)
      (lazyAnd (checkCofactor F c f) (boundsLe G (Nat.add (blockDigitsBounds S (rowCountNamed V p))
        (cofactorBounds F f)))))) s) l

/-- `checkNamedInGroup` with the cut digits. -/
def checkCutInGroup (F : ℕ → Factor) (P : ℕ → PackParams) (g : ℕ) (t : StoredLabel) : Bool :=
  StoredLabel.rec (fun L V l => lazyAnd (smallLabelFast (P g) g L) <|
    StoredGroups.rec true (fun g' c p n _ s => Bool.rec s (lazyAnd (lazyAnd (checkClass (P g) c)
      (lazyAnd (lazyAnd (Nat.ble (Nat.succ (lanesEnd p)) (P g).ts)
        (Nat.ble (Nat.succ (lanesEnd n)) (P g).ts))
      (lazyAnd (lazyAnd (lanesBoundedCut F V c (storedLimits (P g)) true p)
        (lanesBoundedCut F V c (storedLimits (P g)) false n))
      (Nat.beq (Nat.add (lanesValueCut V c (C (P g)) true p)
          (withGroupValueFast L g false (fun v => v) (nat_lit 0)))
        (Nat.add (lanesValueCut V c (C (P g)) false n)
          (withGroupValueFast L g true (fun v => v) (nat_lit 0))))))) s) (Nat.beq g' g)) l) t

/-- `labelPasses` with the cut digits. -/
def labelPassesCut (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (s : StoredLabel) : ℕ :=
  cif lazyAnd (occursIn g s.L) (checkCutInGroup F p g s) then 1 else 0

/-! ### The coefficients -/

/-- The block of the coefficient `a` of a record, as an expression in the record and `a`. -/
def coefficientBlock (V : StoredValue) (a : ℕ) : DigitBlock :=
  withBlock V.B (shortField V.x a (nat_lit 448)) (fun b => b) ⟨1, 0, 0, 0, 0⟩

/-- The digits of a coefficient, cut out of the block of its record. The block is not written out,
see `CutDigits`. -/
def coefficientDigits (c : DigitClass) (V : StoredValue) (a : ℕ) : ℕ :=
  withBlock V.B (shortField V.x a (nat_lit 448)) (fun _ =>
    cutDigits c (coefficientBlock V a) (firstRowNamed V a) (rowCountNamed V a)) (nat_lit 0)

/-- `termProduct` with the cut digits. -/
def termProductCut (c : DigitClass) (g : ℕ) (s : Bool) (u : StoredValue × Label × ℕ) : ℕ :=
  Prod.rec (fun V v => Prod.rec (fun L a =>
    cif Nat.ble (numeratorBias c V a) (coefficientDigits c V a) then
      productFast L g s (Nat.sub (coefficientDigits c V a) (numeratorBias c V a)) 0
    else productFast L g (Bool.not s) (Nat.sub (numeratorBias c V a) (coefficientDigits c V a)) 0)
    v) u

/-- `chosenRowHolds` with the cut digits. -/
def cutRowHolds (F : ℕ → Factor) (P : PackParams) (g : ℕ) (R : ChosenRow) : Bool :=
  lazyAnd (lazyAnd (lazyAnd (checkClass P (R.row.cls g)) (Nat.ble R.row.bits P.w))
    (lazyAnd (Nat.ble R.row.lengthZ P.nz)
      (lazyAnd (Nat.ble (Nat.add P.zm (Nat.pred R.row.lengthZ)) P.nz)
        (Nat.ble (Nat.add P.em (Nat.pred R.row.lengthE)) P.nh)))) <|
  lazyAnd (factorFits F P (R.row.cls g) R.row (R.row.factor g)) (Nat.beq
    (Nat.add (chosenSum (termProductCut (R.row.cls g) g true) R.terms (R.choice g))
      (productFast R.row.sum.L g false (cofactorValue (R.row.factor g)) 0))
    (Nat.add (chosenSum (termProductCut (R.row.cls g) g false) R.terms (R.choice g))
      (productFast R.row.sum.L g true (cofactorValue (R.row.factor g)) 0)))

/-! ### The test of a file -/

/-- **The test of the labels and the rows of a file in the group `g`**, as `chosenInGroup`, with the
digits of each function cut out of their block. -/
def cutInGroup (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (S : ItemTree StoredLabel)
    (choice : ℕ → Choice) (R : List ChosenRow) (N : ℕ → ℕ) (g : ℕ) : Bool :=
  lazyAnd (Nat.beq (Nat.add (chosenSum (labelPassesCut F p g) S (choice g)) (chosenTerms g R))
      (N g))
    (List.rec true (fun R _ s => lazyAnd (lazyAnd (checkCutInGroup F p g R.row.sum)
      (cutRowHolds F₂ (p g) g R)) s) R)

end

end QED.FourLoop.GroupV.Path

end
