/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.Divide
public import QED.Build478.Cache

/-!
# Ordinary polynomial legs with a common divisor

All function orders are zero. Take one polynomial per function and one leading polynomial per
column. The common divisor is supplied with its derivative, evaluated at the radix.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindZ)

noncomputable section

/-- Radix, windows and chart of the ordinary leg. -/
structure Spec where
  w : ℕ
  n : ℕ
  e : ℕ
  a : ℕ
  Q : ℕ
  R : ℕ
  f : ℤ
  df : ℤ

/-- Check division of the lead product by F and division of the adjusted residual by X F². -/
def finish (s : Spec) (p r : ℤ) : Bool :=
  and (Divide.check s.w s.n s.a s.f.natAbs p.natAbs)
    (Divide.check s.w s.n s.e (Nat.mul (Nat.pow 2 s.w) (Nat.mul s.f.natAbs s.f.natAbs))
      (Int.natAbs (Int.sub (Int.mul r s.f) (Int.mul p (Int.mul
        (Int.ofNat (Nat.mul s.Q (Nat.pow 2 s.w))) s.df)))))

/-- Read the first wide value, with the offset removed. -/
def val (U : ITree Vals) (low i : ℕ) : ℤ :=
  Int.subNatNat (at' low (logOf 0 (U.get i).u).1 0) low

/-- Read the first wide slope, with the slope of the offset removed. -/
def sl (U : ITree Vals) (lowS i : ℕ) : ℤ :=
  Int.subNatNat (at' lowS (logOf 0 (U.get i).u).2 0) lowS

/-- Read the constant order of an entry. -/
def first (l : List (List ℤ)) : List ℤ := at' [] l 0

/-- Evaluate the sum of products in the column, with the factors read from the tree. -/
def accum (U : ITree Vals) (low : ℕ) (Y : List ℕ) (es : List (ℕ × List (List ℤ))) :
    ℤ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => ℤ → (ℤ → Bool) → Bool) (fun z c => c z) (fun e _ ih z c =>
    bindZ (val U low e.1) fun u => evaluate (first e.2) Y e.1 e.1 fun m =>
      tagged e.1 m fun m => bindZ (Int.add z (Int.mul u m)) fun t => ih t c) es

/-- One check with the product and the original residual evaluated at the radix. -/
def one (s : Spec) (U : ITree Vals) (low lowS : ℕ) (Y : List ℕ) (j : ℕ) (c : Col) : Bool :=
  bindZ (val U low j) fun u => bindZ (sl U lowS j) fun du =>
  evaluate (first c.e) Y 0 0 fun E => evaluate (derL (first c.e)) Y 0 0 fun dE =>
    accum U low Y c.ent 0 fun m =>
      finish s (Int.mul u E) (Int.add (Int.mul (Int.ofNat s.Q) (Int.mul (Int.sub du u) E))
        (Int.mul (Int.ofNat (Nat.mul s.R (Nat.pow 2 s.w))) (Int.add (Int.mul u dE) m)))

/-- Test a consecutive run of columns on one chart. -/
def many (s : Spec) (U : ITree Vals) (low lowS : ℕ) (Y : List ℕ) (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j =>
    and (one s U low lowS Y j c) (ih (Nat.succ j))) S

/-- Finite chart with affine powers shared between columns. -/
def part (U : ITree Vals) (S : List Col) (L : LegData) (e a : ℕ) (f df : ℤ) (j : ℕ) : Bool :=
  bindZ f fun f => bindZ df fun df =>
  bindN (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) fun X =>
  withPieces L.w L.σ 0 0 fun _ low => withMasks L.w L.M L.T fun ms =>
  slopeK low ms low fun lowS =>
  withFun (fun k => Nat.mul (Nat.pow X k) (Nat.pow L.Q (Nat.sub L.D k)))
    (Nat.succ L.D) 0 fun Y => many ⟨L.w, L.n, e, a, L.Q, L.R, f, df⟩ U low lowS Y S j

end

end QED.FourLoop.GroupV.LegsB.Ratio
