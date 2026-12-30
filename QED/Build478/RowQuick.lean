/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.Build478.Ratio

/-!
# Four natural accumulators for ordinary legs
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB.Ratio.Quick

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.Quadrature.ComplexPanel (bindN bindZ)

noncomputable section

/-- Evaluate and accumulate the signed products with delayed correction for the common offset. -/
def add (U : ITree Vals) (low : ℕ) (Y : List ℕ) (es : List (ℕ × List (List ℤ))) :
    ℕ → ℕ → ℕ → ℕ → Four → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Four → Bool) (fun p n a b c => c p n a b)
    (fun e _ ih p n a b c =>
      bindN (at' low (logOf 0 (U.get e.1).u).1 0) fun u =>
        evaluate (first e.2) Y e.1 e.1 fun m => tagged e.1 m fun m =>
          sparse low [u] [m] p n a b fun p n a b => ih p n a b c) es

/-- Remove the offset once after all the multiplications. -/
def sum (U : ITree Vals) (low : ℕ) (Y : List ℕ) (es : List (ℕ × List (List ℤ)))
    (c : ℤ → Bool) : Bool :=
  add U low Y es 0 0 0 0 fun p n a b =>
    bindZ (Int.subNatNat (Nat.add p (Nat.mul low b)) (Nat.add n (Nat.mul low a))) c

/-- One check with the product and the original residual evaluated at the radix. -/
def one (s : Spec) (U : ITree Vals) (low lowS : ℕ) (Y : List ℕ) (j : ℕ) (c : Col) : Bool :=
  bindZ (val U low j) fun u => bindZ (sl U lowS j) fun du =>
  evaluate (first c.e) Y 0 0 fun E => evaluate (derL (first c.e)) Y 0 0 fun dE =>
    sum U low Y c.ent fun m =>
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

end QED.FourLoop.GroupV.LegsB.Ratio.Quick
