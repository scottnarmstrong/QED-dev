/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.RowQuick

/-!
# Graded integer tests for a divided ordinary leg

Two unsigned words represent the two signs of a residual. Their combined digit sum
has its own bound in each column. The digit width controls reconstruction only.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB QED.FourLoop.GroupV.LegsB.Ratio
open QED.Quadrature.ComplexPanel (bindN bindZ)
open QED.Quadrature.Residual (ones)

noncomputable section

/-- Check the difference of two masked words and the residue of their sum. -/
def signedTest (w n e k bound pos neg : ℕ) : Bool :=
  bindN (Nat.mul (Nat.sub (Nat.pow 2 e) 1) (ones w n)) fun mask =>
  and (Nat.beq (Nat.add k neg) pos)
    (and (Nat.beq (Nat.land pos mask) pos)
      (and (Nat.beq (Nat.land neg mask) neg)
        (Nat.ble (Nat.mod (Nat.add pos neg) (Nat.sub (Nat.pow 2 w) 1)) bound)))

/-- Propose the two signs from the high bits of the biased word and check both proposals. -/
def grade (w n e k bound : ℕ) : Bool :=
  bindN (Nat.shiftLeft (ones w n) e) fun high =>
  bindN (Nat.add k high) fun biased =>
  bindN (Nat.land biased high) fun flags =>
  bindN (Nat.land biased (Nat.sub flags (Nat.shiftRight flags e))) fun pos =>
  signedTest w n e k bound pos (Nat.sub pos k)

/-- Verify a division by multiplication and grade the magnitude of the quotient. -/
def divide (w n e d p bound : ℕ) : Bool :=
  bindN (Nat.div p d) fun k =>
    and (Nat.beq (Nat.mul k d) p) (grade w n e k bound)

/-- Check the lead division by F and the graded division by X times F squared. -/
def finish (s : Spec) (bound : ℕ) (p r : ℤ) : Bool :=
  and (Divide.check s.w s.n s.a s.f.natAbs p.natAbs)
    (divide s.w s.n s.e (Nat.mul (Nat.pow 2 s.w) (Nat.mul s.f.natAbs s.f.natAbs))
      (Int.natAbs (Int.sub (Int.mul r s.f) (Int.mul p (Int.mul
        (Int.ofNat (Nat.mul s.Q (Nat.pow 2 s.w))) s.df)))) bound)

/-- Evaluate a column with the four accumulators and check its own bound. -/
def one (s : Spec) (U : ITree Vals) (low lowS : ℕ) (Y : List ℕ) (j : ℕ)
    (c : Col) (bound : ℕ) : Bool :=
  bindZ (val U low j) fun u => bindZ (sl U lowS j) fun du =>
  evaluate (first c.e) Y 0 0 fun E => evaluate (derL (first c.e)) Y 0 0 fun dE =>
    Quick.sum U low Y c.ent fun m =>
      finish s bound (Int.mul u E)
        (Int.add (Int.mul (Int.ofNat s.Q) (Int.mul (Int.sub du u) E))
          (Int.mul (Int.ofNat (Nat.mul s.R (Nat.pow 2 s.w))) (Int.add (Int.mul u dE) m)))

/-- Check a slice with the column number used for both the multiplier and its grade. -/
def many (s : Spec) (U : ITree Vals) (low lowS : ℕ) (Y : List ℕ)
    (b : ℕ → ℕ) (S : List Col) : ℕ → Bool :=
  List.rec (fun _ => true) (fun c _ ih j =>
    and (one s U low lowS Y j c (b j)) (ih (Nat.succ j))) S

/-- Prepare the common chart powers and check the columns starting at the given offset. -/
def part (U : ITree Vals) (S : List Col) (L : LegData) (e a : ℕ) (f df : ℤ)
    (b : ℕ → ℕ) (j : ℕ) : Bool :=
  bindZ f fun f => bindZ df fun df =>
  bindN (Nat.add L.C (Nat.mul L.R (Nat.pow 2 L.w))) fun X =>
  withPieces L.w L.σ 0 0 fun _ low => withMasks L.w L.M L.T fun ms =>
  slopeK low ms low fun lowS =>
  withFun (fun k => Nat.mul (Nat.pow X k) (Nat.pow L.Q (Nat.sub L.D k)))
    (Nat.succ L.D) 0 fun Y => many ⟨L.w, L.n, e, a, L.Q, L.R, f, df⟩ U low lowS Y b S j

/-- Dot product of integer grades and scaled component bounds. -/
def bill (b A : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i x => Nat.add x (Nat.mul (b i) (A i))

end

end QED.FourLoop.GroupV.LegsGraded
