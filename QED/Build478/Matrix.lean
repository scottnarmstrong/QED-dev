/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Point

/-!
# A check of the matrix images shared between the legs
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsA
noncomputable section

/-- A leading polynomial and the entries of one column, constant coefficients first. -/
structure Raw where
  e : List Int
  col : List (Nat × List Int)

/-- Evaluate the positive and negative parts of one polynomial by Horner's rule. -/
def horner (t : Nat) (xs : List Int) : (Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (Nat → Nat → Bool) → Bool)
    (fun c => c 0 0)
    (fun x _ ih c => ih fun p n =>
      Int.rec (motive := fun _ => Bool)
        (fun k => hold (Nat.add (Nat.mul p t) k) fun a => hold (Nat.mul n t) fun b => c a b)
        (fun k => hold (Nat.mul p t) fun a =>
          hold (Nat.add (Nat.mul n t) (Nat.succ k)) fun b => c a b) x) xs

/-- Coefficients of the derivative of a polynomial, constant coefficient first. -/
def derive (xs : List Int) : List Int :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun x _ ih i => Int.mul (Int.ofNat i) x :: ih (Nat.succ i)) xs.tail 1

/-- Check every sparse index and evaluation, including agreement of the two lengths. -/
def rowImages (t : Nat) (c : List (Nat × List Int)) : List (Nat × Int) → Bool :=
  List.rec (motive := fun _ => List (Nat × Int) → Bool) List.isEmpty
    (fun m _ ih xs => List.rec (motive := fun _ => Bool) false
      (fun z zs _ => and (Nat.beq m.1 z.1)
        (and (horner t m.2 fun p n => agrees p n z.2) (ih zs))) xs) c

/-- Test all leading coefficients, derivatives, indices and matrix entries at a point. -/
def images (t : Nat) (cols : List Raw) : List Image → Bool :=
  List.rec (motive := fun _ => List Image → Bool) List.isEmpty
    (fun m _ ih xs => List.rec (motive := fun _ => Bool) false
      (fun z zs _ => and (horner t m.e fun p n => agrees p n z.e)
        (and (horner t (derive m.e) fun p n => agrees p n z.f)
          (and (rowImages t m.col z.col) (ih zs)))) xs) cols

end

end QED.FourLoop.GroupV.LegsA
