/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Rows

/-! # Cut numerator rows shared by the insertion and matrix certificates -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

open QED.Algebra.RatCert.Replay (DigitBlock)

noncomputable section

/-- A numerator slice and its original integral key. -/
structure Jet where
  key : Nat
  digits : DigitBlock
  start : Nat
  count : Nat

/-- Retain the numerator strips required by the denominator and the last Laurent order. -/
def Jet.num (j : Jet) (D : Den) (r : Nat) : Num :=
  .box j.digits j.start (min j.count (D.pole + r + 1))

/-- Pair the retained numerator with the row denominator. -/
def Jet.term (j : Jet) (D : Den) (r : Nat) : Term := ⟨j.key, j.num D r, D⟩

/-- The numerator slices of a row over one common denominator. -/
structure RowTarget where
  den : Den
  jets : List Jet

/-- Read the terms through Laurent order four. -/
def RowTarget.terms (t : RowTarget) : List Term :=
  t.jets.map fun j => j.term t.den 4

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
