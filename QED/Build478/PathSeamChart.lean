/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Records

/-! # Transfer of exact stored values between checked factor charts -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open QED.Algebra.RatCert.Replay

noncomputable section

/-- Agreement of the two banks on a chart transfers its polynomial checks. -/
theorem chartOfAgreement {A B : Bank} {F : Nat → Factor} {c c' : Nat → Nat}
    (old : Chart A F c)
    (agree : ∀ i < 64, (B.f (c' i)).pol = (A.f (c i)).pol) : Chart B F c' :=
  fun i hi => (agree i hi).trans (old i hi)

/-- Two checked charts for a stored value give the same exact integral value. -/
theorem knownOnChart {A B : Bank} {F : Nat → Factor} {c c' : Nat → Nat}
    {k : Nat} {v : StoredValue} (old : Chart A F c) (new : Chart B F c')
    (h : Known A k (record c unit v)) : Known B k (record c' unit v) := by
  refine h.mono fun d z he => he.trans ?_
  rw [value_record old, value_record new]
  simp [unit, Den.pol, atDZ]

/-- Agreement on an initial segment extends by one checked entry. -/
theorem agreeSucc {P : Nat → Prop} {n : Nat} (init : ∀ i < n, P i) (last : P n) :
    ∀ i < n + 1, P i := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
  · exact init i h
  · exact last

/-- The segment of length zero has no entries. -/
theorem agreeZero (P : Nat → Prop) : ∀ i < 0, P i := fun i h => (Nat.not_lt_zero i h).elim

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
