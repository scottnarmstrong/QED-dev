/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointScalar
public import QED.FourLoop.GroupV.OtherFive.JointTransport
public import QED.FourLoop.GroupV.OtherFive.JointRowTests

/-!
# One set of certificates for all 478 diagrams

There is one target, one Laurent table, one readout from the closed
path and one row. This file turns the certificates into a proof about
the sum of the five limits.
-/

open Finset QED.FourLoop.Passage

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The finite checks at the joint and the two ends of the row.
The centre `v` and the error `ε` are in units of the physical coefficient. -/
structure RowCheck {n : ℕ} {D : Family n} {P : Equations D} {S : Selection P}
    (T : RowTests S) (c : ℕ → ℕ → ℚ) (v ε : ℚ) where
  δ : ℚ
  joint : JointAtOne T.r T.r' T.first.l S.G δ
  η : Fin 857 → ℚ
  β : Fin 857 → ℚ
  weight : ∀ i, |T.first.weight i - ∑ k ∈ range 283 with shellSlot k = i, c k 0| ≤ η i
  value : ∀ i, η i ≠ 0 → |S.G 0 i| ≤ β i
  error : ∑ i, η i * β i + T.first.ε + δ + (T.last.ε + T.last.radius) +
    |T.last.u - 196608 * v| ≤ 196608 * ε

/-- The full numerical statement, derived from the row checks. -/
theorem RowCheck.near {n : ℕ} {D : Family n} {P : Equations D} {S : Selection P}
    {T : RowTests S} {c : ℕ → ℕ → ℚ} {v ε : ℚ} (C : RowCheck T c v ε)
    (sol : Solution S.e S.m S.G) :
    |∑ k ∈ range 283, (c k 0 : ℝ) * S.G 0 (shellSlot k) - (196608 : ℚ) * v| ≤
      ((196608 * ε : ℚ) : ℝ) := by
  rw [← Rat.cast_mul]
  exact row_near sol S.continuous (range 283) shellSlot (fun k => c k 0) T.first T.last
    C.joint C.weight C.value C.error

/-- Data for the method using the differential equations. There is no field
asserting a numerical inequality about the diagrams or the transported sum. -/
structure Data (v ε : ℚ) where
  D : Family 857
  powers : ∀ i, D.power i = degree i
  c : ℕ → ℕ → ℚ
  reduced : Reduced D c
  path : Equations D
  tests : RowTests (Selection.direct path powers)
  check : RowCheck tests c v ε

namespace Data

variable {v ε : ℚ} (H : Data v ε)

/-- The row tests and the verified equations give just the one numerical estimate. -/
theorem scalar : ScalarBound H.D.value H.c v ε :=
  H.check.near (Selection.direct H.path H.powers).solution

include H

/-- One inequality for the five existing limits. -/
theorem near : |fiveLimits - v| ≤ ε := H.reduced.near H.scalar

/-- The same conclusion directly on the diagrams. -/
theorem otherFiveSets :
    (∃ a, IsOtherFiveSetsCoefficient a) ∧
      ∀ a : ℝ, IsOtherFiveSetsCoefficient a → |a - v| ≤ ε := by
  refine ⟨⟨fiveLimits, fiveLimits_spec⟩, fun a ha => ?_⟩
  rw [ha.unique fiveLimits_spec]
  exact H.near

end Data

end QED.FourLoop.GroupV.OtherFive
