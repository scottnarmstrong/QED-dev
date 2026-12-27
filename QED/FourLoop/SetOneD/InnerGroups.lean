/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerTerms
import Mathlib.Tactic.FinCases

/-!
# The two groups of subtraction terms

* `singleTerms`: the 16 terms in which every inner loop contains one photon;
* `bothTerms`: the 17 terms with an inner loop that contains both photons;
* `terms_split`: together these are all subtraction terms, each of them once;
* `GroupIntegrable`, `groupSum`: the integrability of the terms of a group over the electron
  parameters, and the sum of their integrals.
-/

@[expose] public section

open MeasureTheory QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The numbers of the subtraction terms in which every inner loop contains one photon, for each
class. -/
def singleTerms : Fin 8 → List ℕ :=
  ![[1, 2, 3], [1, 3], [2], [1, 3, 4], [2], [1, 2, 3], [], [2, 4, 6]]

/-- The numbers of the subtraction terms with an inner loop that contains both photons, for each
class. -/
def bothTerms : Fin 8 → List ℕ :=
  ![[], [2, 4, 5], [1, 3], [2, 5], [1, 3, 4, 5], [], [1, 2], [1, 3, 5, 7]]

/-- **The two groups contain every subtraction term of the 8 tables once.** -/
theorem terms_split (i : Fin 8) : (singleTerms i ++ bothTerms i).Perm
    ((List.range (subTerms i).length).map (· + 1)) := by
  fin_cases i <;> decide

/-- The terms with the numbers `P` are integrable over the electron parameters. -/
def GroupIntegrable (P : Fin 8 → List ℕ) : Prop :=
  ∀ i, ∀ k ∈ P i, ∀ t ∈ quadrant, ∀ s, 0 < s →
    IntegrableOn (fun α => piece (only (classTable i) k) s (t, α)) (posT 6)

/-- The sum of the integrals of the terms with the numbers `P`, with the multiplicities of the
classes, both orders of the photons and the normalization of the loops with two photons. -/
def groupSum (P : Fin 8 → List ℕ) (t : ℝ × ℝ) (s : ℝ) : ℝ :=
  1 / 96 * ∑ i, (classCount i : ℝ) * ((P i).map fun k =>
    pieceInt (only (classTable i) k) t s + pieceInt (only (classTable i) k) t.swap s).sum

end

end QED.FourLoop.QuenchedLoop.Electron
end
