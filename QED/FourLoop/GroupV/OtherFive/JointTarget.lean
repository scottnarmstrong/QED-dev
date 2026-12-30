/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointConclusion
public import QED.FourLoop.GroupV.OtherFive.JointFunctions
public import QED.FourLoop.GroupV.TraceLabels.Join

/-!
# One target and one relation table for the five sets

The traces give one polynomial per label. The joined files have a
single remainder. Its Laurent coefficients plus the final integrals
must reproduce the target through order four.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The sum for host `k` includes the terms from all five sets on that host. -/
def HostSum (num : ℕ → List ℤ) (k : Fin 17) : Prop :=
  ∀ d : ℝ, ((otherFiveTerms.filter fun κ => κ.1 = k).map fun κ =>
    Word.termLabels (Word.hostPhotons κ.1) (hostDots κ.1) d κ.2).sum =
      targetOnHost hostLabels num (fun _ => [1]) k d

/-- All traces contribute to the same target, with no set index left. -/
def Traces (num : ℕ → List ℤ) : Prop :=
  Word.IsStoredSum Word.hostPhotons hostDots otherFiveTerms
    (targetOnHost hostLabels num fun _ => [1])

/-- The seventeen host checks suffice. -/
theorem isStoredSum_otherFive {num : ℕ → List ℤ} (h : ∀ k, HostSum num k) :
    Word.IsStoredSum Word.hostPhotons hostDots otherFiveTerms
      (targetOnHost hostLabels num fun _ => [1]) :=
  fun d k => h k d

/-- With chunked target data one may skip a host with empty input and output. -/
theorem traces_of_rows {B : TargetRows.Data}
    (h : ∀ k : Fin 17, (otherFiveTerms.filter (fun κ => κ.1 = k) = [] ∧ B.B k = []) ∨
      HostSum B.coefficientsOf k) : Traces B.coefficientsOf :=
  TraceLabels.isStoredSum_of_hosts h

/-- The relations for the entire target: a combination of integrals of the hosts that tends to
zero, with the rational coefficients `order y` of the label `y` from the order `-N` through 4. -/
structure Reduction where
  N : ℕ
  order : ℕ → ℤ → ℚ
  zero : TabLimitFrom N hostLabels order

namespace Reduction

/-- The rational identity to check for every nonzero label in orders `-N` through `4`.
The shell coefficients `q` and the path rows are read from the same triples. -/
def Seam {n : ℕ} (A : Reduction) (num : ℕ → List ℤ) (D : Family n)
    (f : Fin 857 → Fin n) (c : ℕ → ℕ → ℚ) : Prop :=
  ∀ y, Relations.LabOk y → Relations.zeroLab y = false → ∀ k : ℕ, k < A.N + 5 →
    polynomialOrder (num y) ((k : ℤ) - A.N) =
      A.order y ((k : ℤ) - A.N) + ∑ i ∈ range 283,
        coefficient c i ((k : ℤ) - A.N) * D.q (f (shellSlot i)) y

end Reduction

end QED.FourLoop.GroupV.OtherFive
