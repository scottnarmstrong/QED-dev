/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovNumerator

/-!
# Momentum routing for the set (e) trace

Family tags in order are f3a through f3j. The line is ordered from the
incoming electron to the outgoing electron. The denominators use the
mostly-plus convention of `QED/ThreeLoopD/SetDTraceCovNumerator.lean`.
The corresponding Kira family data are in `QED/ThreeLoopE/SetECertF3hFamily.lean`
and its companion files.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace

/-- Photon tags at the six vertices in incoming-to-outgoing order. -/
@[expose] def seTracePhotonOrder (fam : Fin 10) : Fin 6 → Fin 3 :=
  ![
    ![0, 1, 0, 2, 1, 2],
    ![0, 1, 0, 2, 2, 1],
    ![0, 1, 2, 0, 1, 2],
    ![0, 1, 2, 0, 2, 1],
    ![0, 1, 1, 2, 0, 2],
    ![0, 1, 2, 1, 0, 2],
    ![0, 1, 2, 2, 0, 1],
    ![0, 1, 1, 2, 2, 0],
    ![0, 1, 2, 1, 2, 0],
    ![0, 1, 2, 2, 1, 0]] fam

/-- Denominator indices on the five internal electron segments. -/
@[expose] def seTraceSegmentOrder (fam : Fin 10) : Fin 5 → Fin 9 :=
  ![
    ![3, 4, 5, 6, 7],
    ![3, 4, 5, 6, 5],
    ![3, 4, 5, 6, 7],
    ![3, 4, 5, 6, 7],
    ![3, 4, 3, 5, 6],
    ![3, 4, 5, 6, 7],
    ![3, 4, 5, 4, 6],
    ![3, 4, 3, 5, 3],
    ![3, 4, 5, 6, 3],
    ![3, 4, 5, 4, 3]] fam

/-- Momentum coefficients in the order (k₁, k₂, k₃, p). -/
@[expose] def seTraceMomentumCoeffs (fam : Fin 10) : Fin 9 → Fin 4 → ℤ :=
  ![
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![0, -1, 0, 1], ![0, -1, -1, 1], ![0, 0, -1, 1],
      ![1, 0, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![0, -1, 0, 1], ![0, -1, -1, 1], ![1, 0, 1, 0],
      ![0, 1, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, -1, -1, 1], ![0, -1, -1, 1], ![0, 0, -1, 1],
      ![1, 1, 0, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, -1, -1, 1], ![0, -1, -1, 1], ![0, -1, 0, 1],
      ![0, 1, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, 0, -1, 1], ![0, 0, -1, 1], ![1, 1, 0, 0],
      ![0, 1, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, -1, -1, 1], ![-1, 0, -1, 1], ![0, 0, -1, 1],
      ![1, 1, 0, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, -1, -1, 1], ![0, -1, 0, 1], ![1, 0, 1, 0],
      ![0, 1, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, 0, -1, 1], ![1, 1, 0, 0], ![1, 0, 1, 0],
      ![0, 1, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, -1, -1, 1], ![-1, 0, -1, 1], ![1, 1, 0, 0],
      ![1, 0, 1, 0]],
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, 1],
      ![-1, -1, 0, 1], ![-1, -1, -1, 1], ![1, 1, 0, 0], ![1, 0, 1, 0],
      ![0, 1, 1, 0]]] fam

/-- Mass squares of the denominators at unit electron mass. -/
@[expose] def seTraceMassSq (fam : Fin 10) : Fin 9 → ℤ :=
  ![
    ![0, 0, 0, 1, 1, 1, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1, 0, 0, 0]] fam

/-- The momentum associated with a denominator. -/
@[expose] noncomputable def seTraceMomentum
    (fam : Fin 10) (k₁ k₂ k₃ : Fin 4 → ℂ) (i : Fin 9) : Fin 4 → ℂ :=
  ∑ r : Fin 4, (seTraceMomentumCoeffs fam i r : ℂ) • ![k₁, k₂, k₃, sdUnitRestMomentum] r

/-- The nine mostly-plus denominators of the specified topology. -/
@[expose] noncomputable def seTraceDen
    (fam : Fin 10) (k₁ k₂ k₃ : Fin 4 → ℂ) (i : Fin 9) : ℂ :=
  let v := seTraceMomentum fam k₁ k₂ k₃ i
  dotV v v + (seTraceMassSq fam i : ℂ)

end QED.ThreeLoopE.SetETrace
