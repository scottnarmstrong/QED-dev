/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETraceKinematics
public import QED.Algebra.Contraction

/-!
# Symmetric soft Pauli trace for set (e)

Use the unit-mass conventions of QED/ThreeLoopD/SetDTraceCovNumerator.lean.
The transfer is outgoing minus incoming. Hold the average external
momentum fixed to first order and differentiate the open-line propagators
as well as the external spin sums.
-/

public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.ThreeLoopD.SetDTrace

/-- Spin matrices in the unit-mass trace. -/
abbrev SeSpinMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- The soft Pauli functional on a vertex value and its transfer derivative.
The first argument gives the four components of the vertex at zero transfer.
The second gives its derivative, indexed by spatial direction then vertex
component. In the rest frame the weight of the undifferentiated vertex is
the sum of the two spin-projector derivatives and minus nine times the
Dirac trace. -/
@[expose] noncomputable def seCovPauliValue
    (V₀ : Fin 4 → SeSpinMatrix) (W : Fin 3 → Fin 4 → SeSpinMatrix) : ℂ :=
  let H := sdRestSpinSum
  let C := fun (a : Fin 3) (μ : Fin 4) =>
    gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ
  let Y := ∑ a : Fin 3, ∑ μ : Fin 4,
    let G := gamma a.succ
    let B := C a μ
    Matrix.trace ((-(H * B * H)) * W a μ) +
      (1 / 2 : ℂ) * Matrix.trace ((H * B * G - G * B * H) * V₀ μ)
  let T₁ := ∑ μ : Fin 4, Matrix.trace ((H * (-gammaLower μ) * H) * V₀ μ)
  (Y - 9 * T₁) / 48

/-- The undotted propagator slot, with the insertion segment repeated. -/
@[expose] def seTraceSlot (j : Fin 5) (i : Fin 6) : Fin 5 :=
  if h : i.val ≤ j.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩

/-- Denominator attached to each electron slot of a vertex diagram. -/
@[expose] noncomputable def seTraceElectronDen
    (fam : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ) (i : Fin 6) : ℂ :=
  seTraceDen fam k₁ k₂ k₃ (seTraceSegmentOrder fam (seTraceSlot j i))

/-- The Dirac numerator attached to each electron slot of a vertex diagram. -/
@[expose] noncomputable def seTraceElectronNum
    (fam : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ) (i : Fin 6) : SeSpinMatrix :=
  sdUnitNumerator (seTraceMomentum fam k₁ k₂ k₃ (seTraceSegmentOrder fam (seTraceSlot j i)))

/-- The open-line product for arbitrary electron-slot matrices. The ordered
vertices include the external photon between the two copies of segment j. -/
@[expose] noncomputable def seTraceOpenLine
    (fam : Fin 10) (j : Fin 5) (r : Fin 3 → Fin 4) (μ : Fin 4)
    (P : Fin 6 → SeSpinMatrix) : SeSpinMatrix :=
  let G := fun (i : Fin 7) =>
    if i.val = j.val + 1 then gamma μ else
      let v : Fin 6 :=
        if h : i.val < j.val + 1 then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩
      gamma (r (seTracePhotonOrder fam v))
  G 6 * (List.ofFn fun i : Fin 6 => P i * G i.castSucc).reverse.prod

/-- Contract the three photon index pairs with the mostly-plus metric. -/
@[expose] noncomputable def seTracePhotonContract
    (A : (Fin 3 → Fin 4) → SeSpinMatrix) : SeSpinMatrix :=
  ∑ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ r₃ : Fin 4,
    (sdTraceMetricSign r₁ * sdTraceMetricSign r₂ * sdTraceMetricSign r₃) • A ![r₁, r₂, r₃]

/-- The transfer coefficient for inverse-propagator differentiation,
including the minus sign from differentiating an inverse. -/
@[expose] noncomputable def seTraceDerivativeCoeff (j : Fin 5) (i : Fin 6) : ℂ :=
  if i.val ≤ j.val then 1 / 2 else -1 / 2

/-- The common denominator for the vertex and all six differentiated
terms. Each occurrence of an electron slot is counted individually. -/
@[expose] noncomputable def seCovDenominator
    (fam : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ) : ℂ :=
  let D := seTraceDen fam k₁ k₂ k₃
  D 0 * D 1 * D 2 * (∏ i : Fin 6, seTraceElectronDen fam j k₁ k₂ k₃ i) ^ 2

/-- The soft Pauli trace of one insertion with the common denominator
cleared. In a differentiated slot the rule is ∂P = -c P γ P, where
c = -1/2 on the incoming side and c = 1/2 on the outgoing side. -/
@[expose] noncomputable def seCovNumerator
    (fam : Fin 10) (j : Fin 5) (k₁ k₂ k₃ : Fin 4 → ℂ) : ℂ :=
  let D := seTraceElectronDen fam j k₁ k₂ k₃
  let N := seTraceElectronNum fam j k₁ k₂ k₃
  let V₀ := fun μ => (∏ i : Fin 6, D i) •
    seTracePhotonContract (fun r => seTraceOpenLine fam j r μ N)
  let W := fun (a : Fin 3) μ =>
    seTracePhotonContract fun r => ∑ i : Fin 6,
      (seTraceDerivativeCoeff j i * ∏ l ∈ Finset.univ.erase i, D l) •
        seTraceOpenLine fam j r μ (fun l =>
          if l = i then N l * gamma a.succ * N l else N l)
  seCovPauliValue V₀ W

end QED.ThreeLoopE.SetETrace
