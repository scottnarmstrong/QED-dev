/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid

/-!
# The parts of the Euclidean form of the light-by-light value

The statement `LblEuclidForm` is split into a power-counting lemma (`PartSoft`), the passage from
the parametric values to Euclidean momentum integrals (`PartContour`), the closed loop integral
(`PartLoop`) and the matrix algebra of the model words (`PartAlgebra`). These are definitions only.
-/

@[expose] public section

open MeasureTheory Set Matrix Complex
open QED.ThreeLoopD.SetDTrace QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.Integration.LoopWick (wickArg)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.TotalProof.Lbl

/-! ### Part 1 (soft): a massless electron line costs nothing when the rest varies slowly -/

/-- A massless line next to a slowly varying integrable function. -/
def PartSoft : Prop := ∀ {F : Type} [MeasurableSpace F] (ν : Measure F) [SFinite ν]
    (G : (Fin 4 → ℝ) × F → ℝ) (C : ℝ), Measurable G → (∀ q, 0 ≤ G q) →
    (∀ (k h : Fin 4 → ℝ) (z : F), ‖h‖ ≤ 1 → G (k + h, z) ≤ C * G (k, z)) →
    Integrable G (volume.prod ν) → Integrable (fun q => G q * (1 + (sqE q.1)⁻¹)) (volume.prod ν)

/-! ### Part 2 (contour): the parametric value is the Euclidean momentum integral -/

/-- Denominator of line `i` at Euclidean loop momenta, offset `(e i, 0, 0, 0)` in Minkowski form. -/
noncomputable def lineE {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  (sqE (fun μ => ∑ s, a i s * ℓ s μ) + M i ^ 2 - e i ^ 2 : ℝ) -
    2 * I * e i * (∑ s, a i s * ℓ s 0 : ℝ)
/-- The parametric value of a word is its Euclidean momentum integral. -/
def PartContour : Prop := ∀ {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ) (e M : Fin (n + 1) → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ), P.totalDegree + 4 * L < 2 * (n + 1) →
    (∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0) →
    (∀ i, e i ^ 2 ≤ M i ^ 2) → (∃ i, e i ^ 2 < M i ^ 2) →
    (∀ i, e i ^ 2 = M i ^ 2 → ∃ s, a i s ≠ 0) →
    Integrable (fun ℓ : Fin L → Fin 4 → ℝ => ‖MvPolynomial.eval (wickArg ℓ) P‖ *
      ∏ i, ((lineE a e M i ℓ).re)⁻¹) →
    Integrable (fun ℓ : Fin L → Fin 4 → ℝ => MvPolynomial.eval (wickArg ℓ) P *
      ∏ i, (lineE a e M i ℓ)⁻¹) ∧
    pvL a (fun i => ![e i, 0, 0, 0]) M P =
      I ^ L * ∫ ℓ : Fin L → Fin 4 → ℝ, MvPolynomial.eval (wickArg ℓ) P * ∏ i, (lineE a e M i ℓ)⁻¹

/-! ### Part 3 (loop): the closed loop integral -/

/-- The momenta of the three loop lines relative to `L`. -/
def loopBase (k₁ k₃ : Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ := ![0, k₁, k₃]
/-- The loop integrand of one order and slot. -/
noncomputable def loopRaw (σ : Fin 6) (j : Fin 4) (k₁ k₃ L : Fin 4 → ℝ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  loopWord (loopVertex σ j a u ρ) (fun i => numE 1 (castE (L + loopBase k₁ k₃ (loopLine σ j i)))) *
    ((∏ i, (1 + sqE (L + loopBase k₁ k₃ (loopLine σ j i))) : ℝ) : ℂ)⁻¹
/-- The closed loop integral of one order and slot. -/
def PartLoop : Prop := ∀ (σ : Fin 6) (j : Fin 4) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4), Integrable (fun L => loopRaw σ j k₁ k₃ L a u ρ) ∧
    ∫ L, loopRaw σ j k₁ k₃ L a u ρ =
      (Real.pi : ℂ) ^ 2 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), loopTerm σ j k₁ k₃ x y a u ρ

/-! ### Part 4 (algebra): the model words of one order at a Wick point -/

/-- The value at a Wick point of the word behind `sdParamWordValue` (rest momentum, no transfer). -/
noncomputable def wordE (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ρ : Fin 4) (bump : Bool)
    (j : Fin 4) (rs : Fin 9 → Fin 4 × Fin 4) (K : ℂ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  let α := sdParamAlpha o g
  let e : Fin 9 → ℝ := ![0, 0, 0, m, m, 0, 0, 0, 0]
  let M := sdParamMasses γ m 1
  MvPolynomial.eval (wickArg ℓ) (sdProductPoly α (sdParamOffsets g (restMomentum m) 0)
      (sdParamWordPoly m 1 (sdRaisedDirection ρ) false g (some bump) j rs) K) *
    (∏ i, (lineE α e M i ℓ)⁻¹) * (if bump then (lineE α e M (j.natAdd 5) ℓ)⁻¹ else 1)
/-- The order `σ` of a model orientation and gap (as `SetDWordTrace.sdWordTraceSigma`). -/
def sigmaOf (o : Bool) (g : Fin 3) : Fin 6 := (if o then ![2, 1, 5] else ![0, 3, 4]) g
/-- The projected model words of one order at a Wick point. -/
def PartAlgebra : Prop := ∀ (o : Bool) (g : Fin 3) (γ : Fin 3 → ℝ) (m : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ),
    0 < m → (∀ i, 0 < γ i) → ℓ 0 ≠ 0 → ℓ 0 + ℓ 1 ≠ 0 →
    covariantPauliValue 1 m (fun μ ρ => Matrix.of fun α β =>
      ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
            wordE o g γ m ρ bump j (sdParamSpinPairs a b)
              ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
                sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                  (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b) ℓ) =
    1 / (48 * m) * (1 / ((sqE (ℓ 0) + γ 0 ^ 2) * (sqE (ℓ 1) + γ 1 ^ 2) *
        (sqE (ℓ 0 + ℓ 1) + γ 2 ^ 2)) : ℝ) *
      ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, electronLine m (ℓ 0) (ℓ 0 + ℓ 1) a u ρ *
        (sdTraceRouteSign (sigmaOf o g) * ((sdTraceActiveSlots (sigmaOf o g)).map fun j =>
          loopRaw (sigmaOf o g) j (ℓ 0) (ℓ 0 + ℓ 1)
            (if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2) a u ρ).sum)

end QED.TotalProof.Lbl

end
