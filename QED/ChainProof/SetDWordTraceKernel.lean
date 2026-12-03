/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
public import QED.ChainProof.SetDWardParamWardExpansion
public import QED.ChainProof.SetDWardWordIntegral

/-!
# The massless-photon set (d) model kernel at unit mass

The ordering terms use the same coefficients, directional derivative and spin
words as `QED/ChainProof/SetDPauliValue.lean`, evaluated at loop momenta.
-/

public section

namespace QED.ChainProof.SetDWordTrace

open QED.ChainProof.SetDWard QED.TwoLoop.PauliZero
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection sdMatrixWord)

/-- One ordering of the unit-charge, unit-mass soft tensor before parametric integration. -/
@[expose] noncomputable def sdPhysicalSoftKernel (o : Bool) (g : Fin 3)
    (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ρ => Matrix.of fun α β =>
    sdSoftVertexNorm 1 * ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
      ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
        ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
          sdParamWordKernel o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
            false (some bump) j (sdParamSpinPairs a b)
            ((∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false) *
              sdParamSpinCoeff (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
                (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β a b) ℓ

/-- The soft tensor kernel in model coordinates, summed over all six orderings. -/
@[expose] noncomputable def sdPhysicalSoftKernelSum (ℓ : Fin 3 → Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ o : Bool, ∑ g : Fin 3, sdPhysicalSoftKernel o g ℓ

/-- At fixed photon indices and loop insertion, matrix products contract the two spin sums. -/
theorem sdPhysicalSoftKernel_eq_matrixWord (o : Bool) (g : Fin 3)
    (ℓ : Fin 3 → Fin 4 → ℝ) (μ ρ α β : Fin 4) :
    sdPhysicalSoftKernel o g ℓ μ ρ α β =
      sdSoftVertexNorm 1 * ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          sdMatrixWord (fun i => Dirac.gamma (![u₀, u₁, u₂] i))
            (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.gamma μ)) α β
            (∏ i, sdParamPhotonFactor ![u₀, u₁, u₂] i false)
            (sdParamWordMatrices o g 0 1 1 0 (restMomentum 1) 0 (sdRaisedDirection ρ)
              false (some bump) j ℓ) := by
  simp only [sdPhysicalSoftKernel, Matrix.of_apply, sd_paramMatrixWord_eq_atoms]

/-- At unit charge the common vertex normalization is imaginary and contains the loop measure. -/
theorem sdWordTrace_softVertexNorm :
    sdSoftVertexNorm 1 = -Complex.I / ((2 * Real.pi : ℝ) : ℂ) ^ 12 := by
  have h₇ : Complex.I ^ 7 = -Complex.I := by
    rw [show (7 : ℕ) = 4 + 3 by decide, pow_add, Complex.I_pow_four, Complex.I_pow_three, one_mul]
  have h₉ : (-Complex.I) ^ 9 = -Complex.I := by
    calc
      (-Complex.I) ^ 9 = ((-Complex.I) ^ 2) ^ 4 * (-Complex.I) := by
        rw [← pow_mul, ← pow_succ]
      _ = -Complex.I := by rw [neg_sq, Complex.I_sq]; norm_num
  have hs : (-Complex.I) * (-Complex.I) = -1 := by
    rw [← pow_two, neg_sq, Complex.I_sq]
  simp only [sdSoftVertexNorm, Complex.ofReal_one, Complex.ofReal_pow, div_eq_mul_inv,
    mul_one, Complex.inv_I, one_mul, neg_neg, h₇, h₉, hs]
  change Complex.I * ((((2 * Real.pi : ℝ) : ℂ) ^ 12)⁻¹ * (-1)) =
    -Complex.I * (((2 * Real.pi : ℝ) : ℂ) ^ 12)⁻¹
  ring

end QED.ChainProof.SetDWordTrace
