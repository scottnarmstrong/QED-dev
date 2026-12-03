/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
import QED.ChainProof.SetDModelMassKernel
import QED.TwoLoop.MassScalingBasic

/-!
# Mass independence of the equal-mass set (d) model value

The scaling of the tensor is obtained term by term from the physical Ward
word. The rest-frame Pauli projector supplies the compensating mass factor.
-/

public section

open Complex Matrix
open QED.ChainProof.SetDPauli
open QED.TwoLoop.PauliZero (restMomentum)
open QED.TwoLoop.MassScaling (electronNumerator_smul restMomentum_smul lower_smul)
open QED.TwoLoop.Bridge (electronNumerator)
open QED.Dirac (gammaLower slash)

namespace QED.ChainProof.SetDModel

private theorem scale_softTensor {m : ℝ} (hm : 0 < m) (μ ρ : Fin 4) :
    sdPhysicalSoftTensor 1 m m 0 μ ρ = (m : ℂ)⁻¹ • sdPhysicalSoftTensor 1 1 1 0 μ ρ := by
  ext a b
  simp only [sdPhysicalSoftTensor, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    sdModel_physicalWord_scale hm, ← Finset.mul_sum]
  ring

private noncomputable def directionBlock (r : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let p := restMomentum r
  let N := electronNumerator r p
  let B := ((r : ℂ) * (4 * (r : ℂ) ^ 2)) • gammaLower ρ +
    (-(2 * (r : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)
  let C := (-(2 * (r : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) •
    (1 : Matrix (Fin 4) (Fin 4) ℂ)
  Neg.neg (N * B * slash u) + N * C * N

private theorem scale_directionBlock (m : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    directionBlock m u ρ = (m : ℂ) ^ 4 • directionBlock 1 u ρ := by
  let p := restMomentum 1
  let N := electronNumerator 1 p
  have hp : restMomentum m = m • p := by
    simpa only [p, mul_one] using restMomentum_smul m 1
  have hN : electronNumerator m (restMomentum m) = (m : ℂ) • N := by
    rw [hp]
    simpa only [N, mul_one] using electronNumerator_smul m 1 p
  have hpp : restMomentum m + restMomentum m = m • (p + p) := by
    rw [hp, smul_add]
  have hleft :
      ((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
        (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      (m : ℂ) ^ 3 •
        (((1 : ℂ) * (4 * (1 : ℂ) ^ 2)) • gammaLower ρ +
          (-(2 * (1 : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [hpp, lower_smul]
    simp only [ofReal_mul, smul_add, smul_smul]
    congr 2 <;> ring
  have hright :
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      (m : ℂ) ^ 2 •
        ((-(2 * (1 : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [smul_smul]
    congr 1
    ring
  unfold directionBlock
  dsimp only
  rw [hleft, hright, hN]
  conv_rhs => rw [smul_add, smul_neg]
  simp only [p, N, ofReal_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 2
  ring

private theorem scale_directionalProjection {m : ℝ} (hm : 0 < m) (u : Fin 4 → ℝ)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    derivativePauliValueDir 1 m u (fun μ ρ => (m : ℂ)⁻¹ • W μ ρ) =
      derivativePauliValueDir 1 1 u W := by
  let T (ρ : Fin 4) := ∑ μ, (-(Minkowski.lower u μ : ℂ)) • W μ ρ
  have hT (ρ : Fin 4) :
      (∑ μ, (-(Minkowski.lower u μ : ℂ)) • ((m : ℂ)⁻¹ • W μ ρ)) =
        (m : ℂ)⁻¹ • T ρ := by
    simp only [T, Finset.smul_sum, smul_smul, mul_comm]
  change ((m : ℂ) * ∑ ρ, trace ((∑ μ, (-(Minkowski.lower u μ : ℂ)) •
      ((m : ℂ)⁻¹ • W μ ρ)) * directionBlock m u ρ)) / ((1 : ℂ) * (4 * (m : ℂ)^2)^2) =
    ((1 : ℂ) * ∑ ρ, trace (T ρ * directionBlock 1 u ρ)) / ((1 : ℂ) * (4 * (1 : ℂ)^2)^2)
  simp only [hT]
  simp only [scale_directionBlock m u, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, trace_smul, smul_eq_mul, ← Finset.mul_sum]
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  field_simp

/-- At equal positive masses the massless-photon set (d) Pauli value is dimensionless. -/
theorem ainf_mass_scaling {m : ℝ} (hm : 0 < m) :
    Ainf (m := m) m = Ainf (m := 1) 1 := by
  have h :
      sdPhysicalSoftTensor 1 m m 0 =
        fun μ ρ => (m : ℂ)⁻¹ • sdPhysicalSoftTensor 1 1 1 0 μ ρ := by
    funext μ ρ
    exact scale_softTensor hm μ ρ
  simp only [Ainf, h, covariantPauliValue, scale_directionalProjection hm]

end QED.ChainProof.SetDModel
