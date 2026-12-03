/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWordTraceKernel
public import QED.ThreeLoopD.SetDTraceCovNumerator
import QED.Algebra.SandwichReduction
import QED.ThreeLoopD.SetDTraceCovReverse

/-!
# Matrix identities for the set (d) word projection

The two product-rule terms combine into a Dirac insertion. Chirality changes
the closed-loop momentum signs, and the transpose in an appropriate Dirac
basis reverses the open product.
-/

public section

namespace QED.ChainProof.SetDWordTrace

open Matrix QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace
open QED.ChainProof.SetDNest QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.TwoLoop.Bridge QED.TwoLoop.PauliZero

private abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ

/-- The complex trace numerator on a real momentum is the model numerator at unit mass. -/
theorem sdWordTrace_cast_numerator (v : Fin 4 → ℝ) :
    sdUnitNumerator (Complex.ofReal ∘ v) = electronNumerator 1 v := by
  simp only [sdUnitNumerator, electronNumerator, slashV, slash, Minkowski.lower,
    Complex.ofReal_one, one_smul, Complex.ofReal_sum, Complex.ofReal_mul, Function.comp_apply]

private theorem raised_dot (v : Fin 4 → ℝ) (ρ : Fin 4) :
    Minkowski.dot v (sdRaisedDirection ρ) = v ρ := by
  rw [Minkowski.dot_comm, Minkowski.dot_eq_sum_lower]
  have h : Minkowski.lower (sdRaisedDirection ρ) = Pi.single ρ 1 := by
    funext j
    rw [Minkowski.lower_eq]
    fin_cases ρ <;> fin_cases j <;> simp [sdRaisedDirection, Minkowski.metric]
  rw [h]
  simp [Pi.single_apply, ite_mul]

private theorem numerator_sandwich (v : Fin 4 → ℝ) (ρ : Fin 4) :
    electronNumerator 1 v * gamma ρ * electronNumerator 1 v =
      (propDenom 1 0 v) • gamma ρ + (2 * (v ρ : ℂ)) • electronNumerator 1 v := by
  let S := slash v
  let G := gamma ρ
  let t : ℂ := 2 * (v ρ : ℂ)
  let d : ℂ := Minkowski.dot v v
  have hc : S * G + G * S = (-t) • (1 : Spin) := by
    simpa [S, G, t, add_comm, Complex.ofReal_mul] using gamma_slash_anticomm ρ v
  have hsq : S * S = (-d) • (1 : Spin) := by
    have h : S * S + S * S = (-(2 : ℂ) * d) • (1 : Spin) := by
      simpa [S, d, Complex.ofReal_mul] using slash_anticomm v v
    calc
      S * S = (1 / 2 : ℂ) • (S * S + S * S) := by module
      _ = (-d) • (1 : Spin) := by rw [h, smul_smul]; congr 1; ring
  have hSG : S * G = (-t) • (1 : Spin) - G * S := eq_sub_of_add_eq hc
  have htriple : S * G * S = (-t) • S + d • G := by
    calc
      S * G * S = ((-t) • (1 : Spin) - G * S) * S := by rw [hSG]
      _ = (-t) • S + d • G := by
        simp [Matrix.sub_mul, Matrix.mul_assoc, hsq]
  have hd : propDenom 1 0 v = d + 1 := by
    simp [propDenom, d]
  rw [hd]
  simp only [electronNumerator, Complex.ofReal_one, one_smul]
  change (1 - S) * G * (1 - S) = (d + 1) • G + t • (1 - S)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, htriple]
  rw [show G * S = (-t) • (1 : Spin) - S * G from eq_sub_of_add_eq (by rwa [add_comm])]
  module

/-- An undifferentiated closed slot contributes the unit numerator and one reciprocal. -/
theorem sdWordTrace_paramSlot_other (v : Fin 4 → ℝ) (ρ : Fin 4) (g : Fin 3)
    (bump : Bool) (j i : Fin 4) (h : i ≠ j) :
    sdParamSlotMatrix 1 0 (sdRaisedDirection ρ) v false g (some bump) j i =
      (propDenom 1 0 v)⁻¹ • electronNumerator 1 v := by
  ext a b
  simp [sdParamSlotMatrix, sdParamSlotNumerator, sdParamMask, h]

/-- At the differentiated slot the two terms give the negative Dirac sandwich. -/
theorem sdWordTrace_paramSlot_insert (v : Fin 4 → ℝ) (ρ : Fin 4) (g : Fin 3)
    (j : Fin 4) (hD : propDenom 1 0 v ≠ 0) :
    sdParamSlotMatrix 1 0 (sdRaisedDirection ρ) v false g (some false) j j +
      sdParamSlotMatrix 1 0 (sdRaisedDirection ρ) v false g (some true) j j =
        -((propDenom 1 0 v)⁻¹ * (propDenom 1 0 v)⁻¹) •
          (electronNumerator 1 v * gamma ρ * electronNumerator 1 v) := by
  rw [numerator_sandwich]
  ext a b
  simp [sdParamSlotMatrix, sdParamSlotNumerator, sdParamMask, sd_slash_raisedDirection,
    raised_dot, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

private def flip (A : Spin) : Spin :=
  Matrix.diagonal ![(-1 : ℂ), -1, 1, 1] * A * Matrix.diagonal ![(-1 : ℂ), -1, 1, 1]

private theorem flip_mul (A B : Spin) : flip (A * B) = flip A * flip B := by
  unfold flip
  simp only [Matrix.mul_assoc, chirality_mul_chirality_mul]

private theorem flip_trace (A : Spin) : (flip A).trace = A.trace := by
  rw [flip, Matrix.trace_mul_comm, ← Matrix.mul_assoc, chirality_mul_chirality, Matrix.one_mul]

private theorem flip_neg (A : Spin) : flip (-A) = -flip A := by
  simp [flip]

private theorem flip_sub (A B : Spin) : flip (A - B) = flip A - flip B := by
  simp [flip, Matrix.mul_sub, Matrix.sub_mul]

private theorem flip_gamma (i : Fin 4) : flip (gamma i) = -gamma i := by
  rw [flip, chirality_mul_gamma, Matrix.neg_mul, Matrix.mul_assoc, chirality_mul_chirality,
    Matrix.mul_one]

private theorem flip_slashV (v : Fin 4 → ℂ) : flip (slashV v) = -slashV v := by
  simp only [slashV, flip, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (flip_gamma i)

private theorem flip_numerator (v : Fin 4 → ℂ) :
    flip (sdUnitNumerator v) = sdUnitNumerator (-v) := by
  rw [sdUnitNumerator, sdUnitNumerator, flip_sub, flip_slashV, sdTraceSlash_neg]
  have h : flip 1 = 1 := by rw [flip, Matrix.mul_one, chirality_mul_chirality]
  rw [h]

private def reverseSpin (A : Spin) : Spin := flip (sdTraceChargeTranspose A)

private theorem reverseSpin_mul (A B : Spin) :
    reverseSpin (A * B) = reverseSpin B * reverseSpin A := by
  rw [reverseSpin, sdTraceChargeTranspose_mul, flip_mul]
  rfl

private theorem reverseSpin_trace (A : Spin) : (reverseSpin A).trace = A.trace := by
  rw [reverseSpin, flip_trace, sdTraceChargeTranspose_trace]

private theorem reverseSpin_gamma (i : Fin 4) : reverseSpin (gamma i) = gamma i := by
  rw [reverseSpin, sdTraceChargeTranspose_gamma, flip_neg, flip_gamma, neg_neg]

private theorem reverseSpin_numerator (v : Fin 4 → ℂ) :
    reverseSpin (sdUnitNumerator v) = sdUnitNumerator v := by
  rw [reverseSpin, sdTraceChargeTranspose_numerator, flip_numerator, neg_neg]

private theorem reverseSpin_sub (A B : Spin) :
    reverseSpin (A - B) = reverseSpin A - reverseSpin B := by
  simp [reverseSpin, sdTraceChargeTranspose, Matrix.transpose_sub, Matrix.mul_sub,
    Matrix.sub_mul, flip_sub]

private theorem reverseSpin_neg (A : Spin) : reverseSpin (-A) = -reverseSpin A := by
  simp [reverseSpin, sdTraceChargeTranspose, flip_neg]

private theorem gammaLower_spatial (ρ : Fin 4) (hρ : ρ ≠ 0) : gammaLower ρ = gamma ρ := by
  rw [gammaLower_eq]
  fin_cases ρ <;> simp_all

private theorem reverseSpin_weight (u ρ : Fin 4) (hu : u ≠ 0) (hρ : ρ ≠ 0) :
    reverseSpin (sdCovRestWeight u ρ) = -sdCovRestWeight u ρ := by
  have hn : reverseSpin sdRestSpinSum = sdRestSpinSum := by
    have h : sdRestSpinSum = sdUnitNumerator sdUnitRestMomentum := by
      rw [sdRestSpinSum, sdUnitNumerator, slashV]
      simp [sdUnitRestMomentum, Minkowski.metric, Fin.sum_univ_four, sub_eq_add_neg]
    rw [h, reverseSpin_numerator]
  simp only [sdCovRestWeight_spatial u ρ hu hρ, sdRestCommutator, gammaLower_spatial ρ hρ,
    reverseSpin_neg, reverseSpin_mul, hn, reverseSpin_sub, reverseSpin_gamma, neg_neg,
    Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, neg_sub]

/-- Reversing the open word changes the sign of its trace against a spatial projector weight. -/
theorem sdWordTrace_open_reverse (x y : Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) (hu : u ≠ 0) (hρ : ρ ≠ 0) :
    (gamma (a 0) * sdUnitNumerator (sdUnitRestMomentum - x) *
      gamma (a 1) * sdUnitNumerator (sdUnitRestMomentum - x - y) * gamma (a 2) *
      sdCovRestWeight u ρ).trace =
      -(sdTraceOpen x y a * sdCovRestWeight u ρ).trace := by
  conv_lhs => rw [← reverseSpin_trace]
  simp only [reverseSpin_mul, reverseSpin_gamma, reverseSpin_numerator,
    reverseSpin_weight u ρ hu hρ, Matrix.neg_mul, Matrix.trace_neg, sdTraceOpen,
    Matrix.mul_assoc]
  congr 1
  simpa only [sdTraceOpen, Matrix.mul_assoc] using
    Matrix.trace_mul_comm (sdCovRestWeight u ρ) (sdTraceOpen x y a)

/-- Simultaneous reversal of all closed momenta changes the sign of the inserted trace. -/
theorem sdWordTrace_closed_flip (V : Fin 4 → Fin 4 → ℂ)
    (a : Fin 3 → Fin 4) (u ρ j : Fin 4) :
    let G (i : Fin 3) := gamma (a i)
    let B (i : Fin 4) :=
      let A := sdUnitNumerator (-V i)
      if i = j then A * gamma u * A else A
    let C (i : Fin 4) :=
      let A := sdUnitNumerator (V i)
      if i = j then A * gamma u * A else A
    (gamma ρ * B 0 * G 0 * B 1 * G 1 * B 2 * G 2 * B 3).trace =
      -(gamma ρ * C 0 * G 0 * C 1 * G 1 * C 2 * G 2 * C 3).trace := by
  intro G B C
  have hb (i : Fin 4) : flip (B i) = if i = j then -C i else C i := by
    by_cases h : i = j <;>
      simp [B, C, h, flip_mul, flip_gamma, flip_numerator]
  have hg (i : Fin 3) : flip (G i) = -G i := flip_gamma (a i)
  conv_lhs => rw [← flip_trace]
  simp only [flip_mul, flip_gamma, hg, hb]
  fin_cases j <;> simp [Matrix.trace_neg]

end QED.ChainProof.SetDWordTrace
