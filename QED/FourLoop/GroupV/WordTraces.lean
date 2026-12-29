/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordMatrices
import Mathlib.Tactic.NoncommRing

/-!
# The traces at `d = 4`

* `factorMatrix_trace`: the formal trace at `d = 4` is the sum of the traces of the matrices.
* `pauli_projection_eq`: the projection on the Pauli form factor in terms of Euclidean matrices.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Set
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace QED.Algebra.DiracTrace
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF)
open QED.FourLoop.ProperTime (pairings gaussianExponent integral_exp_neg_sum
  integral_gaussian_multilinear)
open QED.FourLoop.GroupV.Reference (ComplexMomentum PhotonMomenta shifted photonWeight)
open scoped Classical
open QED.DimReg.FormalTrace

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- The scalar that converts a Minkowski gamma matrix to a Euclidean one. -/
private def euPhase (μ : Fin 4) : ℂ := if μ = 0 then -Complex.I else 1

/-- The diagonal complex metric in the convention of the reference. -/
private theorem metric_complex (μ ν : Fin 4) :
    (Minkowski.metric μ ν : ℂ) = if μ = ν then sdTraceMetricSign μ else 0 := by
  by_cases h : μ = ν
  · subst ν
    by_cases h₀ : μ = 0 <;> simp [Minkowski.metric, sdTraceMetricSign, h₀]
  · simp [Minkowski.metric, h]

/-- Each Euclidean gamma matrix differs from the corresponding gamma by its phase. -/
private theorem eu_eq_phase_smul (μ : Fin 4) : euclideanGamma μ = euPhase μ • gamma μ := by
  refine Fin.cases ?_ (fun b => ?_) μ
  · simp [euclideanGamma, euPhase]
  · simp [euclideanGamma, euPhase]

/-- A phase occurs twice in a contracted gamma index and gives the metric sign. -/
private theorem euPhase_mul_self (μ : Fin 4) : euPhase μ * euPhase μ = sdTraceMetricSign μ := by
  by_cases h : μ = 0 <;> simp [euPhase, sdTraceMetricSign, h, Complex.I_mul_I]

/-- The Euclidean gamma matrices satisfy the negative-square Clifford relation. -/
private theorem eu_clifford (μ ν : Fin 4) :
    euclideanGamma μ * euclideanGamma ν + euclideanGamma ν * euclideanGamma μ = if μ =
        ν then -2 else 0 := by
  simp only [eu_eq_phase_smul, smul_mul_smul_comm, mul_comm (euPhase ν) (euPhase μ),
    ← smul_add, gamma_anticomm, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    metric_complex, smul_smul]
  by_cases h : μ = ν
  · subst ν
    simp only [ite_true, euPhase_mul_self]
    have hs : sdTraceMetricSign μ * (-2 * sdTraceMetricSign μ) = (-2 : ℂ) := by
      by_cases h₀ : μ = 0 <;> norm_num [sdTraceMetricSign, h₀]
    rw [hs, neg_smul, ofNat_smul_eq_nsmul]
    simp
  · simp [h]

/-- The Euclidean phase on the temporal coefficient and on its gamma gives a minus sign. -/
private theorem time_phase (z : ℂ) : (-Complex.I * z) * (-Complex.I) = -z := by
  rw [mul_right_comm, neg_mul_neg, Complex.I_mul_I, neg_one_mul]

/-- Express the complex Minkowski slash in the Euclidean gamma basis. -/
private theorem slashV_eq_eu (q : ComplexMomentum) :
    slashV q = ∑ μ, (Fin.cons (-Complex.I * q 0) fun b : Fin 3 => q b.succ : Fin 4 →
        ℂ) μ • euclideanGamma μ := by
  simp only [slashV, metric_complex, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  refine Finset.sum_congr rfl fun μ _ => Fin.cases ?_ (fun b => ?_) μ
  · simp only [sdTraceMetricSign, ite_true, euclideanGamma, Fin.cons_zero, smul_smul, time_phase,
      neg_one_mul]
  · simp [sdTraceMetricSign, euclideanGamma]

/-- Coefficients of the external momentum in the Euclidean gamma basis. -/
private def externalCoeffs (x : ℝ) : Fin 4 → ℂ := Fin.cons (-Complex.I * (x : ℂ)) fun _ => 0

/-- The external slash is a real multiple of the negative temporal gamma. -/
private theorem external_slash (x : ℝ) :
    ∑ μ, externalCoeffs x μ • euclideanGamma μ = -((x : ℂ) • gamma 0) := by
  rw [Fin.sum_univ_succ]
  simp only [externalCoeffs, euclideanGamma, Fin.cons_zero, Fin.cons_succ, zero_smul,
      Finset.sum_const_zero,
    add_zero]
  rw [smul_smul, time_phase, neg_smul]

/-- The bilinear Euclidean product of two external coefficient vectors. -/
private theorem external_dot (x y : ℝ) :
    (∑ μ, externalCoeffs x μ * externalCoeffs y μ) = ((-(x * y) : ℝ) : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp only [externalCoeffs, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero,
      add_zero,
    Complex.ofReal_neg, Complex.ofReal_mul]
  rw [mul_mul_mul_comm, neg_mul_neg, Complex.I_mul_I, neg_one_mul]

/-- The plan's factors are the formal-trace factors for these external coefficients. -/
private theorem fac_eq_factorMat (i : ℕ → Fin 4) :
    factorMatrix i = factorMat euclideanGamma 1 externalCoeffs i := by
  funext f
  rcases f with z | x
  · rcases z with x | q
    · simp only [factorMatrix, factorMat, letterMat, external_slash]
    · rfl
  · simp only [factorMatrix, factorMat, one_smul, external_slash, sub_neg_eq_add]

/-- The real formal trace agrees with the matrix trace summed over contracted indices. -/
private theorem contracted_word_trace (l : List (Factor ℝ)) (K : Finset ℕ)
    (hK : ∀ q, countF q l = if q ∈ K then 2 else 0) :
    ∑ i : K → Fin 4, ((l.map (factorMatrix fun q => if h : q ∈ K then i ⟨q,
        h⟩ else 0)).prod).trace =
      ((wordTrace 4 (fun x y : ℝ => -(x * y)) 1 l : ℝ) : ℂ) := by
  change _ = Complex.ofRealHom (wordTrace 4 (fun x y : ℝ => -(x * y)) 1 l)
  simp only [fac_eq_factorMat]
  rw [trace_eq_wordTrace eu_clifford externalCoeffs 1 hK, map_wordTrace]
  simp only [external_dot, map_ofNat, map_one]
  rfl

/-- **The formal trace at `d = 4`** is the sum of the traces of the matrices. -/
theorem factorMatrix_trace :
    (∀ μ ν, euclideanGamma μ * euclideanGamma ν + euclideanGamma ν * euclideanGamma μ = if μ =
        ν then -2 else 0) ∧
  (∀ q : ComplexMomentum, slashV q = ∑ μ, (Fin.cons (-Complex.I * q 0) fun b : Fin 3 => q b.succ :
      Fin 4 → ℂ) μ • euclideanGamma μ) ∧
  ∀ (l : List (Factor ℝ)) (K : Finset ℕ), (∀ q, countF q l = if q ∈ K then 2 else 0) →
    ∑ i : K → Fin 4, ((l.map (factorMatrix fun q => if h : q ∈ K then i ⟨q,
        h⟩ else 0)).prod).trace =
      ((wordTrace 4 (fun x y : ℝ => -(x * y)) 1 l : ℝ) : ℂ) :=
  ⟨eu_clifford, slashV_eq_eu, contracted_word_trace⟩

/-- Lowering a gamma matrix multiplies it by the diagonal metric sign. -/
private theorem gammaLower_eq_sign_smul (μ : Fin 4) :
    gammaLower μ = sdTraceMetricSign μ • gamma μ := by
  simp only [gammaLower, metric_complex, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Two homogeneous factors of the external gamma produce one metric sign. -/
private theorem phased_trace (F G : SeSpinMatrix → SeSpinMatrix)
    (hF : ∀ (c : ℂ) g, F (c • g) = c • F g)
    (hG : ∀ (c : ℂ) g, G (c • g) = c • G g) (μ : Fin 4) :
    (F (euclideanGamma μ) * G (euclideanGamma μ)).trace = (F (gammaLower μ) * G (gamma μ)).trace :=
        by
  rw [eu_eq_phase_smul, hF, hG, smul_mul_smul_comm, euPhase_mul_self,
    gammaLower_eq_sign_smul, hF, smul_mul_assoc]

/-- In a quadratic direction sum the two temporal terms cancel. -/
private theorem three_eq_spatial (f : SeSpinMatrix → ℂ)
    (hf : ∀ (c : ℂ) a, f (c • a) = (c * c) * f a) :
    spatialTrace f = ∑ b : Fin 3, f (gamma b.succ) := by
  have h₀ : f (euclideanGamma 0) = -f (gamma 0) := by
    change f ((-Complex.I) • gamma 0) = _
    rw [hf, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
  have h₁ : f (-gamma 0) = f (gamma 0) := by
    rw [← neg_one_smul ℂ (gamma 0), hf]
    simp
  rw [spatialTrace, Fin.sum_univ_succ, h₀, h₁]
  change -f (gamma 0) + (∑ b : Fin 3, f (gamma b.succ)) + f (gamma 0) = _
  ring

/-- The gamma commutator in the Pauli weights. -/
private def pauliComm (g a : SeSpinMatrix) : SeSpinMatrix := g * a - a * g

/-- The weight obtained by differentiating the two external spin sums. -/
private def restWeight (h g a : SeSpinMatrix) : SeSpinMatrix :=
  h * pauliComm g a * a - a * pauliComm g a * h

/-- The weight of the derivative of the vertex. -/
private def kickWeight (h g a : SeSpinMatrix) : SeSpinMatrix := -(h * pauliComm g a * h)

/-- Expansion of the rest weight in the order used by `pauli_projection_eq`. -/
private theorem restWeight_expand (h g a : SeSpinMatrix) :
    restWeight h g a = h * g * a * a - h * a * g * a - a * g * a * h + a * a * g * h := by
  unfold restWeight pauliComm
  noncomm_ring

/-- Expansion of the transfer weight in the order used by `pauli_projection_eq`. -/
private theorem kickWeight_expand (h g a : SeSpinMatrix) :
    kickWeight h g a = h * a * g * h - h * g * a * h := by
  unfold kickWeight pauliComm
  noncomm_ring

/-- The commutator is homogeneous in its first argument. -/
private theorem pauliComm_smul_left (c : ℂ) (g a : SeSpinMatrix) :
    pauliComm (c • g) a = c • pauliComm g a := by
  simp only [pauliComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The commutator is homogeneous in its second argument. -/
private theorem pauliComm_smul_right (c : ℂ) (g a : SeSpinMatrix) :
    pauliComm g (c • a) = c • pauliComm g a := by
  simp only [pauliComm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The rest part of `three` equals the reference's spatial spin-sum contribution. -/
private theorem rest_spatial (h : SeSpinMatrix) (V : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix) (μ : Fin 4) :
    spatialTrace (fun a => (restWeight h (euclideanGamma μ) a * V (euclideanGamma μ)).trace / 2) =
      ∑ b : Fin 3, (1 / 2 : ℂ) *
        (restWeight h (gammaLower μ) (gamma b.succ) * V (gamma μ)).trace := by
  rw [three_eq_spatial]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have ht := phased_trace (fun g => restWeight h g (gamma b.succ)) V
      (fun c g => by simp only [restWeight, pauliComm_smul_left, smul_mul_assoc, mul_smul_comm,
          smul_sub])
      (fun c g => V.map_smul c g) μ
    rw [ht, div_eq_mul_inv, one_div, mul_comm]
  · intro c a
    simp only [restWeight, pauliComm_smul_right, smul_mul_assoc, mul_smul_comm,
      ← smul_sub, Matrix.trace_smul, smul_eq_mul]
    ring

/-- The transfer part of `three` equals the reference's spatial derivative contribution. -/
private theorem kick_spatial (h : SeSpinMatrix)
    (U : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix →ₗ[ℂ] SeSpinMatrix) (μ : Fin 4) :
    spatialTrace (fun a => (kickWeight h (euclideanGamma μ) a * U (euclideanGamma μ) a).trace) =
      ∑ b : Fin 3, (kickWeight h (gammaLower μ) (gamma b.succ) *
          U (gamma μ) (gamma b.succ)).trace := by
  rw [three_eq_spatial]
  · refine Finset.sum_congr rfl fun b _ => ?_
    exact phased_trace (fun g => kickWeight h g (gamma b.succ)) (fun g => U g (gamma b.succ))
      (fun c g => by simp only [kickWeight, pauliComm_smul_left, smul_mul_assoc, mul_smul_comm,
          smul_neg])
      (fun c g => by simp only [map_smul, LinearMap.smul_apply]) μ
  · intro c a
    simp only [kickWeight, pauliComm_smul_right, map_smul, smul_mul_assoc,
      mul_smul_comm, ← smul_neg, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc c c]

/-- The spin-sandwiched Dirac term picks up the metric sign at its contracted gamma. -/
private theorem dirac_trace_eu (h : SeSpinMatrix) (V : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix) (μ :
    Fin 4) :
    (h * euclideanGamma μ * h * V (euclideanGamma μ)).trace = (h * gammaLower μ * h *
        V (gamma μ)).trace :=
  phased_trace (fun g => h * g * h) V
    (fun _ _ => by simp only [smul_mul_assoc, mul_smul_comm]) (fun c g => V.map_smul c g) μ

/-- **The projection on the Pauli form factor**, for a vertex that is linear in the matrix of the
external vertex, and a derivative that is linear in this matrix and in that of the transfer. -/
theorem pauli_projection_eq :
    ∀ (V : SeSpinMatrix →ₗ[ℂ] SeSpinMatrix) (U :
        SeSpinMatrix →ₗ[ℂ] SeSpinMatrix →ₗ[ℂ] SeSpinMatrix),
  let h := sdRestSpinSum
  seCovPauliValue (fun μ => V (gamma μ)) (fun b μ => U (gamma μ) (gamma b.succ)) =
    (∑ μ, (spatialTrace (fun a => ((h * euclideanGamma μ * a * a - h * a * euclideanGamma μ * a -
        a * euclideanGamma μ * a * h + a * a * euclideanGamma μ * h) *
        V (euclideanGamma μ)).trace / 2) + 9 * (h * euclideanGamma μ * h *
            V (euclideanGamma μ)).trace +
      spatialTrace fun a => ((h * a * euclideanGamma μ * h - h * euclideanGamma μ * a * h) *
          U (euclideanGamma μ) a).trace)) / 48 := by
  intro V U
  dsimp only
  rw [seCovPauliValue]
  simp only [← restWeight_expand, ← kickWeight_expand, rest_spatial, kick_spatial, dirac_trace_eu,
    mul_neg, neg_mul, Matrix.trace_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, restWeight, kickWeight, pauliComm,
    neg_mul, Matrix.trace_neg, Finset.sum_neg_distrib]
  ring

end

end QED.FourLoop.GroupV.Word

end
