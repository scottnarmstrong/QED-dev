/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliCov
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import QED.TwoLoop.NestedVPFubiniBound

/-!
# Canonical Pauli projection of a vertex jet

The projector has a weight of order `√Q`. The diagonal vertex must annihilate the
leading weight for the Pauli limit to be finite.
-/

public section

open Complex Matrix Filter Topology
open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.UnitLGraph
open QED.TwoLoop.Bridge QED.TwoLoop.LimitCovariance QED.ChainProof.SetDPauli

namespace QED.ChainProof.SetEJet

/-- A vertex matrix at each external Lorentz index. -/
abbrev Vertex := Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
/-- A vertex tensor with an additional transfer index. -/
abbrev Tensor := Fin 4 → Vertex

private noncomputable def direction (m t : ℝ) : Fin 4 → ℝ :=
  ![t / (2 * m), Real.sqrt (1 + t ^ 2 / (4 * m ^ 2)), 0, 0]

private theorem direction_eq (m : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) :
    boostMomentum m Q = restMomentum m + Real.sqrt Q • direction m (Real.sqrt Q) := by
  have hs : Real.sqrt Q * Real.sqrt (1 + Q / (4 * m ^ 2)) =
      Real.sqrt (Q + Q ^ 2 / (4 * m ^ 2)) := by
    rw [← Real.sqrt_mul hQ]
    congr 1
    ring
  ext i
  fin_cases i <;> simp [boostMomentum, restMomentum, direction, Real.sq_sqrt hQ, hs]
  rw [← mul_div_assoc, ← pow_two, Real.sq_sqrt hQ]

private noncomputable def restWeight (m : ℝ) (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
    (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)

private noncomputable def weightIncrement (m t : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((m : ℂ) * (t : ℂ)) • gammaLower ρ +
    ((((t : ℂ) ^ 2 - 2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) +
      (t : ℂ) * (Minkowski.lower (restMomentum m + restMomentum m) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)

private theorem restWeight_zero (m : ℝ) (ρ : Fin 4) :
    electronNumerator m (restMomentum m) * restWeight m ρ *
      electronNumerator m (restMomentum m) = 0 := by
  let p := restMomentum m
  have hw (i j : Fin 4) : pauliWt m p p ρ i j = 0 := by
    have h := pauliNum_self m p (dot_restMomentum (m := m))
      (fun r : Fin 4 => Matrix.of fun a b : Fin 4 => if r = ρ ∧ a = i ∧ b = j then 1 else 0)
    simpa [pauliNum_eq_sum, mul_ite, and_assoc, ite_and] using h
  ext i j
  have h := hw j i
  rw [pauliWt_eq_pauliMat] at h
  simpa [pauliMat, p, restWeight, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Minkowski.dot_eq_sum_lower] using h

private theorem lower_add_smul (v u : Fin 4 → ℝ) (t : ℝ) (ρ : Fin 4) :
    Minkowski.lower (v + t • u) ρ = Minkowski.lower v ρ + t * Minkowski.lower u ρ := by
  simp only [Minkowski.lower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def dividedWeight (m t : ℝ) (u : Fin 4 → ℝ) (ρ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let N := electronNumerator m (restMomentum m)
  (-(N * restWeight m ρ * slash u)) +
    N * weightIncrement m t u ρ * (N - (t : ℂ) • slash u)

private theorem pauliMat_eq_sqrt_smul {m : ℝ} (hm : 0 < m) {Q : ℝ} (hQ : 0 ≤ Q) (ρ : Fin 4) :
    pauliMat m (boostMomentum m Q) (restMomentum m) ρ =
      (Real.sqrt Q : ℂ) • dividedWeight m (Real.sqrt Q) (direction m (Real.sqrt Q)) ρ := by
  let p := restMomentum m
  let t := Real.sqrt Q
  let u := direction m (Real.sqrt Q)
  have ht : (t : ℂ) ^ 2 = (Q : ℂ) := by exact_mod_cast Real.sq_sqrt hQ
  have hN : electronNumerator m (boostMomentum m Q) =
      electronNumerator m p - (t : ℂ) • slash u := by
    rw [direction_eq m hQ]
    simp only [electronNumerator, slash_add, slash_smul, sub_add_eq_sub_sub, p, t, u]
  have hK : Minkowski.lower (boostMomentum m Q + p) ρ =
      Minkowski.lower (p + p) ρ + t * Minkowski.lower u ρ := by
    rw [direction_eq m hQ, add_right_comm, lower_add_smul]
  have hA : ((m : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ))) • gammaLower ρ +
      (((Q : ℂ) - 2 * (m : ℂ) ^ 2) * (Minkowski.lower (boostMomentum m Q + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      restWeight m ρ + (t : ℂ) • weightIncrement m t u ρ := by
    rw [hK, ← ht]
    simp only [restWeight, weightIncrement, ofReal_add, ofReal_mul, smul_add, smul_smul, ←
      add_smul, add_add_add_comm, p]
    congr 1 <;> ring_nf
  change pauliMat m (boostMomentum m Q) p ρ = (t : ℂ) • dividedWeight m t u ρ
  unfold pauliMat
  rw [show Minkowski.dot (boostMomentum m Q - p) (boostMomentum m Q - p) = Q from
    dot_boostMomentum_sub_restMomentum hm hQ]
  have hmA := congrArg (fun A => electronNumerator m p * A *
    electronNumerator m (boostMomentum m Q)) hA
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    at hmA
  rw [hmA, hN]
  simp only [dividedWeight, p, Matrix.mul_smul,
    Matrix.mul_sub, restWeight_zero, zero_sub, smul_add, smul_neg]

private noncomputable def derivativeVertex
    (u : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, (-(Minkowski.lower u μ : ℂ)) • W μ ρ

private theorem pauliNum_eq_trace_pauliMat (m : ℝ) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    pauliNum m p' p V = ∑ ρ, trace (V ρ * pauliMat m p' p ρ) := by
  rw [pauliNum_eq_sum]
  exact Finset.sum_congr rfl fun ρ _ => sum_mul_eq_mul_sum_trace ρ
where
  sum_mul_eq_mul_sum_trace (ρ : Fin 4) :
      ∑ i, ∑ j, pauliWt m p' p ρ i j * V ρ i j = trace (V ρ * pauliMat m p' p ρ) := by
    simp only [pauliWt_eq_pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_comm]

/-- The Pauli weight paired with a vertex, after removing one factor of signed transfer. -/
@[expose] noncomputable def jetWeight (m t : ℝ) (A : Vertex) : ℂ :=
  let u : Fin 4 → ℝ := ![t / (2 * m), Real.sqrt (1 + t ^ 2 / (4 * m ^ 2)), 0, 0]
  let p := restMomentum m
  let N := electronNumerator m p
  ∑ ρ, trace (A ρ *
    (-(N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) * slash u) +
    N * (((m : ℂ) * (t : ℂ)) • gammaLower ρ +
      ((((t : ℂ) ^ 2 - 2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) +
      (t : ℂ) * (Minkowski.lower (p + p) ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
    (N - (t : ℂ) • slash u)))

private theorem jetWeight_eq_trace (m t : ℝ) (A : Vertex) :
    jetWeight m t A = ∑ ρ, trace (A ρ * dividedWeight m t (direction m t) ρ) := rfl

/-- The finite charge and soft-tensor contributions. The charge profile is sampled at
squared transfer, so only its constant term contributes to the charge term. -/
@[expose] noncomputable def jetPauliValue (e m : ℝ) (A : Vertex) (W : Tensor) : ℂ :=
  (m : ℂ) * deriv (fun t => jetWeight m t A) 0 / ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) +
    derivativePauliValue e m W

private theorem derivativeVertex_factor (m : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) (W : Tensor) :
    derivativeVertex (boostMomentum m Q - restMomentum m) W =
      (Real.sqrt Q : ℂ) • derivativeVertex (direction m (Real.sqrt Q)) W := by
  ext ρ : 1
  rw [direction_eq m hQ, add_sub_cancel_left]
  simp only [derivativeVertex, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hl : Minkowski.lower (Real.sqrt Q • direction m (Real.sqrt Q)) μ =
      Real.sqrt Q * Minkowski.lower (direction m (Real.sqrt Q)) μ := by
    simpa only [zero_add, Minkowski.lower, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using
      lower_add_smul 0 (direction m (Real.sqrt Q)) (Real.sqrt Q) μ
  rw [hl, ofReal_mul, smul_smul, mul_neg]

private theorem jetWeight_add_smul (m t : ℝ) (c : ℂ) (A B : Vertex) :
    jetWeight m t (A + c • B) = jetWeight m t A + c * jetWeight m t B := by
  simp only [jetWeight_eq_trace, Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.smul_mul,
    trace_add, trace_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem differentiableAt_direction (m : ℝ) : DifferentiableAt ℝ (direction m) 0 := by
  apply differentiableAt_pi.2
  intro i
  fin_cases i
  · change DifferentiableAt ℝ (fun t : ℝ => t / (2 * m)) 0
    fun_prop
  · change DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (1 + t ^ 2 / (4 * m ^ 2))) 0
    apply DifferentiableAt.sqrt
    · fun_prop
    · simp
  · simp [direction]
  · simp [direction]

private theorem differentiableAt_dividedWeight (m : ℝ) (ρ : Fin 4) :
    DifferentiableAt ℝ (fun t => dividedWeight m t (direction m t) ρ) 0 := by
  have hd (μ : Fin 4) : DifferentiableAt ℝ (fun t => direction m t μ) 0 :=
    differentiableAt_pi.1 (differentiableAt_direction m) μ
  have hl (μ : Fin 4) :
      DifferentiableAt ℝ (fun t => (Minkowski.lower (direction m t) μ : ℂ)) 0 := by
    unfold Minkowski.lower
    fun_prop
  have hs (i j : Fin 4) : DifferentiableAt ℝ (fun t => slash (direction m t) i j) 0 := by
    simp only [slash, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  apply differentiableAt_pi.2
  intro i
  apply differentiableAt_pi.2
  intro j
  simp only [dividedWeight, weightIncrement, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem tendsto_jetWeight {α : Type*} {l : Filter α} {t : α → ℝ} {A : α → Vertex}
    {m : ℝ} {B : Vertex} (ht : Tendsto t l (𝓝 0)) (hA : Tendsto A l (𝓝 B)) :
    Tendsto (fun x => jetWeight m (t x) (A x)) l (𝓝 (jetWeight m 0 B)) := by
  have hw (ρ i j : Fin 4) :
      ContinuousAt (fun t => dividedWeight m t (direction m t) ρ i j) 0 :=
    continuousAt_pi.1 (continuousAt_pi.1 (differentiableAt_dividedWeight m ρ).continuousAt i) j
  have ha (ρ i j : Fin 4) : Tendsto (fun x => A x ρ i j) l (𝓝 (B ρ i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA ρ) i) j
  simp only [jetWeight_eq_trace, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine tendsto_finsetSum _ (fun ρ _ => tendsto_finsetSum _ (fun i _ =>
    tendsto_finsetSum _ (fun j _ => (ha ρ i j).mul ((hw ρ j i).tendsto.comp ht))))

private theorem jetWeight_derivative_zero (e m : ℝ) (W : Tensor) :
    (m : ℂ) * jetWeight m 0 (derivativeVertex (direction m 0) W) /
      ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) = derivativePauliValue e m W := by
  have hu : direction m 0 = ![0, 1, 0, 0] := by simp [direction]
  simp [jetWeight_eq_trace, derivativePauliValue, dividedWeight, derivativeVertex,
    weightIncrement, restWeight, hu, neg_mul]

open scoped Matrix.Norms.Elementwise in
private noncomputable def vertexSlope (V : ℝ → Vertex) (Q : ℝ) : Vertex :=
  Q⁻¹ • (V Q - V 0)

private theorem correction_zero {V₀ : ℝ → Vertex} (Q : ℝ) (hQ : 0 < Q) :
    V₀ Q = V₀ 0 + (Real.sqrt Q : ℂ) • ((Real.sqrt Q : ℂ) • vertexSlope V₀ Q) := by
  rw [smul_smul, ← pow_two, ← ofReal_pow, Real.sq_sqrt hQ.le, vertexSlope]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (Q⁻¹), smul_smul]
  have hQc : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  simp [hQc]

private theorem projection_add_scaled {m Q : ℝ} (hm : 0 < m) (hpos : 0 < Q)
    (e : ℝ) (A B : Vertex) :
    let t := Real.sqrt Q
    (m : ℂ) * (jetWeight m t A / (t : ℂ) + jetWeight m t B) /
      ((e : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ)) ^ 2) =
    OneLoop.formFactorProj₂ e m (boostMomentum m Q) (restMomentum m) (A + (t : ℂ) • B) := by
  dsimp only
  have hsquare : (Real.sqrt Q : ℂ) ^ 2 = (Q : ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
  have hnonzero : (Real.sqrt Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'
  rw [formFactorProj₂_eq_pauliNum,
    dot_boostMomentum_sub_restMomentum hm hpos.le, pauliNum_eq_trace_pauliMat]
  simp only [pauliMat_eq_sqrt_smul hm hpos.le, Matrix.mul_smul, trace_smul,
    smul_eq_mul, ← Finset.mul_sum]
  change _ = (m : ℂ) * ((Real.sqrt Q : ℂ) * jetWeight m (Real.sqrt Q) (A + (Real.sqrt Q : ℂ) • B)) /
    ((e : ℂ) * (Q : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ)) ^ 2)
  rw [jetWeight_add_smul]
  have hcancelQ :
      (Real.sqrt Q : ℂ) *
          (jetWeight m (Real.sqrt Q) A + (Real.sqrt Q : ℂ) * jetWeight m (Real.sqrt Q) B) =
        (Q : ℂ) *
          (jetWeight m (Real.sqrt Q) A / (Real.sqrt Q : ℂ) + jetWeight m (Real.sqrt Q) B) := by
    rw [← hsquare]
    field_simp [hnonzero]
  rw [hcancelQ]
  have hQne : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  rw [mul_left_comm (m : ℂ) (Q : ℂ), mul_assoc (e : ℂ) (Q : ℂ),
    mul_left_comm (e : ℂ) (Q : ℂ),
    mul_div_mul_left _ _ hQne]

private theorem tendsto_vertex_slope {V₀ : ℝ → Vertex} {V₀' : Vertex}
    (hV₀ : HasDerivAt V₀ V₀' 0) : Tendsto (vertexSlope V₀) (𝓝[>] 0) (𝓝 V₀') := by
  change HasDerivAt (fun Q => (fun ρ i j => V₀ Q ρ i j : Fin 4 → Fin 4 → Fin 4 → ℂ))
    (fun ρ i j => V₀' ρ i j) 0 at hV₀
  apply tendsto_pi_nhds.2
  intro ρ
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hρ := hasDerivAt_pi.1 hV₀ ρ
  have hi := hasDerivAt_pi.1 hρ i
  have hj : HasDerivAt (fun Q => V₀ Q ρ i j) (V₀' ρ i j) 0 := hasDerivAt_pi.1 hi j
  change Tendsto (fun Q : ℝ => Q⁻¹ • (V₀ Q ρ i j - V₀ 0 ρ i j)) (𝓝[>] 0) (𝓝 (V₀' ρ i j))
  simpa only [zero_add] using hj.tendsto_slope_zero_right

private theorem tendsto_jetDerivative {m : ℝ} {t : ℝ → ℝ} {W : ℝ → Tensor}
    (ht : Tendsto t (𝓝[>] 0) (𝓝 0)) (hW : Tendsto W (𝓝[>] 0) (𝓝 (W 0))) :
    Tendsto (fun Q => derivativeVertex (direction m (t Q)) (W Q)) (𝓝[>] 0)
      (𝓝 (derivativeVertex (direction m 0) (W 0))) := by
  have hd : Tendsto (fun Q => direction m (t Q)) (𝓝[>] 0) (𝓝 (direction m 0)) :=
    (differentiableAt_direction m).continuousAt.tendsto.comp ht
  apply tendsto_pi_nhds.2
  intro ρ
  unfold derivativeVertex
  refine tendsto_finsetSum _ fun μ _ => ?_
  have hl := (continuous_ofReal.comp ((continuous_apply μ).comp
    TwoLoop.NestedVPFubiniBound.continuous_lower)).continuousAt.tendsto.comp hd
  exact hl.neg.smul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW μ) ρ)

private theorem differentiableAt_jetWeight (m : ℝ) (A : Vertex) :
    DifferentiableAt ℝ (fun t => jetWeight m t A) 0 := by
  have hw (ρ i j : Fin 4) :
      DifferentiableAt ℝ (fun t => dividedWeight m t (direction m t) ρ i j) 0 :=
    differentiableAt_pi.1 (differentiableAt_pi.1 (differentiableAt_dividedWeight m ρ) i) j
  simp only [jetWeight_eq_trace, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  fun_prop

/-- The Pauli limit when the diagonal vertex annihilates the leading weight. -/
theorem tendsto_pauliAtCanonical_of_jet_of_weight_zero {e m : ℝ}
    {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex → Prop} (H : CovFamily m Lim)
    {V₀ : ℝ → Vertex} {V₀' : Vertex} {W : ℝ → Tensor}
    (hV₀ : HasDerivAt V₀ V₀' 0) (hW : ContinuousAt W 0)
    (hcancel : jetWeight m 0 (V₀ 0) = 0)
    (hV : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, Lim (boostMomentum m Q) (restMomentum m) V →
      ∀ ρ, V ρ = V₀ Q ρ + ∑ μ,
        (-(Minkowski.lower (boostMomentum m Q - restMomentum m) μ : ℂ)) • W Q μ ρ) :
    Tendsto (CovFamily.pauliAtCanonical Lim e m) (𝓝[>] 0)
      (𝓝 (jetPauliValue e m (V₀ 0) (W 0))) := by
  by_cases he : e = 0
  · have hz : CovFamily.pauliAtCanonical Lim 0 m = fun _ => 0 := by
      funext Q
      simp [CovFamily.pauliAtCanonical, formFactorProj₂_eq_pauliNum]
    rw [he, hz]
    simp [jetPauliValue, derivativePauliValue]
  let t (Q : ℝ) := Real.sqrt Q
  let A := V₀ 0
  let B (Q : ℝ) :=
    (t Q : ℂ) • vertexSlope V₀ Q + derivativeVertex (direction m (t Q)) (W Q)
  have ht : Tendsto t (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    simpa only [t, Real.sqrt_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto t (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    exact Real.sqrt_pos.2 hQ
  have htc : Tendsto (fun Q => (t Q : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt ofReal 0 := continuous_ofReal.continuousAt
    simpa only [Function.comp_def, ofReal_zero] using hc.tendsto.comp ht
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (derivativeVertex (direction m 0) (W 0))) := by
    have hW' : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) := hW.tendsto.mono_left nhdsWithin_le_nhds
    have herr := htc.smul (tendsto_vertex_slope hV₀)
    simpa only [B, zero_smul, zero_add] using
      herr.add (tendsto_jetDerivative (m := m) ht hW')
  let f (t : ℝ) := jetWeight m t A
  have hf : DifferentiableAt ℝ f 0 := differentiableAt_jetWeight m A
  have hquot : Tendsto (fun Q => f (t Q) / (t Q : ℂ)) (𝓝[>] 0) (𝓝 (deriv f 0)) := by
    have hD : HasDerivAt f (deriv f 0) 0 := hf.hasDerivAt
    refine (hD.tendsto_slope_zero_right.comp ht').congr fun Q => ?_
    rw [Function.comp_apply, zero_add, show f 0 = 0 from hcancel,
      sub_zero, Complex.real_smul, ofReal_inv, div_eq_mul_inv, mul_comm]
  have hden : (e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr he) (pow_ne_zero _ (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (ofReal_ne_zero.mpr H.pos.ne'))))
  have hscale : Tendsto
      (fun Q : ℝ => (e : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ)) ^ 2)
      (𝓝[>] 0) (𝓝 ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2)) := by
    have hc : Continuous (fun Q : ℝ => (e : ℂ) * (4 * (m : ℂ) ^ 2 + (Q : ℂ)) ^ 2) := by
      fun_prop
    have hc0 := hc.continuousAt (x := (0 : ℝ))
    simpa only [ofReal_zero, add_zero] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 (m : ℂ)) :=
    tendsto_const_nhds
  have hsum := (hconst.mul (hquot.add (tendsto_jetWeight (m := m) ht hB))).div hscale hden
  rw [jetPauliValue, ← jetWeight_derivative_zero e m, ← add_div, ← mul_add]
  refine hsum.congr' ?_
  filter_upwards [hV, self_mem_nhdsWithin] with Q hVQ hQ
  have hpos : 0 < Q := hQ
  have hvertex : CovFamily.canonicalLimit Lim m Q = A + (t Q : ℂ) • B Q := by
    funext ρ
    rw [hVQ _ (H.lim_canonicalLimit hpos) ρ]
    change V₀ Q ρ + derivativeVertex (boostMomentum m Q - restMomentum m) (W Q) ρ = _
    rw [derivativeVertex_factor m hpos.le]
    conv_lhs => rw [correction_zero (V₀ := V₀) Q hpos]
    simp only [A, B, t, smul_add, Pi.smul_apply, Pi.add_apply, add_assoc]
  rw [CovFamily.pauliAtCanonical, hvertex]
  exact projection_add_scaled H.pos hpos e A (B Q)

/-- For a rotation-invariant soft tensor, the soft part of the jet is the
transverse contraction. -/
theorem jetPauliValue_eq_transverse {e m : ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
    (hS : IsSpinLift cycC S T) (A : Vertex) {W : Tensor} (hW : rotTensor cycC S T W = W) :
    jetPauliValue e m A W =
      (m : ℂ) * deriv (fun t => jetWeight m t A) 0 / ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) +
      (let p := restMomentum m
        let N := electronNumerator m p
        let P := pauliTransverseMetric m
        (m : ℂ) * (∑ a, ∑ ρ, trace (W a ρ *
          (N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
            (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
              (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
            (∑ b, (P a b : ℂ) • gamma b) +
            N * ((2 * (m : ℂ) ^ 2 * (P a ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * N))) /
          ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) / 3) := by
  rw [jetPauliValue, derivativePauliValue_eq_covariant_of_rot hS hW,
    covariantPauliValue_eq_transverse]

end QED.ChainProof.SetEJet

end
