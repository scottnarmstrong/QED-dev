/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEJet
public import QED.ThreeLoopE.SetETraceNumerator

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# The jet Pauli value on one spatial axis

`SetEJet.jetPauliValue` keeps the incoming momentum at rest and moves the outgoing one along the
first spatial axis. `SetETrace.seCovPauliValue` holds the average momentum fixed and sums over the
three axes. The change of frame is a boost by half the transfer, which acts on the vertex at zero
transfer through `boostVertex`. After this change the two weights agree on the first axis, for an
arbitrary vertex and derivative tensor.

## Main statements

* `jetPauliValue_eq_axis`: the jet value is the first-axis part of the averaged projector.
* `seCovPauliValue_eq_axis_mean`: the averaged projector is the mean of its three axis parts.
-/

public section

open Complex Matrix Filter Topology
open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.Bridge
open QED.ChainProof.SetDPauli QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace

namespace QED.ChainProof.SetEJet

/-- The first-order change of a vertex under a boost of the rest momentum in the spatial
direction `a`, per unit velocity. -/
@[expose] noncomputable def boostVertex (a : Fin 3) (V : Vertex) : Vertex := fun ρ =>
  (1 / 2 : ℂ) • (gamma 0 * gamma a.succ * V ρ - V ρ * (gamma 0 * gamma a.succ)) +
    ((if ρ = 0 then V a.succ else 0) + if ρ = a.succ then V 0 else 0)

/-- The derivative of the vertex in the spatial transfer at fixed average momentum, from the jet
`V - q_μ W^μ` whose incoming momentum is at rest. -/
@[expose] noncomputable def symmetricJet (m : ℝ) (V : Vertex) (W : Tensor) : Fin 3 → Vertex :=
  fun a ρ => -W a.succ ρ - (1 / (2 * (m : ℂ))) • boostVertex a V ρ

/-- The part of `SetETrace.seCovPauliValue` with transfer along the spatial axis `a`, normalized
so that the averaged projector is the mean of the three parts. -/
@[expose] noncomputable def axisPauliValue (a : Fin 3) (V : Vertex) (W : Fin 3 → Vertex) : ℂ :=
  let H := sdRestSpinSum
  let G := gamma a.succ
  let C := fun μ : Fin 4 => gammaLower μ * G - G * gammaLower μ
  (∑ μ : Fin 4, (trace ((-(H * C μ * H)) * W a μ) +
    (1 / 2 : ℂ) * trace ((H * C μ * G - G * C μ * H) * V μ) +
    3 * trace ((H * gammaLower μ * H) * V μ))) / 16

/-- The averaged projector is the mean of its three axis parts. -/
theorem seCovPauliValue_eq_axis_mean (V : Vertex) (W : Fin 3 → Vertex) :
    seCovPauliValue V W =
      (axisPauliValue 0 V W + axisPauliValue 1 V W + axisPauliValue 2 V W) / 3 := by
  simp only [seCovPauliValue, axisPauliValue, Finset.sum_add_distrib, Fin.sum_univ_three,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private noncomputable def unitWeight (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(sdRestSpinSum * (gammaLower ρ * gamma 1 - gamma 1 * gammaLower ρ) * sdRestSpinSum)

private theorem unitWeight_eq (ρ : Fin 4) :
    unitWeight ρ = -(sdRestSpinSum * ((4 : ℂ) • gammaLower ρ +
      (if ρ = 0 then (4 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * gamma 1) +
      (if ρ = 1 then (-2 : ℂ) else 0) • (sdRestSpinSum * sdRestSpinSum) := by
  have h : sdCovRestWeight 1 ρ = -sdRestCommutator 1 ρ := by
    by_cases hρ : ρ = 0
    · subst hρ
      rw [sdCovRestWeight_temporal 1 (by decide), sdRestCommutator_temporal 1 (by decide), neg_zero]
    · exact sdCovRestWeight_spatial 1 ρ (by decide) hρ
  simpa only [sdCovRestWeight, sdRestCommutator, unitWeight] using h.symm

private theorem unitWeight_zero : unitWeight 0 = 0 := by
  have h := sdRestCommutator_temporal 1 (by decide)
  rw [sdRestCommutator] at h
  rw [unitWeight, h, neg_zero]

private theorem electronNumerator_rest (m : ℝ) :
    electronNumerator m (restMomentum m) = (m : ℂ) • sdRestSpinSum := by
  simp only [electronNumerator, slash, Fin.sum_univ_four, Minkowski.lower_eq, restMomentum,
    sdRestSpinSum]
  simp [smul_add, sub_eq_add_neg]

private theorem slash_plane (x y : ℝ) :
    slash ![x, y, 0, 0] = (-(x : ℂ)) • gamma 0 + (y : ℂ) • gamma 1 := by
  simp [slash, Fin.sum_univ_four, Minkowski.lower_eq]

/-- The coefficient of the signed transfer in the divided weight, at `t = 2 m x`. -/
private noncomputable def slopeWeight (m x c : ℂ) (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  let H := sdRestSpinSum
  let b : ℂ := if ρ = 0 then -(2 * m * x ^ 2) - m else if ρ = 1 then 2 * m * x * c else 0
  let a : ℂ := 2 * m * x * b + if ρ = 1 then -(2 * m ^ 2 * c) else 0
  (2 * m ^ 3) • (H * (gammaLower ρ + (if ρ = 0 then (1 : ℂ) else 0) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)) * gamma 0) +
    m ^ 3 • (H * gammaLower ρ * H) + (m ^ 2 * b) • (H * H) -
    m • (H * ((2 * m ^ 2 * x) • gammaLower ρ + a • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
      ((-x) • gamma 0 + c • gamma 1))

private theorem weight_split (m x c : ℝ) (ρ : Fin 4) :
    let t := 2 * m * x
    let u : Fin 4 → ℝ := ![x, c, 0, 0]
    let p := restMomentum m
    let N := electronNumerator m p;
    -(N * (((m : ℂ) * (4 * (m : ℂ) ^ 2)) • gammaLower ρ +
      (-(2 * (m : ℂ) ^ 2) * (Minkowski.lower (p + p) ρ : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) * slash u) +
    N * (((m : ℂ) * (t : ℂ)) • gammaLower ρ +
      ((((t : ℂ) ^ 2 - 2 * (m : ℂ) ^ 2) * (Minkowski.lower u ρ : ℂ)) +
      (t : ℂ) * (Minkowski.lower (p + p) ρ : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
    (N - (t : ℂ) • slash u) =
      ((c : ℂ) * (m : ℂ) ^ 4) • unitWeight ρ + (t : ℂ) • slopeWeight m x c ρ := by
  dsimp only
  rw [electronNumerator_rest, slash_plane, unitWeight_eq]
  fin_cases ρ <;>
    simp [slopeWeight, Minkowski.lower_eq, restMomentum, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, smul_smul] <;>
    module

private theorem jetWeight_eq_split {m : ℝ} (hm : m ≠ 0) (t : ℝ) (V : Vertex) :
    jetWeight m t V =
      (Real.sqrt (1 + t ^ 2 / (4 * m ^ 2)) : ℂ) *
          ((m : ℂ) ^ 4 * ∑ ρ, trace (V ρ * unitWeight ρ)) +
        (t : ℂ) * ∑ ρ, trace (V ρ * slopeWeight m ((t : ℂ) / (2 * m))
          (Real.sqrt (1 + t ^ 2 / (4 * m ^ 2)) : ℂ) ρ) := by
  have ht : 2 * m * (t / (2 * m)) = t := by field_simp
  simp only [jetWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h := weight_split m (t / (2 * m)) (Real.sqrt (1 + t ^ 2 / (4 * m ^ 2))) ρ
  rw [ht] at h
  dsimp only at h
  rw [h, Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc]
  push_cast
  rfl

/-- The leading weight pairs the vertex with the spin-sandwiched commutator. -/
private theorem jetWeight_zero_eq (m : ℝ) (V : Vertex) :
    jetWeight m 0 V = (m : ℂ) ^ 4 * ∑ ρ, trace (V ρ * unitWeight ρ) := by
  simp only [jetWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h := weight_split m 0 1 ρ
  simp only [mul_zero, ofReal_zero, zero_smul, add_zero, ofReal_one, one_mul] at h
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one, ofReal_zero, mul_zero, zero_smul, zero_mul, zero_add, zero_sub] at h ⊢
  rw [h, Matrix.mul_smul, trace_smul, smul_eq_mul]

private theorem hasDerivAt_jetWeight {m : ℝ} (hm : m ≠ 0) (V : Vertex) :
    HasDerivAt (fun t => jetWeight m t V) (∑ ρ, trace (V ρ * slopeWeight m 0 1 ρ)) 0 := by
  let c : ℝ → ℂ := fun t => (Real.sqrt (1 + t ^ 2 / (4 * m ^ 2)) : ℂ)
  let G : ℝ → ℂ := fun t => ∑ ρ, trace (V ρ * slopeWeight m ((t : ℂ) / (2 * m)) (c t) ρ)
  have hc : HasDerivAt c 0 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / (4 * m ^ 2)) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).div_const (4 * m ^ 2)).const_add 1
    have h₂ := h₁.sqrt (by simp)
    simpa using h₂.ofReal_comp
  have hc₀ : c 0 = 1 := by simp [c]
  have hG : DifferentiableAt ℝ G 0 := by
    have hx : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) / (2 * m)) 0 :=
      (hasDerivAt_id (0 : ℝ)).ofReal_comp.differentiableAt.div_const _
    have hc' := hc.differentiableAt
    refine DifferentiableAt.fun_sum fun ρ _ => ?_
    simp only [slopeWeight, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> fun_prop
  have h := (hc.mul_const ((m : ℂ) ^ 4 * ∑ ρ, trace (V ρ * unitWeight ρ))).add
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul hG.hasDerivAt)
  have he : (fun t => jetWeight m t V) = fun t =>
      c t * ((m : ℂ) ^ 4 * ∑ ρ, trace (V ρ * unitWeight ρ)) + (t : ℂ) * G t :=
    funext fun t => jetWeight_eq_split hm t V
  rw [he]
  refine h.congr_deriv ?_
  simp [G, hc₀]

private noncomputable def unitSlope (ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  let H := sdRestSpinSum
  (2 : ℂ) • (H * (gammaLower ρ + (if ρ = 0 then (1 : ℂ) else 0) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ)) * gamma 0) + H * gammaLower ρ * H -
    (if ρ = 0 then (1 : ℂ) else 0) • (H * H) + (if ρ = 1 then (2 : ℂ) else 0) • (H * gamma 1)

private theorem slopeWeight_zero (m : ℂ) (ρ : Fin 4) :
    slopeWeight m 0 1 ρ = m ^ 3 • unitSlope ρ := by
  fin_cases ρ <;> simp [slopeWeight, unitSlope] <;> module

private theorem gamma_swap {i j : Fin 4} (h : i ≠ j) :
    gamma i * gamma j = -(gamma j * gamma i) := by
  have h' := gamma_anticomm i j
  simp only [Minkowski.metric, h, ite_false, mul_zero, ofReal_zero, zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

/-- The unit-mass identity behind the change of frame. -/
private theorem unitSlope_eq (ρ : Fin 4) :
    unitSlope ρ =
      (1 / 2 : ℂ) • (sdRestSpinSum * (gammaLower ρ * gamma 1 - gamma 1 * gammaLower ρ) * gamma 1 -
        gamma 1 * (gammaLower ρ * gamma 1 - gamma 1 * gammaLower ρ) * sdRestSpinSum) +
      (3 : ℂ) • (sdRestSpinSum * gammaLower ρ * sdRestSpinSum) -
      (1 / 4 : ℂ) • (unitWeight ρ * (gamma 0 * gamma 1) - gamma 0 * gamma 1 * unitWeight ρ) := by
  rw [unitWeight_eq]
  have h₁₀ : gamma 1 * gamma 0 = -(gamma 0 * gamma 1) := gamma_swap (by decide)
  have h₁₀' (X : Matrix (Fin 4) (Fin 4) ℂ) :
      gamma 1 * (gamma 0 * X) = -(gamma 0 * (gamma 1 * X)) := by
    rw [← Matrix.mul_assoc, h₁₀, Matrix.neg_mul, Matrix.mul_assoc]
  have h₀' (X : Matrix (Fin 4) (Fin 4) ℂ) : gamma 0 * (gamma 0 * X) = X := by
    rw [← Matrix.mul_assoc, gamma_zero_mul_gamma_zero, Matrix.one_mul]
  have h₁ : gamma 1 * gamma 1 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]
  have h₁' (X : Matrix (Fin 4) (Fin 4) ℂ) : gamma 1 * (gamma 1 * X) = -X := by
    rw [← Matrix.mul_assoc, h₁, Matrix.neg_mul, Matrix.one_mul]
  have hs (i : Fin 4) (h₀i : i ≠ 0) (h₁i : i ≠ 1) :
      gamma i * gamma 0 = -(gamma 0 * gamma i) ∧ gamma i * gamma 1 = -(gamma 1 * gamma i) ∧
      ∀ X, gamma i * (gamma 0 * X) = -(gamma 0 * (gamma i * X)) := by
    have a := gamma_swap h₀i
    refine ⟨a, gamma_swap h₁i, fun X => ?_⟩
    rw [← Matrix.mul_assoc, a, Matrix.neg_mul, Matrix.mul_assoc]
  obtain ⟨a₂, b₂, a₂'⟩ := hs 2 (by decide) (by decide)
  obtain ⟨a₃, b₃, a₃'⟩ := hs 3 (by decide) (by decide)
  fin_cases ρ <;>
    simp [unitSlope, sdRestSpinSum, gammaLower_eq, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, gamma_zero_mul_gamma_zero, h₀', h₁, h₁',
      h₁₀, h₁₀', a₂, b₂, a₂', a₃, b₃, a₃'] <;>
    module

private theorem sum_trace_unitWeight_boost (V : Vertex) :
    ∑ ρ, trace (unitWeight ρ * boostVertex 0 V ρ) =
      (1 / 2 : ℂ) * ∑ ρ, trace ((unitWeight ρ * (gamma 0 * gamma 1) -
        gamma 0 * gamma 1 * unitWeight ρ) * V ρ) := by
  have h₁ : unitWeight 1 = 0 := by simp [unitWeight, gammaLower_eq]
  have hd : ∑ ρ : Fin 4, trace (unitWeight ρ * ((if ρ = 0 then V (Fin.succ 0) else 0) +
      if ρ = Fin.succ 0 then V 0 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    fin_cases ρ <;> simp [unitWeight_zero, h₁]
  simp only [boostVertex, Matrix.mul_add _ ((1 / 2 : ℂ) • _), trace_add, Finset.sum_add_distrib]
  rw [hd, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul, trace_sub,
    trace_sub, ← Matrix.mul_assoc (unitWeight ρ) (V ρ), Matrix.trace_mul_comm (_ * V ρ),
    ← Matrix.mul_assoc (unitWeight ρ) (gamma 0 * gamma _), Matrix.mul_assoc _ (unitWeight ρ)]
  rfl

private theorem derivativePauliValue_eq (e m : ℝ) (W : Tensor) :
    derivativePauliValue e m W =
      (m : ℂ) * ((m : ℂ) ^ 4 * ∑ ρ, trace (-W 1 ρ * unitWeight ρ)) /
        ((e : ℂ) * (4 * (m : ℂ) ^ 2) ^ 2) := by
  have hz (B : Vertex) := jetWeight_zero_eq m B
  rw [← hz]
  simp [derivativePauliValue, jetWeight, Fin.sum_univ_four, Minkowski.lower_eq]

/-- The jet value is the first-axis part of the averaged projector. The derivative tensor is
transported to the frame of fixed average momentum, and no covariance is assumed. -/
theorem jetPauliValue_eq_axis {m : ℝ} (hm : m ≠ 0) (e : ℝ) (V : Vertex) (W : Tensor) :
    jetPauliValue e m V W =
      (e : ℂ)⁻¹ * axisPauliValue 0 V ((m : ℂ) • symmetricJet m V W) := by
  have hmc : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  let S₁ := ∑ ρ, trace (V ρ * unitSlope ρ)
  let S₂ := ∑ ρ, trace (-W 1 ρ * unitWeight ρ)
  have hD : deriv (fun t => jetWeight m t V) 0 = (m : ℂ) ^ 3 * S₁ := by
    rw [(hasDerivAt_jetWeight hm V).deriv]
    simp only [slopeWeight_zero, Matrix.mul_smul, trace_smul, smul_eq_mul, ← Finset.mul_sum, S₁]
  have hW : ∑ ρ, trace (unitWeight ρ * ((m : ℂ) • symmetricJet m V W) 0 ρ) =
      (m : ℂ) * S₂ - (1 / 2 : ℂ) * ∑ ρ, trace (unitWeight ρ * boostVertex 0 V ρ) := by
    simp only [S₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Pi.smul_apply, symmetricJet, Matrix.mul_smul, trace_smul,
      trace_sub, smul_eq_mul, mul_sub]
    rw [Matrix.trace_mul_comm (unitWeight ρ) (-W _ ρ)]
    congr 1
    field_simp
  have hS : S₁ = ∑ ρ, ((1 / 2 : ℂ) * trace ((sdRestSpinSum *
        (gammaLower ρ * gamma 1 - gamma 1 * gammaLower ρ) * gamma 1 -
        gamma 1 * (gammaLower ρ * gamma 1 - gamma 1 * gammaLower ρ) * sdRestSpinSum) * V ρ) +
      3 * trace (sdRestSpinSum * gammaLower ρ * sdRestSpinSum * V ρ)) -
      (1 / 2 : ℂ) * ∑ ρ, trace (unitWeight ρ * boostVertex 0 V ρ) := by
    rw [sum_trace_unitWeight_boost]
    simp only [S₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Matrix.trace_mul_comm, unitSlope_eq, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have hA : axisPauliValue 0 V ((m : ℂ) • symmetricJet m V W) = (S₁ + (m : ℂ) * S₂) / 16 := by
    rw [hS]
    simp only [axisPauliValue, add_assoc, Finset.sum_add_distrib]
    change (∑ ρ, trace (unitWeight ρ * ((m : ℂ) • symmetricJet m V W) 0 ρ) + _) / 16 = _
    rw [hW]
    simp only [Fin.succ_zero_eq_one]
    ring
  rw [jetPauliValue, derivativePauliValue_eq, hD, hA]
  change (m : ℂ) * ((m : ℂ) ^ 3 * S₁) / _ + (m : ℂ) * ((m : ℂ) ^ 4 * S₂) / _ = _
  by_cases he : (e : ℂ) = 0
  · simp [he]
  · field_simp
    ring

/-- The leading weight is the trace against the spin-sandwiched commutator of the first
axis. -/
theorem jetWeight_zero_eq_commutator (m : ℝ) (V : Vertex) :
    jetWeight m 0 V = -((m : ℂ) ^ 4 * ∑ ρ, trace (V ρ * sdRestCommutator 1 ρ)) := by
  rw [jetWeight_zero_eq]
  simp only [unitWeight, sdRestCommutator, trace_neg, Finset.sum_neg_distrib,
    mul_neg]

end QED.ChainProof.SetEJet

end
