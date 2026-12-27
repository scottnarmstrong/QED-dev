/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkLimit
public import QED.ChainProof.SetEJetTrace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The soft Pauli limit from pairs with fixed average direction

At the pair of momenta `(E, ± t/2)` along a spatial axis, the projection onto the Pauli form factor
is an explicit linear function of the vertex, with a term of order `1 / t`. The term changes its
sign with `t`. In the mean over `± t` and over the three axes only the value of the vertex at rest
and its first derivative remain in the limit `t → 0`, and the mean is `linkProj`, for an arbitrary
vertex function that is differentiable at the rest pair.

* `formFactorProj₂_breit`: the projection at such a pair.
* `tendsto_breit_add`: the limit of the sum over `± t`, for one axis.
* `tendsto_pauliAtCanonical_of_proj_eq`: let `Lim` be a covariant family of vertices, and let `A` be
  a vertex function that is differentiable at the rest pair and has the same Pauli projection as
  `Lim` near rest. Then the Pauli projection of the family tends to `e⁻¹ * linkProj m A`. The
  function `A` itself does not have to be covariant.
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.Dirac QED.OneLoop
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof QED.ChainProof.SetEJet QED.ChainProof.SetECtNumLink
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace

namespace QED.FourLoop.SetThree

local notation "Spin" => Matrix (Fin 4) (Fin 4) ℂ

/-! ### The weight of a pair -/

/-- The momentum of mass `m` with the component `t / 2` along the axis `a`. -/
noncomputable def halfMom (m : ℝ) (a : Fin 3) (t : ℝ) : Fin 4 → ℝ :=
  restMomentum (Real.sqrt (m ^ 2 + (t / 2) ^ 2)) + (t / 2) • axis a

/-- The common part of the two spin sums. -/
noncomputable def breitSum (m E : ℂ) : Spin := m • 1 + E • gamma 0

/-- The part of the weight of a pair that is odd in the transfer, divided by the transfer. -/
noncomputable def oddWeight (m E : ℂ) (a : Fin 3) (μ : Fin 4) : Spin :=
  (2 * m * E ^ 2) • (gamma a.succ * gammaLower μ * breitSum m E -
      breitSum m E * gammaLower μ * gamma a.succ) -
    (if μ = 0 then E * (4 * E ^ 2 - 6 * m ^ 2) else 0) •
      (gamma a.succ * breitSum m E - breitSum m E * gamma a.succ)

/-- The even part of the weight of a pair, divided by the square of the transfer. -/
noncomputable def evenWeight (m E : ℂ) (a : Fin 3) (μ : Fin 4) : Spin :=
  if μ = 0 then -(4 * E ^ 2) • (E • (1 : Spin) + m • gamma 0) else
    if μ = a.succ then 0 else -(2 * m * E ^ 2) • gamma μ

private theorem gamma_swap {i j : Fin 4} (h : i ≠ j) :
    gamma i * gamma j = -(gamma j * gamma i) := by
  have h' := gamma_anticomm i j
  simp only [Minkowski.metric, h, ite_false, mul_zero, ofReal_zero, zero_smul] at h'
  exact eq_neg_of_add_eq_zero_left h'

private theorem gamma_sq (a : Fin 3) : gamma a.succ * gamma a.succ = -1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem lower_zero : gammaLower 0 = -gamma 0 := by
  simp [gammaLower, Minkowski.metric]

private theorem lower_succ (a : Fin 3) : gammaLower a.succ = gamma a.succ := by
  fin_cases a <;> simp [gammaLower, Minkowski.metric]

private theorem assoc_swap {A B : Spin} (h : A * B = -(B * A)) (Y : Spin) :
    A * (B * Y) = -(B * (A * Y)) := by
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc]

private theorem assoc_one {A : Spin} (h : A * A = 1) (Y : Spin) : A * (A * Y) = Y := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

private theorem assoc_neg {A : Spin} (h : A * A = -1) (Y : Spin) : A * (A * Y) = -Y := by
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.one_mul]

/-- The products of the matrices that occur in the weights, in a fixed order. -/
local macro "clifford" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [breitSum, sdRestSpinSum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_neg, neg_neg, $ls,*]
             match_scalars <;> grind))

private theorem weight_eq {m E s : ℂ} (h : s ^ 2 = E ^ 2 - m ^ 2) (a : Fin 3) (μ : Fin 4) :
    (m * (4 * E ^ 2)) • ((breitSum m E + s • gamma a.succ) * gammaLower μ *
        (breitSum m E - s • gamma a.succ)) -
      (if μ = 0 then 2 * E * (4 * E ^ 2 - 6 * m ^ 2) else 0) •
        ((breitSum m E + s • gamma a.succ) * (breitSum m E - s • gamma a.succ)) =
      (2 * s) • oddWeight m E a μ + (4 * s ^ 2) • evenWeight m E a μ := by
  have h0 := gamma_zero_mul_gamma_zero
  have ha := gamma_sq a
  have h1 : gamma a.succ * gamma 0 = -(gamma 0 * gamma a.succ) := gamma_swap (Fin.succ_ne_zero a)
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨b, rfl⟩
  · simp only [oddWeight, evenWeight, ite_true, lower_zero]
    clifford [h0, ha, h1, assoc_one h0, assoc_neg ha, assoc_swap h1]
  by_cases hb : b = a
  · subst hb
    simp only [oddWeight, evenWeight, ite_true, ite_false, lower_succ, Fin.succ_ne_zero]
    clifford [h0, ha, h1, assoc_one h0, assoc_neg ha, assoc_swap h1]
  · have hba : b.succ ≠ a.succ := fun h => hb (Fin.succ_injective _ h)
    have h2 : gamma b.succ * gamma 0 = -(gamma 0 * gamma b.succ) :=
      gamma_swap (Fin.succ_ne_zero b)
    have h3 : gamma b.succ * gamma a.succ = -(gamma a.succ * gamma b.succ) := gamma_swap hba
    simp only [oddWeight, evenWeight, ite_false, lower_succ, Fin.succ_ne_zero, hba]
    clifford [h0, ha, h1, h2, h3, assoc_one h0, assoc_neg ha, assoc_swap h1, assoc_swap h2,
      assoc_swap h3]

private theorem oddWeight_rest (m : ℂ) (a : Fin 3) (μ : Fin 4) : oddWeight m m a μ =
    -(m ^ 4) • (sdRestSpinSum * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) *
      sdRestSpinSum) := by
  have h0 := gamma_zero_mul_gamma_zero
  have ha := gamma_sq a
  have h1 : gamma a.succ * gamma 0 = -(gamma 0 * gamma a.succ) := gamma_swap (Fin.succ_ne_zero a)
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨b, rfl⟩
  · simp only [oddWeight, ite_true, lower_zero]
    clifford [h0, ha, h1, assoc_one h0, assoc_neg ha, assoc_swap h1]
  by_cases hb : b = a
  · subst hb
    simp only [oddWeight, ite_false, lower_succ, Fin.succ_ne_zero]
    clifford [h0, ha, h1, assoc_one h0, assoc_neg ha, assoc_swap h1]
  · have hba : b.succ ≠ a.succ := fun h => hb (Fin.succ_injective _ h)
    have h2 : gamma b.succ * gamma 0 = -(gamma 0 * gamma b.succ) :=
      gamma_swap (Fin.succ_ne_zero b)
    have h3 : gamma b.succ * gamma a.succ = -(gamma a.succ * gamma b.succ) := gamma_swap hba
    simp only [oddWeight, ite_false, lower_succ, Fin.succ_ne_zero]
    clifford [h0, ha, h1, h2, h3, assoc_one h0, assoc_neg ha, assoc_swap h1, assoc_swap h2,
      assoc_swap h3]

private theorem evenWeight_rest (m : ℂ) (a : Fin 3) (μ : Fin 4) : evenWeight m m a μ =
    m ^ 3 • ((1 / 2 : ℂ) • (sdRestSpinSum * (gammaLower μ * gamma a.succ -
        gamma a.succ * gammaLower μ) * gamma a.succ -
      gamma a.succ * (gammaLower μ * gamma a.succ - gamma a.succ * gammaLower μ) *
        sdRestSpinSum) + (3 : ℂ) • (sdRestSpinSum * gammaLower μ * sdRestSpinSum)) := by
  have h0 := gamma_zero_mul_gamma_zero
  have ha := gamma_sq a
  have h1 : gamma a.succ * gamma 0 = -(gamma 0 * gamma a.succ) := gamma_swap (Fin.succ_ne_zero a)
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨b, rfl⟩
  · simp only [evenWeight, ite_true, lower_zero]
    clifford [h0, ha, h1, assoc_one h0, assoc_neg ha, assoc_swap h1]
  by_cases hb : b = a
  · subst hb
    simp only [evenWeight, ite_true, ite_false, lower_succ, Fin.succ_ne_zero]
    clifford [h0, ha, h1, assoc_one h0, assoc_neg ha, assoc_swap h1]
  · have hba : b.succ ≠ a.succ := fun h => hb (Fin.succ_injective _ h)
    have h2 : gamma b.succ * gamma 0 = -(gamma 0 * gamma b.succ) :=
      gamma_swap (Fin.succ_ne_zero b)
    have h3 : gamma b.succ * gamma a.succ = -(gamma a.succ * gamma b.succ) := gamma_swap hba
    simp only [evenWeight, ite_false, lower_succ, Fin.succ_ne_zero, hba]
    clifford [h0, ha, h1, h2, h3, assoc_one h0, assoc_neg ha, assoc_swap h1, assoc_swap h2,
      assoc_swap h3]

/-! ### The kinematics -/

section Kin

variable {m : ℝ} (hm : 0 < m) (a : Fin 3) (t : ℝ)

theorem halfMom_apply (μ : Fin 4) : halfMom m a t μ =
    if μ = 0 then Real.sqrt (m ^ 2 + (t / 2) ^ 2) else if μ = a.succ then t / 2 else 0 := by
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨b, rfl⟩
  · simp [halfMom, restMomentum, axis]
  · fin_cases b <;> simp [halfMom, restMomentum, axis, Pi.single_apply]

theorem halfMom_zero_apply : halfMom m a t 0 = Real.sqrt (m ^ 2 + (t / 2) ^ 2) := by
  rw [halfMom_apply, ite_eq_left rfl]

theorem halfMom_sub : halfMom m a t - halfMom m a (-t) = t • axis a := by
  rw [halfMom, halfMom, neg_div, neg_sq, add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  ring

theorem dot_halfMom : Minkowski.dot (halfMom m a t) (halfMom m a t) = -m ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ m ^ 2 + (t / 2) ^ 2 by positivity)
  fin_cases a <;> simp [Minkowski.dot_eq, halfMom_apply] <;> nlinarith

theorem dot_halfMom_sub : Minkowski.dot (halfMom m a t - halfMom m a (-t))
    (halfMom m a t - halfMom m a (-t)) = t ^ 2 := by
  rw [halfMom_sub]
  fin_cases a <;> simp [Minkowski.dot_eq, axis] <;> ring

theorem slash_halfMom : slash (halfMom m a t) =
    -((Real.sqrt (m ^ 2 + (t / 2) ^ 2) : ℝ) : ℂ) • gamma 0 + ((t / 2 : ℝ) : ℂ) • gamma a.succ := by
  fin_cases a <;> simp [slash, Fin.sum_univ_four, Minkowski.lower_eq, halfMom_apply] <;>
    rw [← Complex.coe_smul] <;> push_cast <;> rfl

theorem lower_halfMom_add (μ : Fin 4) :
    Minkowski.lower (halfMom m a t + halfMom m a (-t)) μ =
      if μ = 0 then -(2 * Real.sqrt (m ^ 2 + (t / 2) ^ 2)) else 0 := by
  fin_cases a <;> fin_cases μ <;>
    simp [Minkowski.lower_eq, halfMom_apply, neg_div] <;> ring

include hm in
theorem isPairQ_halfMom (ht : t ≠ 0) : IsPairQ m (halfMom m a t) (halfMom m a (-t)) := by
  refine ⟨dot_halfMom a t, dot_halfMom a (-t), ?_, ?_, ?_⟩
  · rw [halfMom_zero_apply]; positivity
  · rw [halfMom_zero_apply]; positivity
  · rw [dot_halfMom_sub]; positivity

/-- **The Pauli projection at a pair with fixed average direction.** -/
theorem formFactorProj₂_breit (e : ℝ) (V : Fin 4 → Spin) :
    let E : ℂ := (Real.sqrt (m ^ 2 + (t / 2) ^ 2) : ℝ)
    formFactorProj₂ e m (halfMom m a t) (halfMom m a (-t)) V =
      m / (e * (t : ℂ) ^ 2 * (4 * E ^ 2) ^ 2) * ∑ μ, trace (V μ *
        ((t : ℂ) • oddWeight m E a μ + (t : ℂ) ^ 2 • evenWeight m E a μ)) := by
  intro E
  have hE : ((t / 2 : ℝ) : ℂ) ^ 2 = E ^ 2 - (m : ℂ) ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ m ^ 2 + (t / 2) ^ 2 by positivity)
    simp only [E]
    rw [← ofReal_pow, ← ofReal_pow, h]
    push_cast
    ring
  have hs : (t : ℂ) = 2 * ((t / 2 : ℝ) : ℂ) := by push_cast; ring
  have hD : 4 * (m : ℂ) ^ 2 + ((t ^ 2 : ℝ) : ℂ) = 4 * E ^ 2 := by
    push_cast at hE ⊢
    linear_combination 4 * hE
  have h1 : (m : ℂ) • (1 : Spin) - slash (halfMom m a t) =
      breitSum m E - ((t / 2 : ℝ) : ℂ) • gamma a.succ := by
    rw [slash_halfMom, breitSum]; module
  have h2 : (m : ℂ) • (1 : Spin) - slash (halfMom m a (-t)) =
      breitSum m E + ((t / 2 : ℝ) : ℂ) • gamma a.succ := by
    rw [slash_halfMom, breitSum, neg_div, neg_sq]
    push_cast
    module
  have hw (μ : Fin 4) := weight_eq hE a μ
  simp only [formFactorProj₂, traceGammaProj, traceVecProj, dot_halfMom_sub, h1, h2, hD,
    lower_halfMom_add]
  rw [show ((t ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 by push_cast; rfl, mul_div_right_comm]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h3 : (t : ℂ) ^ 2 = 4 * ((t / 2 : ℝ) : ℂ) ^ 2 := by push_cast; ring
  rw [h3]
  rw [show (t : ℂ) • oddWeight (m : ℂ) E a μ = (2 * ((t / 2 : ℝ) : ℂ)) • oddWeight (m : ℂ) E a μ by
    rw [← hs], ← hw μ, Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul]
  set S₁ := breitSum (m : ℂ) E - ((t / 2 : ℝ) : ℂ) • gamma a.succ
  set S₂ := breitSum (m : ℂ) E + ((t / 2 : ℝ) : ℂ) • gamma a.succ
  have h4 : trace (S₁ * V μ * S₂ * gammaLower μ) = trace (V μ * (S₂ * gammaLower μ * S₁)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h5 : trace (S₁ * V μ * S₂) = trace (V μ * (S₂ * S₁)) := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [h4, h5, hE]
  split_ifs
  · push_cast
    simp only [E]
    ring
  · push_cast
    ring

end Kin

/-! ### The limit -/

section Limit

variable {m : ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Spin}

/-- The derivative of the vertex function in the transfer at fixed average momentum. -/
noncomputable def restSlope (m : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Spin) (a : Fin 3)
    (μ : Fin 4) : Spin := Matrix.of fun i j => deriv (fun t : ℝ =>
  A (restMomentum m + (t / 2) • axis a) (restMomentum m - (t / 2) • axis a) μ i j) 0

theorem halfMom_rest (hm : 0 < m) (a : Fin 3) : halfMom m a 0 = restMomentum m := by
  simp [halfMom, Real.sqrt_sq hm.le]

theorem hasDerivAt_halfMom (hm : 0 < m) (a : Fin 3) :
    HasDerivAt (halfMom m a) ((1 / 2 : ℝ) • axis a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => m ^ 2 + (t / 2) ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).pow 2).const_add (m ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (m ^ 2 + (t / 2) ^ 2)) 0 0 := by
    simpa using h1.sqrt (by positivity)
  refine hasDerivAt_pi.2 fun μ => ?_
  simp only [halfMom_apply]
  rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨b, rfl⟩
  · simpa [axis] using h2
  · by_cases hb : b = a
    · subst hb
      simpa [axis, Fin.succ_ne_zero] using (hasDerivAt_id (0 : ℝ)).div_const 2
    · have hb' : b.succ ≠ a.succ := fun h => hb (Fin.succ_injective _ h)
      simpa [axis, Fin.succ_ne_zero, hb, hb'] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- The two momenta of a pair. -/
theorem hasDerivAt_pair (hm : 0 < m) (a : Fin 3) :
    HasDerivAt (fun t => (halfMom m a t, halfMom m a (-t)))
      ((1 / 2 : ℝ) • axis a, -((1 / 2 : ℝ) • axis a)) 0 := by
  refine (hasDerivAt_halfMom hm a).prodMk ?_
  have h0 : HasDerivAt (halfMom m a) ((1 / 2 : ℝ) • axis a) (-(0 : ℝ)) := by
    rw [neg_zero]; exact hasDerivAt_halfMom hm a
  have h := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  simpa [Function.comp_def] using h

theorem hasDerivAt_vertex (hm : 0 < m) (hA : LinkDiff m A) (a : Fin 3) (μ i j : Fin 4) :
    HasDerivAt (fun t => A (halfMom m a t) (halfMom m a (-t)) μ i j) (restSlope m A a μ i j) 0 := by
  have h0 : (halfMom m a 0, halfMom m a (-0)) = (restMomentum m, restMomentum m) := by
    rw [neg_zero, halfMom_rest hm]
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hA μ i j).hasFDerivAt
    (hasDerivAt_pair hm a) h0.symm
  have h2 : HasDerivAt (fun t : ℝ => (restMomentum m + (t / 2) • axis a,
      restMomentum m - (t / 2) • axis a)) ((1 / 2 : ℝ) • axis a, -((1 / 2 : ℝ) • axis a)) 0 := by
    have h : HasDerivAt (fun t : ℝ => (t / 2) • axis a) ((1 / 2 : ℝ) • axis a) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const (axis a)
    exact (h.const_add _).prodMk (h.const_sub _)
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hA μ i j).hasFDerivAt h2
    (by simp)
  have e : restSlope m A a μ i j = _ := h3.deriv
  rw [e]
  exact h1

/-- **The limit of the Pauli projection for one axis**, summed over the two signs of the
transfer. -/
theorem tendsto_breit_add (hm : 0 < m) {e : ℝ} (hA : LinkDiff m A) (a : Fin 3) :
    Tendsto (fun t : ℝ =>
      formFactorProj₂ e m (halfMom m a t) (halfMom m a (-t))
        (A (halfMom m a t) (halfMom m a (-t))) +
      formFactorProj₂ e m (halfMom m a (-t)) (halfMom m a t)
        (A (halfMom m a (-t)) (halfMom m a t))) (𝓝[>] 0)
      (𝓝 (2 * ((e : ℂ)⁻¹ * axisPauliValue a (A (restMomentum m) (restMomentum m))
        fun a μ => (m : ℂ) • restSlope m A a μ))) := by
  set B : ℝ → Fin 4 → Spin := fun t => A (halfMom m a t) (halfMom m a (-t)) with hB
  let Em : ℝ → ℂ := fun t => (Real.sqrt (m ^ 2 + (t / 2) ^ 2) : ℝ)
  have hE : Tendsto Em (𝓝[>] 0) (𝓝 m) := by
    have : Continuous Em := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [Em, Real.sqrt_sq hm.le] using h
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have hd (μ i j : Fin 4) : HasDerivAt (fun t => B t μ i j) (restSlope m A a μ i j) 0 :=
    hasDerivAt_vertex hm hA a μ i j
  have hd' (μ i j : Fin 4) : HasDerivAt (fun t => B (-t) μ i j) (-restSlope m A a μ i j) 0 := by
    have h0 : HasDerivAt (fun t => B t μ i j) (restSlope m A a μ i j) (-(0 : ℝ)) := by
      rw [neg_zero]; exact hd μ i j
    have h := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using h
  have hB0 : B 0 = A (restMomentum m) (restMomentum m) := by
    simp only [hB, neg_zero, halfMom_rest hm]
  -- the odd and the even part of the vertex
  have hodd : Tendsto (fun t : ℝ => (fun μ => (t : ℂ)⁻¹ • (B t μ - B (-t) μ) : Fin 4 → Spin))
      (𝓝[>] 0) (𝓝 fun μ => (2 : ℂ) • restSlope m A a μ) := by
    refine tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := ((hd μ i j).sub (hd' μ i j)).tendsto_slope_zero_right
    refine (h.congr fun t => ?_).trans_eq ?_
    · simp [← ofReal_inv]
    · congr 1
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
  have heven : Tendsto (fun t : ℝ => (fun μ => B t μ + B (-t) μ : Fin 4 → Spin)) (𝓝[>] 0)
      (𝓝 fun μ => (2 : ℂ) • B 0 μ) := by
    refine tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := ((hd μ i j).continuousAt.add (hd' μ i j).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine h.trans_eq ?_
    simp [two_mul]
  -- the projection as a continuous function of the two parts
  let Ψ : (Fin 4 → Spin) × (Fin 4 → Spin) × ℂ → ℂ := fun x =>
    ∑ μ, (trace (x.1 μ * oddWeight m x.2.2 a μ) + trace (x.2.1 μ * evenWeight m x.2.2 a μ))
  have ho (μ : Fin 4) : Continuous fun E : ℂ => oddWeight m E a μ := by
    unfold oddWeight breitSum
    split_ifs <;> fun_prop
  have hev (μ : Fin 4) : Continuous fun E : ℂ => evenWeight m E a μ := by
    unfold evenWeight
    split_ifs <;> fun_prop
  have hΨ : Continuous Ψ := by
    refine continuous_finsetSum _ fun μ _ => ?_
    have h1 := (ho μ).comp (continuous_snd.comp continuous_snd :
      Continuous fun x : (Fin 4 → Spin) × (Fin 4 → Spin) × ℂ => x.2.2)
    have h2 := (hev μ).comp (continuous_snd.comp continuous_snd :
      Continuous fun x : (Fin 4 → Spin) × (Fin 4 → Spin) × ℂ => x.2.2)
    simp only [Function.comp_def] at h1 h2
    fun_prop
  have hl := (hΨ.tendsto _).comp (hodd.prodMk_nhds (heven.prodMk_nhds hE))
  have hc : Tendsto (fun t => (m : ℂ) / (e * (4 * Em t ^ 2) ^ 2)) (𝓝[>] 0)
      (𝓝 ((m : ℂ) / (e * (4 * (m : ℂ) ^ 2) ^ 2))) := by
    by_cases he : (e : ℂ) = 0
    · simp [he]
    · exact tendsto_const_nhds.div (((hE.pow 2).const_mul 4).pow 2 |>.const_mul _)
        (mul_ne_zero he (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hm'))))
  refine ((hc.mul hl).congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h1 := formFactorProj₂_breit (m := m) a t e (B t)
    have h2 := formFactorProj₂_breit (m := m) a (-t) e (B (-t))
    simp only [neg_neg, neg_div, neg_sq, ofReal_neg] at h1 h2
    have h3 : B (-t) = A (halfMom m a (-t)) (halfMom m a t) := by simp only [hB, neg_neg]
    rw [← h3, h1, h2]
    simp only [Function.comp_apply, Ψ, Em]
    have h4 (S D : ℂ) : (m : ℂ) / (e * D) * S = m / (e * (t : ℂ) ^ 2 * D) * ((t : ℂ) ^ 2 * S) := by
      have h5 (u : ℂ) : u * S = u / (t : ℂ) ^ 2 * ((t : ℂ) ^ 2 * S) := by field_simp
      rw [mul_right_comm (e : ℂ), ← div_div _ (e * D : ℂ)]
      exact h5 _
    rw [← mul_add, ← Finset.sum_add_distrib, h4, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun μ _ => ?_)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      trace_add, trace_sub, trace_smul, smul_eq_mul]
    field_simp
    ring
  · congr 1
    simp only [Ψ, axisPauliValue, hB0, oddWeight_rest, evenWeight_rest]
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, trace_add, trace_sub, trace_smul, trace_neg, smul_eq_mul,
      trace_mul_comm (A _ _ μ), trace_mul_comm (restSlope m A a μ)]
    field_simp
    ring

/-- **The soft Pauli limit without covariance of the vertex function.** Let `Lim` be a covariant
family of vertices at mass `m`, and let `A` be a vertex function that is differentiable at the rest
pair. If on the pairs near rest the Pauli projection of the family is that of `A`, then the Pauli
projection at the canonical pair with `q² = Q` tends to `e⁻¹ * linkProj m A` as `Q → 0⁺`. -/
theorem tendsto_pauliAtCanonical_of_proj_eq {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) →
    (Fin 4 → Spin) → Prop} {e : ℝ} (H : CovFamily m Lim) (hA : LinkDiff m A)
    (h : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), IsPairQ m x.1 x.2 → ∀ V, Lim x.1 x.2 V →
      formFactorProj₂ e m x.1 x.2 V = formFactorProj₂ e m x.1 x.2 (A x.1 x.2)) :
    Tendsto (CovFamily.pauliAtCanonical Lim e m) (𝓝[>] 0) (𝓝 ((e : ℂ)⁻¹ * linkProj m A)) := by
  have hm := H.pos
  set F := CovFamily.pauliAtCanonical Lim e m
  -- the canonical projection from each axis and sign
  have key (a : Fin 3) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      formFactorProj₂ e m (halfMom m a t) (halfMom m a (-t))
        (A (halfMom m a t) (halfMom m a (-t))) = F (t ^ 2) ∧
      formFactorProj₂ e m (halfMom m a (-t)) (halfMom m a t)
        (A (halfMom m a (-t)) (halfMom m a t)) = F (t ^ 2) := by
    have h0 : Tendsto (fun t => (halfMom m a t, halfMom m a (-t))) (𝓝 0)
        (𝓝 (restMomentum m, restMomentum m)) := by
      have := (hasDerivAt_pair hm a).continuousAt.tendsto
      simpa [halfMom_rest hm] using this
    have h1 : Tendsto (fun t => (halfMom m a (-t), halfMom m a t)) (𝓝 0)
        (𝓝 (restMomentum m, restMomentum m)) :=
      ((continuous_swap.tendsto _).comp h0)
    filter_upwards [(h0.mono_left nhdsWithin_le_nhds).eventually h,
      (h1.mono_left nhdsWithin_le_nhds).eventually h, self_mem_nhdsWithin] with t h2 h3 ht
    have ht' : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    have p1 := isPairQ_halfMom hm a t ht'
    have p2 := isPairQ_halfMom hm a (-t) (neg_ne_zero.2 ht')
    have d1 := dot_halfMom_sub (m := m) a t
    have d2 := dot_halfMom_sub (m := m) a (-t)
    rw [neg_neg] at p2 d2
    rw [neg_sq] at d2
    obtain ⟨V, hV⟩ := H.exists' _ _ p1
    obtain ⟨W, hW⟩ := H.exists' _ _ p2
    rw [← h2 p1 V hV, ← h3 p2 W hW, H.formFactorProj₂_eq_pauliAtCanonical p1 hV,
      H.formFactorProj₂_eq_pauliAtCanonical p2 hW, d1, d2]
    exact ⟨rfl, rfl⟩
  have hs : Tendsto (fun t : ℝ => F (t ^ 2)) (𝓝[>] 0) (𝓝 ((e : ℂ)⁻¹ * linkProj m A)) := by
    have hl := (((tendsto_breit_add (e := e) hm hA 0).add (tendsto_breit_add (e := e) hm hA 1)).add
      (tendsto_breit_add (e := e) hm hA 2)).div_const 6
    refine (hl.congr' ?_).trans_eq ?_
    · filter_upwards [key 0, key 1, key 2] with t h0 h1 h2
      rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
      ring
    · congr 1
      rw [show linkProj m A = seCovPauliValue (A (restMomentum m) (restMomentum m))
        fun a μ => (m : ℂ) • restSlope m A a μ from rfl, seCovPauliValue_eq_axis_mean]
      ring
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Q hQ using Real.sqrt_pos.2 hQ
  refine (hs.comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q hQ
  rw [Function.comp_apply, Real.sq_sqrt (le_of_lt hQ)]

end Limit

end QED.FourLoop.SetThree

end
