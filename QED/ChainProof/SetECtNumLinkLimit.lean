/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkAmp
public import QED.ChainProof.SetEJetTraceBoost

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# The projection `linkProj` is the soft Pauli limit

Let the vertices `A p' p` near the rest momentum belong to a covariant family `Lim` on the on-shell
pairs, and let `A` be differentiable at the rest momentum, jointly in `p'` and `p`. Then the Pauli
projection of the family at the canonical momenta tends to `e⁻¹ * linkProj m A` as `q² → 0⁺`
(`tendsto_pauliAtCanonical_linkProj`).

The derivative in `linkProj` is at fixed average momentum, and the canonical pair has its incoming
momentum at rest. The difference of the two is `boostVertex`; it is computed from the covariance on
the pairs `(L_{-x} P, P)` and `(P, L_x P)`, where `L_x` is the boost along a spatial axis
(`linkDer_add`). Covariance of `A` off the mass shell is not used.
-/

public section

open Complex Matrix Filter Topology
open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.LimitCovariance
open QED.ChainProof.SetEJet QED.ChainProof.SetDPauli QED.ThreeLoopE.SetETrace

namespace QED.ChainProof.SetECtNumLink

/-- The derivative of a vertex function at the rest momentum, in the direction `v` of `(p', p)`. -/
@[expose] noncomputable def linkDer (m : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex)
    (v : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Vertex := fun μ => Matrix.of fun i j =>
  fderiv ℝ (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => A x.1 x.2 μ i j)
    (restMomentum m, restMomentum m) v

/-- Joint differentiability of a vertex function at the rest momentum, entrywise. -/
@[expose] def LinkDiff (m : ℝ) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex) : Prop :=
  ∀ μ i j, DifferentiableAt ℝ (fun x : (Fin 4 → ℝ) × (Fin 4 → ℝ) => A x.1 x.2 μ i j)
    (restMomentum m, restMomentum m)

variable {m : ℝ} {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex}

private theorem linkDer_smul (c : ℝ) (v : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    linkDer m A (c • v) = (c : ℂ) • linkDer m A v := by
  ext μ i j
  simp [linkDer]

private theorem linkDer_add_vec (v w : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    linkDer m A (v + w) = linkDer m A v + linkDer m A w := by
  ext μ i j
  simp [linkDer]

private theorem tendsto_vertex {α : Type*} {l : Filter α} {F : α → Vertex} {B : Vertex}
    (h : ∀ μ i j, Tendsto (fun x => F x μ i j) l (𝓝 (B μ i j))) : Tendsto F l (𝓝 B) :=
  tendsto_pi_nhds.2 fun μ => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h μ i j

private theorem tendsto_slope {F : ℝ → Vertex} {B : Vertex}
    (h : ∀ μ i j, HasDerivAt (fun x => F x μ i j) (B μ i j) 0) :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ • (F x - F 0)) (𝓝[>] 0) (𝓝 B) := by
  refine tendsto_vertex fun μ i j => ?_
  have h' := (h μ i j).tendsto_slope_zero_right
  simpa [Complex.real_smul] using h'

/-- The slope of a differentiable vertex function along a curve through the rest momentum. -/
private theorem tendsto_slope_curve (hA : LinkDiff m A) {γ : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    {v : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = (restMomentum m, restMomentum m)) :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ • (A (γ x).1 (γ x).2 - A (restMomentum m) (restMomentum m)))
      (𝓝[>] 0) (𝓝 (linkDer m A v)) := by
  have h := tendsto_slope (F := fun x => A (γ x).1 (γ x).2) (B := linkDer m A v) fun μ i j =>
    ((hA μ i j).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ h0.symm)
  simpa only [h0] using h

/-! ### On-shell pairs near the rest momentum -/

private theorem axisBoost_rest (a : Fin 3) (m x : ℝ) : axisBoost a x *ᵥ restMomentum m =
    (Real.sqrt (1 + x ^ 2)) • restMomentum m + (m * x) • axis a := by
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [axisBoost, restMomentum, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

private theorem axisBoost_zero_rest (a : Fin 3) (m : ℝ) :
    axisBoost a 0 *ᵥ restMomentum m = restMomentum m := by
  simp [axisBoost_rest]

private theorem hasDerivAt_axisBoost_rest (a : Fin 3) (m : ℝ) :
    HasDerivAt (fun x => axisBoost a x *ᵥ restMomentum m) (m • axis a) 0 := by
  have h₁ : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2)) 0 0 := by
    have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
    simpa using h.sqrt (by simp)
  have h₂ : HasDerivAt (fun x : ℝ => m * x) m 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul m
  simp only [axisBoost_rest]
  exact ((h₁.smul_const (restMomentum m)).fun_add (h₂.smul_const (axis a))).congr_deriv (by simp)

private theorem axisBoost_neg_rest (a : Fin 3) (m x : ℝ) :
    axisBoost a x *ᵥ (axisBoost a (-x) *ᵥ restMomentum m) = restMomentum m := by
  have h : Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) = 1 + x ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [axisBoost, restMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination m * h

private theorem isPairQ_axisBoost (hm : 0 < m) (a : Fin 3) {x : ℝ} (hx : x ≠ 0) :
    IsPairQ m (axisBoost a x *ᵥ restMomentum m) (restMomentum m) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have h : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : 1 < Real.sqrt (1 + x ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  refine ⟨?_, dot_restMomentum, ?_, restMomentum_pos hm, ?_⟩
  · rw [(isSpinLift_axisBoost a x).dot_mulVec, dot_restMomentum]
  · rw [axisBoost_rest]
    simp [restMomentum, axis]
    positivity
  · have e : Minkowski.dot (axisBoost a x *ᵥ restMomentum m - restMomentum m)
        (axisBoost a x *ᵥ restMomentum m - restMomentum m) =
        m ^ 2 * (2 * (Real.sqrt (1 + x ^ 2) - 1)) := by
      rw [axisBoost_rest]
      simp only [Minkowski.dot_eq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis]
      fin_cases a <;> simp [restMomentum] <;> linear_combination (-m ^ 2) * h
    rw [e]
    have : 0 < Real.sqrt (1 + x ^ 2) - 1 := by linarith
    positivity

/-- The canonical pair is the boost of the rest momentum along the first axis. -/
private theorem boostMomentum_eq (hm : 0 < m) {Q : ℝ} (hQ : 0 ≤ Q) :
    boostMomentum m Q = axisBoost 0 (Real.sqrt (Q + Q ^ 2 / (4 * m ^ 2)) / m) *ᵥ
      restMomentum m := by
  have h : Real.sqrt (1 + (Real.sqrt (Q + Q ^ 2 / (4 * m ^ 2)) / m) ^ 2) =
      1 + Q / (2 * m ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)]
    field_simp
    ring
  rw [axisBoost_rest, h]
  funext i
  fin_cases i <;> simp [boostMomentum, restMomentum, axis] <;> field_simp

private theorem tendsto_curve {γ : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ)}
    {v : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = (restMomentum m, restMomentum m)) :
    Tendsto γ (𝓝[>] 0) (𝓝 (restMomentum m, restMomentum m)) :=
  h0 ▸ hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem hasDerivAt_out (a : Fin 3) (m : ℝ) :
    HasDerivAt (fun x => (axisBoost a x *ᵥ restMomentum m, restMomentum m))
      (m • (axis a, (0 : Fin 4 → ℝ))) 0 := by
  simpa using (hasDerivAt_axisBoost_rest a m).prodMk (hasDerivAt_const (0 : ℝ) (restMomentum m))

private theorem hasDerivAt_in (a : Fin 3) (m : ℝ) :
    HasDerivAt (fun x => (restMomentum m, axisBoost a x *ᵥ restMomentum m))
      (m • ((0 : Fin 4 → ℝ), axis a)) 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) (restMomentum m)).prodMk (hasDerivAt_axisBoost_rest a m)

private theorem hasDerivAt_out_neg (a : Fin 3) (m : ℝ) :
    HasDerivAt (fun x => (axisBoost a (-x) *ᵥ restMomentum m, restMomentum m))
      ((-m) • (axis a, (0 : Fin 4 → ℝ))) 0 := by
  have h := HasDerivAt.scomp_of_eq (0 : ℝ) (hasDerivAt_out a m) (hasDerivAt_neg (0 : ℝ)) (by simp)
  simpa [Function.comp_def] using h

/-! ### Covariance of the derivatives -/

private theorem vecAct_smul_sub (L : Matrix (Fin 4) (Fin 4) ℝ) (c : ℂ) (B C : Vertex) (μ : Fin 4) :
    vecAct L (c • (B - C)) μ = c • (vecAct L B μ - vecAct L C μ) := by
  simp only [vecAct, Pi.smul_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
    smul_comm _ c, ← Finset.smul_sum]

variable {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex → Prop}

/-- The derivative in `p'` is covariant under the cyclic rotation. -/
private theorem linkDer_cyc (H : CovFamily m Lim) (hA : LinkDiff m A)
    (hLim : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), IsPairQ m x.1 x.2 →
      Lim x.1 x.2 (A x.1 x.2))
    (hV : IsCovariantUnder cycC spinC spinCInv (A (restMomentum m) (restMomentum m)))
    (a : Fin 3) (ρ : Fin 4) :
    spinC * linkDer m A (axis (a + 1), 0) ρ * spinCInv =
      vecAct cycC (linkDer m A (axis a, 0)) ρ := by
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 H.pos.ne'
  have hrot (x : ℝ) : cycC *ᵥ (axisBoost a x *ᵥ restMomentum m) =
      axisBoost (a + 1) x *ᵥ restMomentum m := by
    simp only [axisBoost_rest, Matrix.mulVec_add, Matrix.mulVec_smul, cycC_mulVec_rest]
    congr 2
    funext i
    fin_cases a <;> fin_cases i <;>
      simp [cycC, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h₁ := tendsto_slope_curve hA (hasDerivAt_out a m) (by simp [axisBoost_zero_rest])
  have h₂ := tendsto_slope_curve hA (hasDerivAt_out (a + 1) m) (by simp [axisBoost_zero_rest])
  have hl := ((show Continuous fun B : Vertex => spinC * B ρ * spinCInv by fun_prop).tendsto _).comp
    h₂
  have hr := ((show Continuous fun B : Vertex => vecAct cycC B ρ by
    unfold vecAct; fun_prop).tendsto _).comp h₁
  have key := tendsto_nhds_unique hl (hr.congr' ?_)
  · have h := vecAct_smul_sub cycC (m : ℂ) (linkDer m A (axis a, 0)) 0 ρ
    have h0 : vecAct cycC (0 : Vertex) ρ = 0 := by simp [vecAct]
    rw [sub_zero, h0, sub_zero] at h
    rw [linkDer_smul, linkDer_smul, h] at key
    simpa only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj hmC] using key
  · filter_upwards [(tendsto_curve (hasDerivAt_out a m)
        (by simp [axisBoost_zero_rest])).eventually hLim,
      (tendsto_curve (hasDerivAt_out (a + 1) m) (by simp [axisBoost_zero_rest])).eventually hLim,
      self_mem_nhdsWithin] with x hx hx' hpos
    have hq := isPairQ_axisBoost H.pos a (ne_of_gt hpos)
    have hq' := isPairQ_axisBoost H.pos (a + 1) (ne_of_gt hpos)
    have h := H.cov _ _ _ isSpinLift_cycC _ _ hq (by rw [hrot]; exact hq'.2.2.1)
      (by rw [cycC_mulVec_rest]; exact hq'.2.2.2.1) _ _ (hx hq)
      (by rw [hrot, cycC_mulVec_rest]; exact hx' hq') ρ
    simp only [Function.comp_apply, vecAct_smul_sub, ← h, ← hV ρ, Pi.smul_apply, Pi.sub_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- The conjugate of the boosted vertex. -/
private noncomputable def boostConj (a : Fin 3) (x : ℝ) (B : Vertex) : Vertex := fun μ =>
  axisBoostSpinInv a x * vecAct (axisBoost a x) B μ * axisBoostSpin a x

private theorem boostConj_zero (a : Fin 3) (B : Vertex) : boostConj a 0 B = B := by
  have hS : axisBoostSpin a 0 = (2 : ℂ) • 1 := by simp [axisBoostSpin]; norm_num
  have hT : axisBoostSpinInv a 0 = (1 / 2 : ℂ) • 1 := by
    simp [axisBoostSpinInv, smul_smul]; norm_num
  have hL : axisBoost a 0 = 1 := by
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [axisBoost]
  funext μ
  simp [boostConj, hS, hT, hL, vecAct, Matrix.one_apply, smul_smul]

private theorem continuous_boostConj (a : Fin 3) :
    Continuous fun y : ℝ × Vertex => boostConj a y.1 y.2 := by
  have hc : Continuous fun y : ℝ × Vertex => (Real.sqrt (1 + y.1 ^ 2) : ℂ) := by fun_prop
  have hS : Continuous fun y : ℝ × Vertex => axisBoostSpin a y.1 := by
    unfold axisBoostSpin; fun_prop
  have hT : Continuous fun y : ℝ × Vertex => axisBoostSpinInv a y.1 := by
    unfold axisBoostSpinInv
    have h : Continuous fun y : ℝ × Vertex => 2 * (1 + (Real.sqrt (1 + y.1 ^ 2) : ℂ)) := by
      fun_prop
    refine (h.inv₀ fun y => ?_).smul (by fun_prop)
    exact mul_ne_zero two_ne_zero
      (by exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.sqrt (1 + y.1 ^ 2)).ne')
  have hL (i j : Fin 4) : Continuous fun y : ℝ × Vertex => axisBoost a y.1 i j := by
    simp only [axisBoost, Matrix.of_apply]
    split_ifs <;> fun_prop
  refine continuous_pi fun μ => (hT.mul ?_).mul hS
  unfold vecAct
  exact continuous_finsetSum _ fun ν _ => (continuous_ofReal.comp (hL μ ν)).smul (by fun_prop)

/-- The derivatives of a vertex function in `p'` and in `p` at the rest momentum add up to the
boost term, if its values on on-shell pairs are covariant. -/
theorem linkDer_add (H : CovFamily m Lim) (hA : LinkDiff m A)
    (hLim : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), IsPairQ m x.1 x.2 →
      Lim x.1 x.2 (A x.1 x.2)) (a : Fin 3) :
    (m : ℂ) • (linkDer m A (axis a, 0) + linkDer m A (0, axis a)) =
      boostVertex a (A (restMomentum m) (restMomentum m)) := by
  have h₁ := tendsto_slope_curve hA (hasDerivAt_out_neg a m) (by simp [axisBoost_zero_rest])
  have h₂ := tendsto_slope_curve hA (hasDerivAt_in a m) (by simp [axisBoost_zero_rest])
  set V := A (restMomentum m) (restMomentum m)
  have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₃ := ((continuous_boostConj a).tendsto _).comp (hx0.prodMk_nhds h₁)
  simp only [boostConj_zero] at h₃
  have hS (x : ℝ) := isSpinLift_axisBoost a x
  have h₄ : Tendsto (fun x : ℝ => (x : ℂ)⁻¹ • (boostConj a x V - V)) (𝓝[>] 0)
      (𝓝 (boostVertex a V)) := by
    let U : (Fin 4 → ℝ) → Vertex := fun k => boostConj a (k a.succ / m) V
    have hUx (x : ℝ) : U (axisBoost a x *ᵥ restMomentum m) = boostConj a x V := by
      have : (axisBoost a x *ᵥ restMomentum m) a.succ / m = x := by
        rw [axisBoost_rest]
        have := H.pos.ne'
        fin_cases a <;> simp [restMomentum, axis] <;> field_simp
      simp only [U, this]
    have hU0 : U (restMomentum m) = V := by
      have h := hUx 0
      rwa [axisBoost_zero_rest, boostConj_zero] at h
    have hd := hasDerivAt_boost_vertex a m (U := U) fun x μ => by
      rw [hUx, hU0, boostConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hS x).mul_eq_one,
        Matrix.one_mul, Matrix.mul_assoc, (hS x).mul_eq_one, Matrix.mul_one]
    simp only [hUx, hU0] at hd
    have h := tendsto_slope (F := fun x => boostConj a x V) (B := boostVertex a V) fun μ i j => by
      change HasDerivAt (fun x => (fun μ i j => boostConj a x V μ i j :
        Fin 4 → Fin 4 → Fin 4 → ℂ)) (fun μ i j => boostVertex a V μ i j) 0 at hd
      exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd μ) i) j
    simpa only [boostConj_zero] using h
  have key := tendsto_nhds_unique h₂ ((h₄.add h₃).congr' ?_)
  · rw [linkDer_smul, linkDer_smul] at key
    rw [smul_add, key]
    push_cast
    module
  · filter_upwards [(tendsto_curve (hasDerivAt_out_neg a m)
        (by simp [axisBoost_zero_rest])).eventually hLim,
      (tendsto_curve (hasDerivAt_in a m) (by simp [axisBoost_zero_rest])).eventually hLim,
      self_mem_nhdsWithin] with x hx hx' hpos
    have hq := isPairQ_axisBoost H.pos a (neg_ne_zero.2 (ne_of_gt hpos))
    have hpos' : 0 < (axisBoost a x *ᵥ restMomentum m) 0 :=
      (isPairQ_axisBoost H.pos a (ne_of_gt hpos)).2.2.1
    have hq' := isPairQ_map (hS x) hq (by rw [axisBoost_neg_rest]; exact restMomentum_pos H.pos)
      hpos'
    rw [axisBoost_neg_rest] at hq'
    have h := H.cov _ _ _ (hS x) _ _ hq (by rw [axisBoost_neg_rest]; exact restMomentum_pos H.pos)
      hpos' _ _ (hx hq) (by rw [axisBoost_neg_rest]; exact hx' hq')
    have h' : A (restMomentum m) (axisBoost a x *ᵥ restMomentum m) =
        boostConj a x (A (axisBoost a (-x) *ᵥ restMomentum m) (restMomentum m)) := by
      funext μ
      rw [boostConj, ← h μ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hS x).mul_eq_one',
        Matrix.one_mul, Matrix.mul_assoc, (hS x).mul_eq_one', Matrix.mul_one]
    have hlin (c : ℂ) (B C : Vertex) :
        boostConj a x (c • (B - C)) = c • (boostConj a x B - boostConj a x C) := by
      funext μ
      simp only [boostConj, vecAct_smul_sub, Pi.smul_apply, Pi.sub_apply, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Function.comp_apply, h', hlin]
    module

/-! ### The limit -/

/-- The derivative in `linkProj`, from the partial derivatives. -/
private theorem deriv_symmetric (hA : LinkDiff m A) (a : Fin 3) (μ i j : Fin 4) :
    deriv (fun t : ℝ => A (restMomentum m + (t / 2) • axis a)
      (restMomentum m - (t / 2) • axis a) μ i j) 0 =
      ((1 / 2 : ℂ) • (linkDer m A (axis a, 0) - linkDer m A (0, axis a))) μ i j := by
  have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
  have hγ : HasDerivAt (fun t : ℝ => (restMomentum m + (t / 2) • axis a,
      restMomentum m - (t / 2) • axis a))
      ((1 / 2 : ℝ) • (axis a, (0 : Fin 4 → ℝ)) + (-1 / 2 : ℝ) • ((0 : Fin 4 → ℝ), axis a)) 0 := by
    have h := ((ht.smul_const (axis a)).const_add (restMomentum m)).prodMk
      ((ht.smul_const (axis a)).const_sub (restMomentum m))
    refine h.congr_deriv ?_
    ext k <;> simp
    ring
  have h := (hA μ i j).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  refine h.deriv.trans ?_
  change linkDer m A _ μ i j = _
  rw [linkDer_add_vec, linkDer_smul, linkDer_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **`linkProj` is the soft Pauli limit.** Let `Lim` be a covariant family of vertices at mass `m`
and let `A` be a vertex function that is differentiable at the rest momentum, jointly in `p'` and
`p`, and whose values at the on-shell pairs near the rest momentum belong to the family. Then the
Pauli projection at the canonical pair with `q² = Q` tends to `e⁻¹ * linkProj m A` as `Q → 0⁺`. -/
theorem tendsto_pauliAtCanonical_linkProj {e : ℝ} (H : CovFamily m Lim) (hA : LinkDiff m A)
    (hLim : ∀ᶠ x in 𝓝 (restMomentum m, restMomentum m), IsPairQ m x.1 x.2 →
      Lim x.1 x.2 (A x.1 x.2)) :
    Tendsto (CovFamily.pauliAtCanonical Lim e m) (𝓝[>] 0) (𝓝 ((e : ℂ)⁻¹ * linkProj m A)) := by
  classical
  have hm := H.pos
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  set P := restMomentum m with hP
  set V := A P P with hVdef
  let D (a : Fin 3) : Vertex := linkDer m A (axis a, 0)
  -- the value at zero transfer
  have hcov : IsLittleGroupCovariant P P V := by
    refine isLittleGroupCovariant_of_tendsto H fun p' B hp' hB => ?_
    have hpair : Tendsto (fun Q => (p' Q, P)) (𝓝[>] 0) (𝓝 (P, P)) :=
      hp'.prodMk_nhds tendsto_const_nhds
    have h : Tendsto (fun Q => A (p' Q) P) (𝓝[>] 0) (𝓝 V) :=
      tendsto_vertex fun μ i j => (hA μ i j).continuousAt.tendsto.comp hpair
    refine h.congr' ?_
    filter_upwards [hB, hpair.eventually hLim] with Q hQ hQ'
    exact H.unique _ _ hQ.1 _ _ (hQ' hQ.1) hQ.2
  have hcyc : IsCovariantUnder cycC spinC spinCInv V :=
    hcov _ _ _ isSpinLift_cycC.mul_eq_one isSpinLift_cycC.cov (cycC_mulVec_rest m)
      (cycC_mulVec_rest m)
  -- the derivative tensor
  let x (Q : ℝ) : ℝ := Real.sqrt (Q + Q ^ 2 / (4 * m ^ 2)) / m
  let G (Q : ℝ) : Vertex := ((m : ℂ)⁻¹ * (x Q : ℂ)⁻¹) • (A (boostMomentum m Q) P - V)
  let W₀ : Tensor := ![0, -D 0, -D 1, -D 2]
  let W (Q : ℝ) : Tensor := if 0 < Q then ![0, -G Q, -D 1, -D 2] else W₀
  have hW0 : W 0 = W₀ := by simp [W]
  have hxpos {Q : ℝ} (hQ : 0 < Q) : 0 < x Q := by positivity
  have hx : Tendsto x (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous x := by fun_prop
      have h0 : x 0 = 0 := by simp [x]
      have h := hc.tendsto 0
      rw [h0] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Q hQ using hxpos hQ
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (D 0)) := by
    have h := ((tendsto_slope_curve hA (hasDerivAt_out 0 m)
      (by simp [axisBoost_zero_rest])).comp hx).const_smul (m : ℂ)⁻¹
    rw [linkDer_smul, inv_smul_smul₀ hmC] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    simp only [G, Function.comp_apply, smul_smul, boostMomentum_eq hm (le_of_lt hQ), x, hP, hVdef]
  have hWc : ContinuousAt W 0 := by
    rw [ContinuousAt, hW0, ← nhdsLE_sup_nhdsGT, tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Q hQ
      simp [W, not_lt.2 hQ]
    · have h : Tendsto (fun Q => (![0, -G Q, -D 1, -D 2] : Tensor)) (𝓝[>] 0) (𝓝 W₀) := by
        refine tendsto_pi_nhds.2 fun μ => ?_
        fin_cases μ
        · exact tendsto_const_nhds
        · exact hG.neg
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Q hQ
      simp [W, Set.mem_Ioi.1 hQ]
  have hrot : rotTensor cycC spinC spinCInv (W 0) = W 0 := by
    have hD (a : Fin 3) (ρ : Fin 4) :
        ∑ b, (cycC ρ b : ℂ) • (spinCInv * D a b * spinC) = D (a + 1) ρ := by
      have h := linkDer_cyc H hA hLim hcyc a ρ
      have h' : spinCInv * vecAct cycC (D a) ρ * spinC = D (a + 1) ρ := by
        rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, isSpinLift_cycC.mul_eq_one',
          Matrix.one_mul, Matrix.mul_assoc, isSpinLift_cycC.mul_eq_one', Matrix.mul_one]
      rw [← h']
      simp only [vecAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hW0]
    have hr (μ ρ : Fin 4) : rotTensor cycC spinC spinCInv W₀ μ ρ =
        ∑ a, (cycC μ a : ℂ) • ∑ b, (cycC ρ b : ℂ) • (spinCInv * W₀ a b * spinC) := by
      simp only [rotTensor, mul_smul, Finset.smul_sum]
    have hW₀ (a : Fin 3) (b : Fin 4) : W₀ a.succ b = -D a b := by fin_cases a <;> rfl
    have hz (b : Fin 4) : W₀ 0 b = 0 := rfl
    have hs (a : Fin 3) (ρ : Fin 4) :
        ∑ b, (cycC ρ b : ℂ) • (spinCInv * W₀ a.succ b * spinC) = W₀ (a + 1).succ ρ := by
      simp only [hW₀, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Finset.sum_neg_distrib, hD]
    have hs0 (ρ : Fin 4) : ∑ b, (cycC ρ b : ℂ) • (spinCInv * W₀ 0 b * spinC) = W₀ 0 ρ := by
      simp only [hz, Matrix.mul_zero, Matrix.zero_mul, smul_zero, Finset.sum_const_zero]
    funext μ ρ
    rw [hr, Fin.sum_univ_succ, hs0]
    simp only [hs]
    fin_cases μ <;> simp [cycC, Fin.sum_univ_three, hz]
  have hconst : HasDerivAt (fun _ : ℝ => V) 0 0 := by
    change HasDerivAt (fun _ : ℝ => (fun μ i j => V μ i j : Fin 4 → Fin 4 → Fin 4 → ℂ)) 0 0
    exact hasDerivAt_const _ _
  have hjet := tendsto_pauliAtCanonical_of_covariant_jet (e := e) H (V₀ := fun _ => V) (V₀' := 0)
    (W := W) hconst hWc hcov hrot ?_
  · have hsym : (m : ℂ) • symmetricJet m V (W 0) = fun a μ => (m : ℂ) • Matrix.of fun i j =>
        deriv (fun t : ℝ => A (P + (t / 2) • axis a) (P - (t / 2) • axis a) μ i j) 0 := by
      funext a μ
      rw [Pi.smul_apply, Pi.smul_apply]
      congr 1
      have h : (Matrix.of fun i j => deriv (fun t : ℝ => A (P + (t / 2) • axis a)
          (P - (t / 2) • axis a) μ i j) 0) =
          ((1 / 2 : ℂ) • (linkDer m A (axis a, 0) - linkDer m A (0, axis a))) μ := by
        ext i j
        exact deriv_symmetric hA a μ i j
      have hWa : W 0 a.succ μ = -linkDer m A (axis a, 0) μ := by
        rw [hW0]; fin_cases a <;> rfl
      rw [h, symmetricJet, hWa, ← linkDer_add H hA hLim a]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_smul]
      have : 1 / (2 * (m : ℂ)) * m = 1 / 2 := by field_simp
      rw [this]
      module
    simp only [hsym] at hjet
    exact hjet
  · have hb : Tendsto (fun Q => (boostMomentum m Q, P)) (𝓝[>] 0) (𝓝 (P, P)) := by
      have h := tendsto_curve (m := m) (hasDerivAt_out 0 m) (by simp [axisBoost_zero_rest])
      refine (h.comp hx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Q hQ
      simp only [Function.comp_apply, boostMomentum_eq hm (le_of_lt hQ), x, hP]
    filter_upwards [hb.eventually hLim, self_mem_nhdsWithin] with Q hQ hQpos B hB ρ
    have hq := H.isPairQ_canonical hQpos
    rw [← H.unique _ _ hq _ _ (hQ hq) hB]
    have hl (μ : Fin 4) : Minkowski.lower (boostMomentum m Q - restMomentum m) μ =
        ![-(boostMomentum m Q 0 - m), m * x Q, 0, 0] μ := by
      have : m * x Q = Real.sqrt (Q + Q ^ 2 / (4 * m ^ 2)) := by
        simp only [x]; field_simp
      rw [this]
      fin_cases μ <;> simp [Minkowski.lower_eq, boostMomentum, restMomentum]
    have hxC : (x Q : ℂ) ≠ 0 := ofReal_ne_zero.2 (hxpos hQpos).ne'
    simp only [hl, W, ite_true, Set.mem_Ioi.1 hQpos, Fin.sum_univ_four]
    have hc : -((m * x Q : ℝ) : ℂ) * -((m : ℂ)⁻¹ * (x Q : ℂ)⁻¹) = 1 := by
      push_cast
      field_simp
    simp only [G, Matrix.cons_val, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply,
      smul_zero, ofReal_zero, neg_zero, zero_smul, zero_add, add_zero, ← neg_smul, smul_smul, hc,
      one_smul]
    abel

/-- The case of a vertex function that is itself covariant on the on-shell pairs. -/
theorem tendsto_formFactorProj₂_linkProj {e : ℝ} (hA : LinkDiff m A)
    (H : CovFamily m fun p' p V => V = A p' p) :
    Tendsto (fun Q => QED.OneLoop.formFactorProj₂ e m (boostMomentum m Q) (restMomentum m)
      (A (boostMomentum m Q) (restMomentum m))) (𝓝[>] 0) (𝓝 ((e : ℂ)⁻¹ * linkProj m A)) := by
  refine (tendsto_pauliAtCanonical_linkProj H hA (.of_forall fun _ _ => rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q hQ
  rw [CovFamily.pauliAtCanonical, H.lim_canonicalLimit hQ]

end QED.ChainProof.SetECtNumLink

end
