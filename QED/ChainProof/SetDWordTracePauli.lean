/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWordTraceInsertion
public import QED.ThreeLoopD.SetDTraceCovIdentity
import QED.ThreeLoopD.SetDTraceCovDen

/-!
# The projected set (d) model kernel and its P8 integrand

At unit charge the common normalization includes one Minkowski loop measure
for each independent momentum. The P8 equality is applied after pulling each
ordering back to the common family coordinates.
-/

public section

namespace QED.ChainProof.SetDWordTrace

open Matrix QED.Dirac QED.Algebra.IBPCert
open QED.ChainProof.SetDPauli QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.ThreeLoopD.SetDTrace QED.ThreeLoopD.SetDCertFull
open QED.TwoLoop.Bridge QED.TwoLoop.PauliZero

private abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Tensor := Fin 4 → Fin 4 → Spin

/-- The order-seven vertex factor at unit charge, including the three loop measures. -/
@[expose] noncomputable def sdWordTraceCoeff : ℂ :=
  -Complex.I / ((2 * Real.pi : ℝ) : ℂ) ^ 12

private theorem norm_eq_coeff : sdSoftVertexNorm 1 = sdWordTraceCoeff :=
  sdWordTrace_softVertexNorm

private theorem rest_spin : electronNumerator 1 (restMomentum 1) = sdRestSpinSum := by
  have h : Dirac.slash (restMomentum 1) = -gamma 0 := by
    simp [Dirac.slash, restMomentum, Minkowski.lower_eq, Fin.sum_univ_four]
  simp [electronNumerator, sdRestSpinSum, h]

private theorem transverse (a b : Fin 4) :
    pauliTransverseMetric 1 a b = if a = 0 then 0 else if b = a then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliTransverseMetric, Minkowski.metric, Minkowski.lower_eq, restMomentum]

private noncomputable def projectorWeight (u ρ : Fin 4) : Spin :=
  let p := restMomentum 1
  let N := electronNumerator 1 p
  let P := pauliTransverseMetric 1
  N * ((4 : ℂ) • gammaLower ρ +
      (-(2 : ℂ) * (Minkowski.lower (p + p) ρ : ℂ)) • (1 : Spin)) *
    (∑ b, (P u b : ℂ) • gamma b) +
    N * ((2 * (P u ρ : ℂ)) • (1 : Spin)) * N

private theorem projectorWeight_zero (ρ : Fin 4) : projectorWeight 0 ρ = 0 := by
  simp [projectorWeight, transverse]

private theorem projectorWeight_spatial (u ρ : Fin 4) (hu : u ≠ 0) :
    projectorWeight u ρ = -sdCovRestWeight u ρ := by
  have hb : (∑ b, (pauliTransverseMetric 1 u b : ℂ) • gamma b) = gamma u := by
    simp [transverse, hu, apply_ite (fun x : ℝ => (x : ℂ)), ite_smul]
  have hc : -(2 : ℂ) * (Minkowski.lower (restMomentum 1 + restMomentum 1) ρ : ℂ) =
      if ρ = 0 then 4 else 0 := by
    fin_cases ρ <;> norm_num [restMomentum, Minkowski.lower_eq]
  rw [projectorWeight, sdCovRestWeight]
  rw [rest_spin, hb, hc]
  simp only [transverse, hu, ite_false]
  simp only [neg_add, neg_neg, Matrix.mul_smul, Matrix.mul_one, ← neg_smul]
  by_cases h : ρ = u <;> norm_num [h]

private theorem unit_project (W : Tensor) :
    covariantPauliValue 1 1 W = (-1 / 48 : ℂ) * ∑ u : Fin 3, ∑ ρ : Fin 3,
      (W u.succ ρ.succ * sdCovRestWeight u.succ ρ.succ).trace := by
  rw [covariantPauliValue_eq_transverse]
  simp only [Complex.ofReal_one, one_pow, mul_one, one_mul]
  change ((∑ u, ∑ ρ, (W u ρ * projectorWeight u ρ).trace) / (4 : ℂ) ^ 2) / 3 = _
  rw [Fin.sum_univ_succ]
  simp only [projectorWeight_zero, Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero,
    zero_add]
  simp_rw [projectorWeight_spatial _ _ (Fin.succ_ne_zero _), Matrix.mul_neg,
    Matrix.trace_neg, Finset.sum_neg_distrib]
  have ht (u : Fin 3) : (∑ ρ, (W u.succ ρ * sdCovRestWeight u.succ ρ).trace) =
      ∑ ρ : Fin 3, (W u.succ ρ.succ * sdCovRestWeight u.succ ρ.succ).trace := by
    rw [Fin.sum_univ_succ, sdCovRestWeight_temporal _ (Fin.succ_ne_zero u)]
    simp
  simp_rw [ht]
  ring

private theorem project_sum {α : Type*} (s : Finset α) (W : α → Tensor) :
    covariantPauliValue 1 1 (∑ i ∈ s, W i) = ∑ i ∈ s, covariantPauliValue 1 1 (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unit_project]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [unit_project, Pi.add_apply, Matrix.add_mul, Matrix.trace_add,
      Finset.sum_add_distrib, mul_add]

private theorem project_smul (c : ℂ) (W : Tensor) :
    covariantPauliValue 1 1 (c • W) = c * covariantPauliValue 1 1 W := by
  simp only [unit_project, Pi.smul_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← Finset.mul_sum]
  ring

private theorem weight_exchange (u ρ : Fin 4) (hu : u ≠ 0) (hρ : ρ ≠ 0) :
    sdCovRestWeight ρ u = -sdCovRestWeight u ρ := by
  have lower (ν : Fin 4) (hν : ν ≠ 0) : gammaLower ν = gamma ν := by
    rw [gammaLower_eq]
    fin_cases ν <;> simp_all
  rw [sdCovRestWeight_spatial u ρ hu hρ, sdCovRestWeight_spatial ρ u hρ hu, neg_neg,
    sdRestCommutator, sdRestCommutator, lower ρ hρ, lower u hu]
  simp only [Matrix.mul_sub, Matrix.sub_mul, neg_sub]

private theorem project_closed (σ : Fin 6) (j : Fin 4) (x y L : Fin 4 → ℂ) (a : Fin 3 → Fin 4) :
    covariantPauliValue 1 1 (fun μ ρ =>
      sdTraceClosed σ j x y L a ρ μ • sdWordTraceOpen x y a) =
      (-1 / 48 : ℂ) * ∑ u : Fin 3, ∑ ρ : Fin 3,
        sdTraceClosed σ j x y L a u.succ ρ.succ *
          (sdTraceOpen x y a * sdCovRestWeight u.succ ρ.succ).trace := by
  simp only [unit_project, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  apply congrArg (fun z : ℂ => (-1 / 48 : ℂ) * z)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [sdWordTraceOpen, sdWordTrace_open_reverse x y a _ _ (Fin.succ_ne_zero ρ)
    (Fin.succ_ne_zero u), weight_exchange _ _ (Fin.succ_ne_zero u) (Fin.succ_ne_zero ρ)]
  simp only [Matrix.mul_neg, Matrix.trace_neg, neg_neg]

private theorem sum_kernel_order (J : Finset (Fin 4)) (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ u₁, ∑ u₀, ∑ u₂, ∑ j ∈ J, F j u₀ u₁ u₂) =
      ∑ j ∈ J, ∑ u₀, ∑ u₁, ∑ u₂, F j u₀ u₁ u₂ := by
  calc
    _ = ∑ u₁, ∑ u₀, ∑ j ∈ J, ∑ u₂, F j u₀ u₁ u₂ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u₁, ∑ j ∈ J, ∑ u₀, ∑ u₂, F j u₀ u₁ u₂ :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j ∈ J, ∑ u₁, ∑ u₀, ∑ u₂, F j u₀ u₁ u₂ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem kernel_as_insertions (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (hD : ∀ i, let k := sdWordTraceRoute o ℓ; sdTraceDen (k 0) (k 1) (k 2) i ≠ 0) :
    let k := sdWordTraceRoute o ℓ
    let σ := sdWordTraceSigma o g
    let D := sdTraceDen (k 0) (k 1) (k 2)
    sdPhysicalSoftKernel o g ℓ =
      sdWordTraceCoeff • ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2),
        sdTraceEvalLabel D (sdTraceInsertionLabel σ (sdWordTraceSlot g j)) •
          ∑ u₀ : Fin 4, ∑ u₁ : Fin 4, ∑ u₂ : Fin 4,
            let a : Fin 3 → Fin 4 := ![u₀, u₁, u₂]
            (∏ i, sdTraceMetricSign (a i)) • (fun μ ρ =>
              sdTraceClosed σ (sdWordTraceSlot g j) (k 0) (k 1) (k 2) a ρ μ •
                sdWordTraceOpen (k 0) (k 1) a) := by
  intro k σ D
  funext μ ρ
  ext α β
  rw [sdWordTrace_kernel_entry o g ℓ μ ρ α β hD, norm_eq_coeff, sum_kernel_order]
  simp only [Pi.smul_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply congrArg (fun z : ℂ => sdWordTraceCoeff * z)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₀ _ =>
    Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
  ring

private theorem active_sum (o : Bool) (g : Fin 3) (f : Fin 4 → ℂ) :
    (∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), f (sdWordTraceSlot g j)) =
      ((sdTraceActiveSlots (sdWordTraceSigma o g)).map f).sum := by
  cases o <;> fin_cases g <;>
    norm_num [Finset.sum_filter, Fin.sum_univ_four, sdSlots, sdWordTraceSlot, sdWordTraceSigma,
      sdTraceActiveSlots, Fin.add_def, add_assoc]

private theorem project_photons (σ : Fin 6) (j : Fin 4) (x y L : Fin 4 → ℂ) :
    covariantPauliValue 1 1 (∑ u₀ : Fin 4, ∑ u₁ : Fin 4, ∑ u₂ : Fin 4,
      let a : Fin 3 → Fin 4 := ![u₀, u₁, u₂]
      (∏ i, sdTraceMetricSign (a i)) • (fun μ ρ =>
        sdTraceClosed σ j x y L a ρ μ • sdWordTraceOpen x y a)) =
        sdTraceInsertion σ j x y L sdCovRestWeight := by
  simp only [project_sum, project_smul, project_closed, sdTraceInsertion, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
    Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  ring

/-- The projected soft kernel of one ordering agrees with its routed P8 trace. -/
theorem sdWordTrace_pauli (o : Bool) (g : Fin 3) (ℓ : Fin 3 → Fin 4 → ℝ)
    (hD : ∀ i, let k := sdWordTraceRoute o ℓ; sdTraceDen (k 0) (k 1) (k 2) i ≠ 0) :
    let k := sdWordTraceRoute o ℓ
    let σ := sdWordTraceSigma o g
    covariantPauliValue 1 1 (sdPhysicalSoftKernel o g ℓ) =
      sdWordTraceCoeff * sdCovNumerator σ (k 0) (k 1) (k 2) /
        sdCovDenominator σ (k 0) (k 1) (k 2) := by
  intro k σ
  rw [kernel_as_insertions o g ℓ hD, project_smul, project_sum, mul_div_assoc,
    sdCov_eq_sum_insertions _ _ _ _ hD]
  simp only [project_smul, project_photons, mul_comm (sdTraceEvalLabel _ _)]
  exact congrArg (fun z : ℂ => sdWordTraceCoeff * z) (active_sum o g fun j =>
    sdTraceInsertion σ j (k 0) (k 1) (k 2) sdCovRestWeight *
      sdTraceEvalLabel (sdTraceDen (k 0) (k 1) (k 2)) (sdTraceInsertionLabel σ j))

/-- At common family momenta the routed model sum evaluates the completed P8 label sum. -/
theorem sdWordTrace_pauli_sum (k : Fin 3 → Fin 4 → ℝ)
    (hD : ∀ i, sdTraceDen (Complex.ofReal ∘ k 0) (Complex.ofReal ∘ k 1) (Complex.ofReal ∘ k 2)
      i ≠ 0) :
    let D := sdTraceDen (Complex.ofReal ∘ k 0) (Complex.ofReal ∘ k 1) (Complex.ofReal ∘ k 2)
    covariantPauliValue 1 1
      (∑ o : Bool, ∑ g : Fin 3, sdPhysicalSoftKernel o g (sdWordTraceUnroute o k)) =
        (sdWordTraceCoeff / 48) * (LinComb.eval (sdTraceEvalLabel D) 4 sdTarget +
          LinComb.eval (sdTraceEvalLabel D) 4 pd1ScalelessRemainder) := by
  intro D
  let K := fun (i : Fin 3) => Complex.ofReal ∘ k i
  have hr (o : Bool) : sdWordTraceRoute o (sdWordTraceUnroute o k) = K := by
    funext i μ
    change (sdWordTraceRouteReal o (sdWordTraceUnroute o k) i μ : ℂ) = _
    rw [sdWordTrace_route_unroute]
    rfl
  have hp (o : Bool) (g : Fin 3) :
      covariantPauliValue 1 1 (sdPhysicalSoftKernel o g (sdWordTraceUnroute o k)) =
        sdWordTraceCoeff * (sdCovNumerator (sdWordTraceSigma o g) (K 0) (K 1) (K 2) /
          sdCovDenominator (sdWordTraceSigma o g) (K 0) (K 1) (K 2)) := by
    have h := sdWordTrace_pauli o g (sdWordTraceUnroute o k) (by
      intro i
      dsimp only
      rw [hr]
      exact hD i)
    simpa only [hr, mul_div_assoc] using h
  simp only [project_sum, hp, ← Finset.mul_sum]
  let F (σ : Fin 6) := sdCovNumerator σ (K 0) (K 1) (K 2) /
    sdCovDenominator σ (K 0) (K 1) (K 2)
  have he : (∑ o : Bool, ∑ g : Fin 3, F (sdWordTraceSigma o g)) = ∑ σ, F σ := by
    rw [← Fintype.sum_prod_type' (fun o g => F (sdWordTraceSigma o g))]
    exact sdWordTrace_sigma_bijective.sum_comp F
  change sdWordTraceCoeff * (∑ o : Bool, ∑ g : Fin 3, F (sdWordTraceSigma o g)) = _
  rw [he, show (∑ σ, F σ) = _ from sdCovTrace_eq_sdTarget (K 0) (K 1) (K 2) hD]
  ring

end QED.ChainProof.SetDWordTrace
