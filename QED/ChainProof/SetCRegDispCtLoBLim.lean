/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCPauliSum
import QED.ChainProof.SetCLimCtCB01Cov
import QED.ChainProof.SetCRegDispCtLoBCO

/-!
# Entrywise and Pauli limits for the mass part of the bubble counterterm classes

The class sign converts the joint integral limit from
`QED/ChainProof/SetCLimCtCB01Lim.lean` to the canonical Pauli numerator limit.
The reflection exchanging the two on-shell momenta preserves that numerator.
-/

@[expose] public section

open Complex Matrix Filter Topology Set
open scoped Real
open QED.WickModel (Params)

namespace QED.ChainProof.CtLoB

open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZeroExplicit
open QED.TwoLoop.LimitCovariance (IsParamValue)
open QED.TwoLoop.ReflCovariance
open QED.ChainProof.SetCPauli QED.ChainProof.SetCPauli.CB01

/-- The `CB` class value at fixed `ε` (class sign of `ctFam`), entrywise. -/
noncomputable def cbFamQ (Q : Params) (d : Fin 2) (p' p : Fin 4 → ℝ) (ε : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ => Matrix.of fun α β => -QED.TwoLoop.jointEnergyFirstIntegral 2 fun ℓ =>
    (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
      QED.ChainProof.SetCPauli.CB01.cbIntegrand { Q with ε := ε } d p' p α β μ ℓ

/-- Its `ε → 0⁺` limit. -/
noncomputable def cbLimQ (Q : Params) (d : Fin 2) (p' p : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ => Matrix.of fun α β => limUnder (𝓝[>] (0 : ℝ)) fun ε => cbFamQ Q d p' p ε μ α β

/-- The fixed-regulator class value converges entrywise. -/
theorem tendsto_cbFamQ (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2) (h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -Q.m ^ 2) (hp : Minkowski.dot p p = -Q.m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (d : Fin 2) (μ α β : Fin 4) :
    Tendsto (fun ε => cbFamQ Q d p' p ε μ α β) (𝓝[>] 0) (𝓝 (cbLimQ Q d p' p μ α β)) := by
  obtain ⟨vA, vB, -, -, hH⟩ := tendsto_cbIntegrand Q hmγ hΛ hm h₁ h₂ hp hp' hq d α β μ
  have h := hH.2.neg
  rw [neg_neg] at h
  have hlim : cbLimQ Q d p' p μ α β =
      ∑ j, vA j + mergeC Q.m Q.δ₂ Q.δm * ∑ j, vB j := h.limUnder_eq
  rw [hlim]
  exact h

/-- The Pauli numerator converges by its finite sum of entries. -/
theorem tendsto_pauliNum_cbFamQ (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2) (h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -Q.m ^ 2) (hp : Minkowski.dot p p = -Q.m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (d : Fin 2) :
    Tendsto (fun ε => pauliNum Q.m p' p (cbFamQ Q d p' p ε)) (𝓝[>] 0)
      (𝓝 (pauliNum Q.m p' p (cbLimQ Q d p' p))) := by
  simp only [pauliNum_eq_sum_idx]
  exact tendsto_finsetSum Finset.univ fun x _ =>
    (tendsto_cbFamQ Q hm hmγ hΛ h₁ h₂ hp' hp hq d x.1 x.2.1 x.2.2).const_mul _

/-- The even quotient converges to the Feynman-parametric value for arbitrary class parameters. -/
theorem tendsto_evenQuot_cbLimQ (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂) (d : Fin 2) :
    Tendsto (evenQuot fun u => pauliNum Q.m (curveMomentum Q.m u) (restMomentum Q.m)
        (cbLimQ Q d (curveMomentum Q.m u) (restMomentum Q.m))) (𝓝[≠] 0)
      (𝓝 (QED.ChainProof.SetCPauli.cb01Zero Q hm hmγ hΛ hM₁ hM₂ Q.m d)) := by
  unfold cb01Zero
  let c := mergeC Q.m Q.δ₂ Q.δm
  have h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2 := pow_le_pow_left₀ hm.le hM₁ 2
  have h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2 := pow_le_pow_left₀ hm.le hM₂ 2
  set w : ℝ → Idx → ℂ := fun u x =>
    pauliWt Q.m (curveMomentum Q.m u) (restMomentum Q.m) x.1 x.2.1 x.2.2 with hw
  -- the representation along the curve
  have hex : ∀ u (x : Idx), ∃ vA vB : Fin 5 → ℂ, ∀ hu : u ∈ Ioo (-1 : ℝ) 1,
      (∀ j, IsParamValue ((vpCurve Q hm hmγ hΛ hM₁ hM₂ j).toParamData hu)
        (cbFA Q d j u x) (vA j)) ∧
      (∀ j, IsParamValue ((cbCurve Q hm hmγ hΛ hM₁ hM₂ d j).toParamData hu)
        (cbFB Q j u x) (vB j)) ∧
      cbLimQ Q d (curveMomentum Q.m u) (restMomentum Q.m) x.1 x.2.1 x.2.2 =
        ∑ j, vA j + c * ∑ j, vB j := fun u x => by
    by_cases hu : u ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨vA, vB, hvA, hvB, hT⟩ := tendsto_cbIntegrand Q hmγ hΛ hm h₁ h₂
        (dot_restMomentum (m := Q.m)) (dot_curveMomentum Q.m hu)
        ((dot_curveMomentum_sub Q.m hu).symm ▸ curveQ_nonneg Q.m hu) d x.2.1 x.2.2 x.1
      refine ⟨vA, vB, fun _ => ⟨hvA, hvB, ?_⟩⟩
      have h := hT.2.neg
      rw [neg_neg] at h
      exact h.limUnder_eq
    · exact ⟨0, 0, fun h => absurd h hu⟩
  choose vA vB hv using hex
  -- the pieces
  have hLA : ∀ j, Tendsto (fun u => ((∑ x : Idx, w u x * vA u x j) +
      ∑ x : Idx, w (-u) x * vA (-u) x j) / (2 * (u : ℂ) ^ 2)) (𝓝[≠] 0)
      (𝓝 (pauliCurveZero (vpCurve Q hm hmγ hΛ hM₁ hM₂ j) Q.m (cbFA Q d j))) :=
    fun j => tendsto_piece_pauli _ Q.m (cbFA Q d j) (fun x => isUPoly_cbFA Q d j x)
      (fun u _ x => (isLoopPoly_cbPiece Q _ _ (isLoopPoly_cbEa Q d _ _ _ _ _).1
        (isLoopPoly_cbEa Q d _ _ _ _ _).2 j).exists_loopQuartic)
      (fun u _ x => refinedBound_cbPiece Q _ _ (fun t => refinedBound_cbEa0 t Q d _ _ _ _ _)
        (fun t => refinedBound_cbEa2 t Q d _ _ _ _ _) j)
      (fun u x => vA u x j) fun u hu x => (hv u x hu).1 j
  have hLB : ∀ j, Tendsto (fun u => ((∑ x : Idx, w u x * vB u x j) +
      ∑ x : Idx, w (-u) x * vB (-u) x j) / (2 * (u : ℂ) ^ 2)) (𝓝[≠] 0)
      (𝓝 (pauliCurveZero (cbCurve Q hm hmγ hΛ hM₁ hM₂ d j) Q.m (cbFB Q j))) :=
    fun j => tendsto_piece_pauli _ Q.m (cbFB Q j) (fun x => isUPoly_cbFB Q j x)
      (fun u _ x => (isLoopPoly_cbPiece Q _ _ (isLoopPoly_cbEv Q _ _ _ _ _).1
        (isLoopPoly_cbEv Q _ _ _ _ _).2 j).exists_loopQuartic)
      (fun u _ x => refinedBound_cbShape d _ (refinedBound_cbPiece Q _ _
        (fun t => refinedBound_cbEv0 t Q _ _ _ _ _) (fun t => refinedBound_cbEv2 t Q _ _ _ _ _)
          j))
      (fun u x => vB u x j) fun u hu x => (hv u x hu).2.1 j
  refine ((tendsto_finsetSum Finset.univ fun j _ => hLA j).add
    ((tendsto_finsetSum Finset.univ fun j _ => hLB j).const_mul c)).congr' ?_
  have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Ioo (-1 : ℝ) 1 :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [h1] with u hu
  have hS : ∀ v ∈ Ioo (-1 : ℝ) 1,
      pauliNum Q.m (curveMomentum Q.m v) (restMomentum Q.m)
        (cbLimQ Q d (curveMomentum Q.m v) (restMomentum Q.m)) =
        ∑ j, ∑ x : Idx, w v x * vA v x j + c * ∑ j, ∑ x : Idx, w v x * vB v x j := by
    intro v hv'
    rw [pauliNum_eq_sum_idx]
    have e : ∀ x : Idx, w v x *
        cbLimQ Q d (curveMomentum Q.m v) (restMomentum Q.m) x.1 x.2.1 x.2.2 =
        ∑ j, w v x * vA v x j + c * ∑ j, w v x * vB v x j := fun x => by
      rw [(hv v x hv').2.2, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_comm,
      ← Finset.mul_sum, Finset.sum_comm (γ := Idx)]
  simp only [evenQuot]
  rw [hS u hu, hS (-u) (neg_mem_Ioo_one hu), ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- The reflection through the momentum difference exchanges the two on-shell momenta. -/
theorem pauliNum_cbLimQ_swap (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (h₁ : Q.m ^ 2 ≤ Q.M₁ ^ 2) (h₂ : Q.m ^ 2 ≤ Q.M₂ ^ 2) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -Q.m ^ 2) (hp : Minkowski.dot p p = -Q.m ^ 2)
    (hq : 0 < Minkowski.dot (p' - p) (p' - p)) (d : Fin 2) :
    pauliNum Q.m p' p (cbLimQ Q d p' p) = pauliNum Q.m p p' (cbLimQ Q d p p') := by
  have h := isSpinLift_reflect hq.ne'
  obtain ⟨e₁, e₂⟩ := reflect_sub_swap hp' hp hq.ne'
  let L := reflectMatrix (p' - p)
  have hL' : L *ᵥ p' = p := by exact (reflectMatrix_mulVec _ _).trans e₁
  have hL : L *ᵥ p = p' := by exact (reflectMatrix_mulVec _ _).trans e₂
  have hpL : Minkowski.dot (L *ᵥ p) (L *ᵥ p) = -Q.m ^ 2 := by rw [hL, hp']
  have hpL' : Minkowski.dot (L *ᵥ p') (L *ᵥ p') = -Q.m ^ 2 := by rw [hL', hp]
  have hqL : 0 ≤ Minkowski.dot (L *ᵥ p' - L *ᵥ p) (L *ᵥ p' - L *ᵥ p) := by
    rw [hL', hL, dot_sub_comm p p']
    exact hq.le
  have hW := fun μ => conj_cbLim Q hmγ hΛ hm h₁ h₂ h hp hp' hq.le hpL hpL' hqL d _ _
    (cb_char Q hmγ hΛ hm h₁ h₂ hp hp' hq.le d
      (fun ε μ i j => cbFamQ Q d p' p ε μ i j) (fun _ _ _ _ _ => rfl)
      (tendsto_cbFamQ Q hm hmγ hΛ h₁ h₂ hp' hp hq.le d))
    (cb_char Q hmγ hΛ hm h₁ h₂ hpL hpL' hqL d
      (fun ε μ i j => cbFamQ Q d (L *ᵥ p') (L *ᵥ p) ε μ i j) (fun _ _ _ _ _ => rfl)
      (tendsto_cbFamQ Q hm hmγ hΛ h₁ h₂ hpL' hpL hqL d)) μ
  have key := pauliNum_map h Q.m p' p hW
  change pauliNum Q.m (L *ᵥ p') (L *ᵥ p)
    (cbLimQ Q d (L *ᵥ p') (L *ᵥ p)) = _ at key
  simpa only [hL, hL'] using key.symm

end QED.ChainProof.CtLoB
