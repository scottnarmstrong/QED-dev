/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEJetTrace

/-!
# The jet Pauli value of rotation-covariant data

At the rest momentum every spatial rotation is available. The half turn about the third axis
reverses the direction of the transfer, so the leading Pauli weight vanishes on a covariant vertex.
The cyclic rotation permutes the three axes, so the first-axis value is the axis average
`SetETrace.seCovPauliValue`. The cyclic rotation alone does not give the vanishing.

## Main statements

* `jetWeight_zero_of_isLittleGroupCovariant`: the leading weight vanishes.
* `isLittleGroupCovariant_of_tendsto`: a `CovFamily` supplies the covariance at zero transfer when
  its vertex has a limit there independent of the direction.
* `jetPauliValue_eq_seCovPauliValue`: the jet value is the averaged projector.
* `tendsto_pauliAtCanonical_of_covariant_jet`: the Pauli limit of a family with covariant jet.
-/

public section

open Complex Matrix Filter Topology
open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.LimitCovariance
open QED.ChainProof.SetDPauli QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace

namespace QED.ChainProof.SetEJet

variable {S T : Matrix (Fin 4) (Fin 4) ℂ}

private theorem trace_conj {L : Matrix (Fin 4) (Fin 4) ℝ} (hS : IsSpinLift L S T)
    (A : Matrix (Fin 4) (Fin 4) ℂ) : trace (S * A * T) = trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS.mul_eq_one', one_mul]

/-! ### The half turn -/

/-- The rotation by a half turn about the third spatial axis. -/
@[expose] def halfTurn : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

/-- The half turn has the spin lift `γ¹ γ²`. -/
theorem isSpinLift_halfTurn : IsSpinLift halfTurn (gamma 1 * gamma 2) (gamma 2 * gamma 1) := by
  have h₁₂ : gamma 1 * gamma 2 = Matrix.diagonal ![-I, I, -I, I] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]
  have h₂₁ : gamma 2 * gamma 1 = Matrix.diagonal ![I, -I, I, -I] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]
  rw [h₁₂, h₂₁]
  refine ⟨?_, fun i => ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    fin_cases a <;> simp
  · ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [gamma, halfTurn, vecAct, Fin.sum_univ_four]

theorem halfTurn_mulVec_rest (m : ℝ) : halfTurn *ᵥ restMomentum m = restMomentum m := by
  funext i
  fin_cases i <;> simp [halfTurn, restMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The leading Pauli weight vanishes on a vertex covariant under the half turn. -/
theorem jetWeight_zero_of_halfTurn (hS : IsSpinLift halfTurn S T) (m : ℝ) {V : Vertex}
    (hV : IsCovariantUnder halfTurn S T V) : jetWeight m 0 V = 0 := by
  have h₀ : S * gamma 0 * T = gamma 0 := by
    simpa [halfTurn, vecAct, Fin.sum_univ_four] using hS.cov 0
  have h₁ : S * gamma 1 * T = -gamma 1 := by
    simpa [halfTurn, vecAct, Fin.sum_univ_four] using hS.cov 1
  have hH : S * sdRestSpinSum * T = sdRestSpinSum := by
    rw [sdRestSpinSum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS.mul_eq_one, h₀]
  have hterm (ρ : Fin 4) : trace (V ρ * sdRestCommutator 1 ρ) = 0 := by
    let s : ℂ := if ρ = 1 ∨ ρ = 2 then -1 else 1
    have hs : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
    have hv : S * V ρ * T = s • V ρ := by
      rw [hV ρ]
      fin_cases ρ <;> simp [halfTurn, vecAct, Fin.sum_univ_four, s]
    have hg : S * gammaLower ρ * T = s • gammaLower ρ := by
      have h := hS.cov ρ
      fin_cases ρ <;>
        simpa [gammaLower_eq, halfTurn, vecAct, Fin.sum_univ_four, s] using h
    have hc : S * sdRestCommutator 1 ρ * T = -(s • sdRestCommutator 1 ρ) := by
      simp only [sdRestCommutator, hS.mul_mul_mul, Matrix.mul_sub, Matrix.sub_mul, hH, hg, h₁,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_sub]
      module
    have h : trace (V ρ * sdRestCommutator 1 ρ) = -trace (V ρ * sdRestCommutator 1 ρ) := by
      conv_lhs => rw [← trace_conj hS, hS.mul_mul_mul, hv, hc]
      simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul,
        trace_neg]
    exact self_eq_neg.mp h
  rw [jetWeight_zero_eq_commutator, Finset.sum_eq_zero fun ρ _ => hterm ρ, mul_zero, neg_zero]

/-- The cancellation hypothesis of `tendsto_pauliAtCanonical_of_jet_of_weight_zero` holds for a
vertex that is covariant under the rotations fixing the rest momentum. -/
theorem jetWeight_zero_of_isLittleGroupCovariant {m : ℝ} {V : Vertex}
    (hV : IsLittleGroupCovariant (restMomentum m) (restMomentum m) V) : jetWeight m 0 V = 0 :=
  jetWeight_zero_of_halfTurn isSpinLift_halfTurn m
    (hV _ _ _ isSpinLift_halfTurn.mul_eq_one isSpinLift_halfTurn.cov
      (halfTurn_mulVec_rest m) (halfTurn_mulVec_rest m))

/-! ### The cyclic rotation -/

theorem cycC_mulVec_rest (m : ℝ) : cycC *ᵥ restMomentum m = restMomentum m := by
  funext i
  fin_cases i <;> simp [cycC, restMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private def cyc : Fin 4 → Fin 4 := ![0, 3, 1, 2]

private def cycAxis : Fin 3 → Fin 3 := ![2, 0, 1]

private theorem cyc_succ (a : Fin 3) : cyc a.succ = (cycAxis a).succ := by
  fin_cases a <;> rfl

private theorem sum_cycC (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    ∑ j, (cycC i j : ℂ) • F j = F (cyc i) := by
  fin_cases i <;> simp [cycC, cyc, Fin.sum_univ_four]

private theorem gammaLower_cyc (hS : IsSpinLift cycC S T) (i : Fin 4) :
    S * gammaLower i * T = gammaLower (cyc i) := by
  have h := (hS.cov i).trans (sum_cycC gamma i)
  fin_cases i <;> simpa [gammaLower_eq, cyc] using h

private theorem restSpinSum_cyc (hS : IsSpinLift cycC S T) :
    S * sdRestSpinSum * T = sdRestSpinSum := by
  have h : S * gamma 0 * T = gamma 0 := (hS.cov 0).trans (sum_cycC gamma 0)
  rw [sdRestSpinSum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS.mul_eq_one, h]

private theorem axisPauliValue_cyc (hS : IsSpinLift cycC S T) {V : Vertex} {W : Fin 3 → Vertex}
    (hV : ∀ ρ, S * V ρ * T = V (cyc ρ))
    (hW : ∀ a ρ, S * W a ρ * T = W (cycAxis a) (cyc ρ)) (a : Fin 3) :
    axisPauliValue (cycAxis a) V W = axisPauliValue a V W := by
  let f (b : Fin 3) (μ : Fin 4) : ℂ :=
    trace ((-(sdRestSpinSum * (gammaLower μ * gamma b.succ - gamma b.succ * gammaLower μ) *
      sdRestSpinSum)) * W b μ) +
    (1 / 2 : ℂ) * trace ((sdRestSpinSum *
      (gammaLower μ * gamma b.succ - gamma b.succ * gammaLower μ) * gamma b.succ -
      gamma b.succ * (gammaLower μ * gamma b.succ - gamma b.succ * gammaLower μ) *
        sdRestSpinSum) * V μ) +
    3 * trace ((sdRestSpinSum * gammaLower μ * sdRestSpinSum) * V μ)
  have hG : S * gamma a.succ * T = gamma (cycAxis a).succ := by
    rw [← cyc_succ]
    exact (hS.cov _).trans (sum_cycC gamma _)
  have hf (μ : Fin 4) : f (cycAxis a) (cyc μ) = f a μ := by
    simp only [f]
    conv_rhs => rw [← trace_conj hS, ← trace_conj hS (_ * V μ),
      ← trace_conj hS (sdRestSpinSum * gammaLower μ * sdRestSpinSum * V μ)]
    simp only [hS.mul_mul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      restSpinSum_cyc hS, gammaLower_cyc hS, hG, hV, hW]
  have hsum : ∑ μ, f (cycAxis a) μ = ∑ μ, f a μ := by
    rw [← Finset.sum_congr rfl fun μ _ => hf μ]
    simp only [Fin.sum_univ_four, cyc, Matrix.cons_val]
    ring
  change (∑ μ, f (cycAxis a) μ) / 16 = (∑ μ, f a μ) / 16
  rw [hsum]

private theorem symmetricJet_cyc (hS : IsSpinLift cycC S T) (m : ℝ) {V : Vertex} {W : Tensor}
    (hV : ∀ ρ, S * V ρ * T = V (cyc ρ))
    (hW : ∀ μ ρ, S * W μ ρ * T = W (cyc μ) (cyc ρ)) (a : Fin 3) (ρ : Fin 4) :
    S * symmetricJet m V W a ρ * T = symmetricJet m V W (cycAxis a) (cyc ρ) := by
  have hg (i : Fin 4) : S * gamma i * T = gamma (cyc i) := (hS.cov i).trans (sum_cycC gamma i)
  have hd : S * ((if ρ = 0 then V a.succ else 0) + if ρ = a.succ then V 0 else 0) * T =
      (if cyc ρ = 0 then V (cycAxis a).succ else 0) +
        if cyc ρ = (cycAxis a).succ then V 0 else 0 := by
    have h₀ : cyc ρ = 0 ↔ ρ = 0 := by fin_cases ρ <;> decide
    have h₁ : cyc ρ = (cycAxis a).succ ↔ ρ = a.succ := by
      fin_cases ρ <;> fin_cases a <;> decide
    simp only [h₀, h₁, Matrix.mul_add, Matrix.add_mul]
    congr 1 <;> split_ifs <;> simp [hV, cyc_succ]
    rfl
  simp only [symmetricJet, boostVertex, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add _ ((1 / 2 : ℂ) • _),
    Matrix.add_mul _ _ T, hd, hW, cyc_succ]
  simp only [hS.mul_mul_mul, hg, hV, cyc_succ]
  rfl

/-- For a vertex and a derivative tensor covariant under the cyclic rotation, the jet value is the
axis-averaged projector of the vertex and its derivative at fixed average momentum. The mass enters
by dimensional analysis. -/
theorem jetPauliValue_eq_seCovPauliValue {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    (hS : IsSpinLift cycC S T) {V : Vertex} {W : Tensor}
    (hV : IsCovariantUnder cycC S T V) (hW : rotTensor cycC S T W = W) :
    jetPauliValue e m V W =
      (e : ℂ)⁻¹ * seCovPauliValue V ((m : ℂ) • symmetricJet m V W) := by
  have hV' (ρ : Fin 4) : S * V ρ * T = V (cyc ρ) := (hV ρ).trans (sum_cycC V ρ)
  have hW' (μ ρ : Fin 4) : S * W μ ρ * T = W (cyc μ) (cyc ρ) := by
    have h : W μ ρ = T * W (cyc μ) (cyc ρ) * S := by
      conv_lhs => rw [← hW]
      simp only [rotTensor, mul_smul, ← Finset.smul_sum]
      rw [Finset.sum_congr rfl fun a _ => congrArg _ (sum_cycC (fun b => T * W a b * S) ρ),
        sum_cycC (fun a => T * W a (cyc ρ) * S) μ]
    rw [h, ← Matrix.mul_assoc S, ← Matrix.mul_assoc S, hS.mul_eq_one, Matrix.one_mul,
      Matrix.mul_assoc, hS.mul_eq_one, Matrix.mul_one]
  have hJ (a : Fin 3) (ρ : Fin 4) : S * ((m : ℂ) • symmetricJet m V W) a ρ * T =
      ((m : ℂ) • symmetricJet m V W) (cycAxis a) (cyc ρ) := by
    simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, symmetricJet_cyc hS m hV' hW']
  have h₀ := axisPauliValue_cyc hS hV' hJ 0
  have h₁ := axisPauliValue_cyc hS hV' hJ 1
  change axisPauliValue 2 V _ = _ at h₀
  change axisPauliValue 0 V _ = _ at h₁
  rw [jetPauliValue_eq_axis hm, seCovPauliValue_eq_axis_mean, h₀, ← h₁]
  ring

/-- At unit mass and unit charge there is no factor. -/
theorem jetPauliValue_one_eq_seCovPauliValue (hS : IsSpinLift cycC S T) {V : Vertex} {W : Tensor}
    (hV : IsCovariantUnder cycC S T V) (hW : rotTensor cycC S T W = W) :
    jetPauliValue 1 1 V W = seCovPauliValue V (symmetricJet 1 V W) := by
  simpa using jetPauliValue_eq_seCovPauliValue one_ne_zero 1 hS hV hW

/-- The symmetric derivative is the given one when the corner tensor differs from it by the
boost term. -/
theorem symmetricJet_eq {m : ℝ} {V : Vertex} {W : Tensor} {D : Fin 3 → Vertex}
    (h : ∀ a ρ, W a.succ ρ = -(D a ρ + (1 / (2 * (m : ℂ))) • boostVertex a V ρ)) :
    symmetricJet m V W = D := by
  funext a ρ
  rw [symmetricJet, h]
  abel

/-! ### Covariance of the vertex at zero transfer -/

/-- A `CovFamily` has no pair with zero transfer. If its limits at `(p', rest)` tend to one vertex
as `p'` tends to the rest momentum from every direction, that vertex is covariant under all the
rotations fixing the rest momentum. The limit along the canonical pairs alone is not enough. -/
theorem isLittleGroupCovariant_of_tendsto {m : ℝ}
    {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex → Prop} (H : CovFamily m Lim) {V₀ : Vertex}
    (hlim : ∀ (p' : ℝ → Fin 4 → ℝ) (V : ℝ → Vertex), Tendsto p' (𝓝[>] 0) (𝓝 (restMomentum m)) →
      (∀ᶠ Q in 𝓝[>] (0 : ℝ), IsPairQ m (p' Q) (restMomentum m) ∧
        Lim (p' Q) (restMomentum m) (V Q)) → Tendsto V (𝓝[>] 0) (𝓝 V₀)) :
    IsLittleGroupCovariant (restMomentum m) (restMomentum m) V₀ := by
  classical
  intro L S T hST hγ hLp _ μ
  have hS : IsSpinLift L S T := ⟨hST, hγ⟩
  let p' : ℝ → Fin 4 → ℝ := boostMomentum m
  have hb : Tendsto p' (𝓝[>] 0) (𝓝 (restMomentum m)) := by
    have hc : Continuous p' := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [p', boostMomentum] <;> fun_prop
    have h₀ : p' 0 = restMomentum m := by simp [p', boostMomentum, restMomentum]
    exact h₀ ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hLb : Tendsto (fun Q => L *ᵥ p' Q) (𝓝[>] 0) (𝓝 (restMomentum m)) := by
    have hc : Continuous fun v : Fin 4 → ℝ => L *ᵥ v := by fun_prop
    simpa only [hLp, Function.comp_def] using (hc.tendsto (restMomentum m)).comp hb
  have hpos : ∀ᶠ Q in 𝓝[>] (0 : ℝ), 0 < (L *ᵥ p' Q) 0 :=
    ((continuous_apply (0 : Fin 4)).tendsto _ |>.comp hLb).eventually
      (lt_mem_nhds (restMomentum_pos H.pos))
  have hpair : ∀ᶠ Q in 𝓝[>] (0 : ℝ), IsPairQ m (p' Q) (restMomentum m) ∧
      IsPairQ m (L *ᵥ p' Q) (restMomentum m) := by
    filter_upwards [hpos, self_mem_nhdsWithin] with Q h₀ hQ
    have h := H.isPairQ_canonical hQ
    refine ⟨h, (hS.dot_mulVec _ _).trans h.1, h.2.1, h₀, h.2.2.2.1, ?_⟩
    have hq : L *ᵥ p' Q - restMomentum m = L *ᵥ (p' Q - restMomentum m) := by
      rw [Matrix.mulVec_sub, hLp]
    rw [hq, hS.dot_mulVec]
    exact h.2.2.2.2
  let V (k : ℝ → Fin 4 → ℝ) (Q : ℝ) : Vertex :=
    if h : ∃ A, Lim (k Q) (restMomentum m) A then h.choose else 0
  have hVlim (k : ℝ → Fin 4 → ℝ) (Q : ℝ) (h : IsPairQ m (k Q) (restMomentum m)) :
      Lim (k Q) (restMomentum m) (V k Q) := by
    have h' := H.exists' _ _ h
    simp only [V, h', dite_true]
    exact h'.choose_spec
  have hA := hlim p' (V p') hb (hpair.mono fun Q h => ⟨h.1, hVlim p' Q h.1⟩)
  have hB := hlim (fun Q => L *ᵥ p' Q) (V fun Q => L *ᵥ p' Q) hLb
    (hpair.mono fun Q h => ⟨h.2, hVlim (fun Q => L *ᵥ p' Q) Q h.2⟩)
  have hl : Tendsto (fun Q => S * V (fun Q => L *ᵥ p' Q) Q μ * T) (𝓝[>] 0)
      (𝓝 (S * V₀ μ * T)) := by
    have hc : Continuous fun A : Vertex => S * A μ * T := by fun_prop
    exact (hc.tendsto V₀).comp hB
  have hr : Tendsto (fun Q => vecAct L (V p' Q) μ) (𝓝[>] 0) (𝓝 (vecAct L V₀ μ)) := by
    have hc : Continuous fun A : Vertex => vecAct L A μ := by
      unfold vecAct
      fun_prop
    exact (hc.tendsto V₀).comp hA
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [hpair] with Q h
  have hW := hVlim (fun Q => L *ᵥ p' Q) Q h.2
  refine (H.cov L S T hS _ _ h.1 h.2.2.2.1 (by rw [hLp]; exact h.1.2.2.2.1) _ _
    (hVlim p' Q h.1) (by rw [hLp]; exact hW) μ).symm

/-- The Pauli limit of a covariant family whose vertex has a rotation-covariant jet at rest, with
the value written in the axis-averaged projector. -/
theorem tendsto_pauliAtCanonical_of_covariant_jet {e m : ℝ}
    {Lim : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Vertex → Prop} (H : CovFamily m Lim)
    {V₀ : ℝ → Vertex} {V₀' : Vertex} {W : ℝ → Tensor}
    (hV₀ : HasDerivAt V₀ V₀' 0) (hW : ContinuousAt W 0)
    (hcov : IsLittleGroupCovariant (restMomentum m) (restMomentum m) (V₀ 0))
    (hrot : rotTensor cycC spinC spinCInv (W 0) = W 0)
    (hV : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, Lim (boostMomentum m Q) (restMomentum m) V →
      ∀ ρ, V ρ = V₀ Q ρ + ∑ μ,
        (-(Minkowski.lower (boostMomentum m Q - restMomentum m) μ : ℂ)) • W Q μ ρ) :
    Tendsto (CovFamily.pauliAtCanonical Lim e m) (𝓝[>] 0)
      (𝓝 ((e : ℂ)⁻¹ *
        seCovPauliValue (V₀ 0) ((m : ℂ) • symmetricJet m (V₀ 0) (W 0)))) := by
  rw [← jetPauliValue_eq_seCovPauliValue H.pos.ne' e isSpinLift_cycC
    (hcov _ _ _ isSpinLift_cycC.mul_eq_one isSpinLift_cycC.cov (cycC_mulVec_rest m)
      (cycC_mulVec_rest m)) hrot]
  exact tendsto_pauliAtCanonical_of_jet_of_weight_zero H hV₀ hW
    (jetWeight_zero_of_isLittleGroupCovariant hcov) hV

end QED.ChainProof.SetEJet

end
