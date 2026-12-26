/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from HCBB2CovProd and HCBB2CovPow for up to eleven photon masses.
-/
module

public import QED.FourLoop.SetOne.SpectralLimit

/-!
# Matrix covariance for up to eleven photon masses

In the cubic polarization term there are eight masses from subtracted
photons and at most three masses from integrated bubbles. Repeat the
QED-dev subdivision checks through k = 9 and propagate covariance to the
corresponding power and spectral limits.
-/

@[expose] public section

open Complex Matrix MeasureTheory Filter Topology Set
open scoped Real
namespace QED.ChainPilot.Spectral

open QED.ChainProof.HCBB2
open QED.TwoLoop.VPHalfAtGen QED.TwoLoop.VPHalfAtAssembly QED.Dirac
open QED.TwoLoop.Bridge QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance
open QED.TwoLoop.ReflCovariance QED.TwoLoop.VPHalfAtLimit QED.Dirac
open QED.Integration.TwoLoop (IntNoSubdivergenceRefined LoopQuartic)

theorem kindsPh_ok_long (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 9) :
    IntNoSubdivergenceRefined 2 {0, 1, 2, 3} (fun i => (kindsPh k i).dir) ∧
    ({0, 1, 2, 3} : Finset (Fin (k + 2 + 3 + 1 + 1))).card = 4 ∧
    ∀ e ∈ ({0, 1, 2, 3} : Finset (Fin (k + 2 + 3 + 1 + 1))), kindsPh k e ≠ .aux := by
  by_cases h : k ≤ 6
  · exact QED.ChainProof.HCBB2.kindsPh_ok k hk h
  have : 7 ≤ k := by omega
  interval_cases k <;> decide +kernel

section Cov

variable {m M₀ : ℝ} {k : ℕ} {Ms : Fin (k + 2) → ℝ} {L : Matrix (Fin 4) (Fin 4) ℝ}
  {S T : Matrix (Fin 4) (Fin 4) ℂ}

/-- **The limit of a `prodIntegrand` entry as a parametric value divided by `auxLimit m`.** -/
theorem exists_paramValue_prod_long (hk : 2 ≤ k) (hk' : k ≤ 9) (hm : 0 < m) (hM₀ : 0 < M₀)
    (hMs : ∀ i, M₀ ≤ Ms i) {p p' : Fin 4 → ℝ} (hp : Minkowski.dot p p = -m ^ 2)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (N : (Fin 4 → ℝ) → ℂ) (hN : IsLoopPoly 2 4 fun ℓ => N (ℓ 0)) {A : ℂ}
    (hA : Tendsto (fun ε => QED.OneLoop.energyFirstIntegral
      (prodIntegrand N m Ms (fun _ => ε) ε p' p)) (𝓝[>] 0) (𝓝 A)) :
    ∃ v, IsParamValue (kindsData (by omega) (kindsPh k) (massesPh m Ms) hm hM₀ hp hp' hq
      (massesPh_sq_of_ne_pho m Ms) (le_massesPh_sq hM₀ hMs) (kindsPh_ok_long k hk hk').1)
      (fun ℓ => N (ℓ 0)) v ∧ A = v / auxLimit m := by
  obtain ⟨-, hcard, hE⟩ := kindsPh_ok_long k hk hk'
  obtain ⟨v, hv, hT⟩ := exists_paramValue_of_kinds (by omega) (kindsPh k) (massesPh m Ms) hm hM₀
    hp hp' hq (massesPh_sq_of_ne_pho m Ms) (le_massesPh_sq hM₀ hMs) (kindsPh_ok_long k hk hk').1
    hcard hE N hN (fun ε => prodIntegrand N m Ms (fun _ => ε) ε p' p)
    (fun ε _ ℓ => by rw [prod_kindsPh, prodIntegrand]; ring)
  exact ⟨v, hv, tendsto_nhds_unique hA hT⟩

/-- **Covariance of the limits of `prodIntegrand`**, with the external momenta moved. -/
theorem conj_prodLim_long (hk : 2 ≤ k) (hk' : k ≤ 9) (hm : 0 < m) (hM₀ : 0 < M₀)
    (hMs : ∀ i, M₀ ≤ Ms i) (h : IsSpinLift L S T) {p p' : Fin 4 → ℝ}
    (hp : Minkowski.dot p p = -m ^ 2) (hp' : Minkowski.dot p' p' = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p))
    (Nf : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hP : ∀ p' p μ i j, IsLoopPoly 2 4 fun ℓ => Nf p' p μ (ℓ 0) i j)
    (hC : ∀ μ ℓ, S * Nf (L *ᵥ p') (L *ᵥ p) μ (L *ᵥ ℓ) * T = vecAct L (fun ν => Nf p' p ν ℓ) μ)
    {A B : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ μ i j, Tendsto (fun ε => QED.OneLoop.energyFirstIntegral
      (prodIntegrand (fun ℓ => Nf p' p μ ℓ i j) m Ms (fun _ => ε) ε p' p)) (𝓝[>] 0)
      (𝓝 (A μ i j)))
    (hB : ∀ μ i j, Tendsto (fun ε => QED.OneLoop.energyFirstIntegral
      (prodIntegrand (fun ℓ => Nf (L *ᵥ p') (L *ᵥ p) μ ℓ i j) m Ms (fun _ => ε) ε (L *ᵥ p')
        (L *ᵥ p))) (𝓝[>] 0) (𝓝 (B μ i j)))
    (μ : Fin 4) : S * B μ * T = vecAct L A μ := by
  have hpL : Minkowski.dot (L *ᵥ p) (L *ᵥ p) = -m ^ 2 := by rw [h.dot_mulVec]; exact hp
  have hpL' : Minkowski.dot (L *ᵥ p') (L *ᵥ p') = -m ^ 2 := by rw [h.dot_mulVec]; exact hp'
  have hqL : 0 ≤ Minkowski.dot (L *ᵥ p' - L *ᵥ p) (L *ᵥ p' - L *ᵥ p) := by
    rw [← Matrix.mulVec_sub, h.dot_mulVec]; exact hq
  exact conj_eq_vecAct_of_paramValue_div (kindsData (by omega) (kindsPh k) (massesPh m Ms) hm hM₀
      hp hp' hq (massesPh_sq_of_ne_pho m Ms) (le_massesPh_sq hM₀ hMs) (kindsPh_ok_long k hk hk').1) h
    (fun i => (kindsPh k i).mom (L *ᵥ p) (L *ᵥ p'))
    (funext fun i => QED.ChainProof.HCSide.lineKind_mom_map' p p' _)
    (fun μ ℓ => Nf p' p μ ℓ) (fun μ ℓ => Nf (L *ᵥ p') (L *ᵥ p) μ ℓ) hC A B (auxLimit m)
    (fun μ i j => exists_paramValue_prod_long hk hk' hm hM₀ hMs hp hp' hq _ (hP p' p μ i j) (hA μ i j))
    (fun μ i j => by
      obtain ⟨v, hv, hW⟩ := exists_paramValue_prod_long hk hk' hm hM₀ hMs hpL hpL' hqL _
        (hP (L *ᵥ p') (L *ᵥ p) μ i j) (hB μ i j)
      obtain ⟨Q, hQ, hI, rfl⟩ := IsParamValue.exists_integrableOn hv
      exact ⟨Q, hQ, hI, hW⟩) μ

end Cov

section Propagate

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
  {α α₂ : Fin 4 → Fin 4 → Fin 4 → ℂ} {E E₂ : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℂ}
  {m M₀ : ℝ} {q' q q₂' q₂ : Fin 4 → ℝ}

theorem covRel_powM_long (H0 : ∀ (k : ℕ) (Ms : Fin (k + 2) → ℝ), 2 ≤ k → k ≤ 9 →
      (∀ i, M₀ ≤ Ms i) → CovRel L S T (powM α E m q' q 0 Ms) (powM α₂ E₂ m q₂' q₂ 0 Ms)) :
    ∀ (j k : ℕ) (Ms : Fin (k + 2) → ℝ), j + 2 ≤ k → k ≤ 9 → (∀ i, M₀ ≤ Ms i) →
      CovRel L S T (powM α E m q' q j Ms) (powM α₂ E₂ m q₂' q₂ j Ms)
  | 0, k, Ms, h1, h2, hMs => H0 k Ms (by omega) h2 hMs
  | _ + 1, 0, _, h1, _, _ => absurd h1 (by omega)
  | j + 1, k + 1, Ms, h1, h2, hMs => by
    rw [powM_succ, powM_succ]
    exact (covRel_powM_long H0 j k (Fin.tail Ms) (by omega) (by omega) fun i => hMs _).sub
      ((covRel_powM_long H0 j (k + 1) Ms (by omega) (by omega) hMs).smul _)

theorem covRel_specM_long (hM₀ : 0 < M₀) (H0 : ∀ (k : ℕ) (Ms : Fin (k + 2) → ℝ), 2 ≤ k → k ≤ 9 →
      (∀ i, M₀ ≤ Ms i) → CovRel L S T (powM α E m q' q 0 Ms) (powM α₂ E₂ m q₂' q₂ 0 Ms))
    (j : ℕ) : ∀ (r k : ℕ) (Ms : Fin (k + 2) → ℝ) (Msp xs : Fin r → ℝ), j + 2 ≤ k + r →
      k + r ≤ 9 → (∀ i, M₀ ≤ Ms i) → (∀ i, M₀ ≤ Msp i) → (∀ i, xs i ∈ Ioo (0 : ℝ) 1) →
      CovRel L S T (specM α E m q' q j r Ms Msp xs) (specM α₂ E₂ m q₂' q₂ j r Ms Msp xs)
  | 0, k, Ms, _, _, h1, h2, hMs, _, _ => covRel_powM_long H0 j k Ms h1 (by omega) hMs
  | r + 1, k, Ms, Msp, xs, h1, h2, hMs, hMsp, hxs => by
    rw [specM_succ, specM_succ]
    refine (covRel_specM_long hM₀ H0 j r (k + 1) _ (Fin.tail Msp) (Fin.tail xs) (by omega)
      (by omega) (fun i => ?_) (fun i => hMsp _) (fun i => hxs _)).smul _
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact (hMsp 0).trans (specMu_ge (hM₀.trans_le (hMsp 0)) (hxs 0))
    · rw [Fin.snoc_castSucc]
      exact hMs i

end Propagate

/-! ### The base case -/

/-- **Covariance of the `prodLimit` matrices** of a covariant numerator family, for `4` to `8`
photon-type masses bounded below, with positive energies at `(p', p)` and `(L p', L p)`. -/
theorem covRel_prodM_long {m M₀ : ℝ} (hm : 0 < m) (hM₀ : 0 < M₀) {L : Matrix (Fin 4) (Fin 4) ℝ}
    {S T : Matrix (Fin 4) (Fin 4) ℂ} (h : IsSpinLift L S T) {p' p : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (hp0' : 0 < p' 0) (hp0 : 0 < p 0)
    (h0 : 0 < (L *ᵥ p') 0) (h1 : 0 < (L *ᵥ p) 0)
    (Nf : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hP : ∀ p' p μ i j, IsLoopPoly 2 4 fun ℓ => Nf p' p μ (ℓ 0) i j)
    (hC : ∀ μ ℓ, S * Nf (L *ᵥ p') (L *ᵥ p) μ (L *ᵥ ℓ) * T = vecAct L (fun ν => Nf p' p ν ℓ) μ)
    (hc : ∀ p' p μ i j, Continuous fun ℓ => Nf p' p μ ℓ i j)
    (hb : ∀ p' p μ i j, ∃ C : ℝ, ∀ ℓ, ‖Nf p' p μ ℓ i j‖ ≤ C * (1 + ‖ℓ‖) ^ 2)
    {α α₂ : Fin 4 → Fin 4 → Fin 4 → ℂ}
    (hα : ∀ μ i j (v : Fin 3 → ℝ), ∃ β γ : ℂ, ∀ t : ℝ,
      Nf p' p μ (Fin.cons t v : Fin 4 → ℝ) i j = α μ i j * (t : ℂ) ^ 2 + β * t + γ)
    (hα₂ : ∀ μ i j (v : Fin 3 → ℝ), ∃ β γ : ℂ, ∀ t : ℝ,
      Nf (L *ᵥ p') (L *ᵥ p) μ (Fin.cons t v : Fin 4 → ℝ) i j = α₂ μ i j * (t : ℂ) ^ 2 + β * t + γ)
    (k : ℕ) (Ms : Fin (k + 2) → ℝ) (hk : 2 ≤ k) (hk' : k ≤ 9) (hMs : ∀ i, M₀ ≤ Ms i) :
    CovRel L S T (powM α (fun μ i j ℓ => Nf p' p μ ℓ i j) m p' p 0 Ms)
      (powM α₂ (fun μ i j ℓ => Nf (L *ᵥ p') (L *ᵥ p) μ ℓ i j) m (L *ᵥ p') (L *ᵥ p) 0 Ms) := by
  have hpL : Minkowski.dot (L *ᵥ p) (L *ᵥ p) = -m ^ 2 := by rw [h.dot_mulVec]; exact hp
  have hpL' : Minkowski.dot (L *ᵥ p') (L *ᵥ p') = -m ^ 2 := by rw [h.dot_mulVec]; exact hp'
  refine conj_prodLim_long hk hk' hm hM₀ hMs h hp hp' hq Nf hP hC (fun μ i j => ?_) (fun μ i j => ?_)
  · obtain ⟨C, hC⟩ := hb p' p μ i j
    simp only [powM, powLimit_zero, Matrix.of_apply]
    exact tendsto_energyFirstIntegral_prodIntegrand hm hM₀ hp' hp hp0' hp0 (hc p' p μ i j)
      (hα μ i j) hC hMs (es := fun ε _ => ε) tendsto_id (fun _ => tendsto_id)
  · obtain ⟨C, hC⟩ := hb (L *ᵥ p') (L *ᵥ p) μ i j
    simp only [powM, powLimit_zero, Matrix.of_apply]
    exact tendsto_energyFirstIntegral_prodIntegrand hm hM₀ hpL' hpL h0 h1
      (hc (L *ᵥ p') (L *ᵥ p) μ i j) (hα₂ μ i j) hC hMs (es := fun ε _ => ε) tendsto_id
      (fun _ => tendsto_id)

end QED.ChainPilot.Spectral
end
