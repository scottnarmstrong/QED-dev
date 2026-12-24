/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkAmp

/-!
# The projected integrand as a product of dual numbers

`OpenData.linkProj_integrand`: the soft Pauli projection of the integrand of an open-line graph at
`ε = 0` is the photon factor times `seCovPauliValue` of the sum over the photon indices of the
ordered product of dual vertices (`vtxD`) and dual propagators. `linkProj_eq_seCtTrace` identifies
it with the trace `seCtTrace` of `QED/ThreeLoopE/SetECtNumDefs.lean` when the ordered product is a
multiple of a line `seCtLine`.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.ChainProof.SetECtLine

namespace QED.ChainProof.SetECtNumLink

open QED.TwoLoop.Insertion (photonScalar)

theorem restMomentum_eq (m : ℝ) : QED.TwoLoop.PauliZero.restMomentum m = m • restU := by
  funext μ; fin_cases μ <;> simp [QED.TwoLoop.PauliZero.restMomentum, restU]

theorem seCovPauliValue_smul (z : ℂ) (V : Fin 4 → SeSpinMatrix)
    (W : Fin 3 → Fin 4 → SeSpinMatrix) :
    seCovPauliValue (fun μ => z • V μ) (fun a μ => z • W a μ) = z * seCovPauliValue V W := by
  simp only [seCovPauliValue, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_sub, mul_add,
    Finset.mul_sum, mul_div_assoc', mul_left_comm _ z]

/-- The projection from the jets in the transfer in units of the mass. -/
theorem linkProj_eq_of_jet {m : ℝ} (hm : m ≠ 0)
    {A : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}
    {d : Fin 3 → Fin 4 → SeCtDual}
    (h : ∀ a μ, Jet (fun t => A (m • (restU + (t / 2) • axis a)) (m • (restU - (t / 2) • axis a)) μ)
      (d a μ)) :
    linkProj m A = seCovPauliValue (fun μ => (d 0 μ).fst) (fun a μ => (d a μ).snd) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  unfold linkProj
  rw [restMomentum_eq]
  dsimp only
  congr 1
  · funext μ
    simpa using (h 0 μ).1
  · funext a μ
    ext i j
    have h1 := (h a μ).2 i j
    have h2 : HasDerivAt (fun t : ℝ => t / m) (1 / m) 0 := (hasDerivAt_id 0).div_const m
    have h3 := HasDerivAt.scomp_of_eq (0 : ℝ) h1 h2 (by simp)
    have h4 : (fun t : ℝ => A (m • restU + (t / 2) • axis a) (m • restU - (t / 2) • axis a) μ i j) =
        (fun t : ℝ => A (m • (restU + (t / 2) • axis a)) (m • (restU - (t / 2) • axis a)) μ i j) ∘
          fun t : ℝ => t / m := by
      funext t
      have h5 : m * (t / m / 2) = t / 2 := by field_simp
      simp only [Function.comp_apply, smul_add, smul_sub, smul_smul, h5]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [h4, h3.deriv, Complex.real_smul]
    push_cast
    field_simp

/-! ### Dual vertices -/

/-- The vertex factor with its transfer derivative, at the momentum `m κ` with coefficient `c`. -/
noncomputable def vtxD (Q : Params) (k : Wick.VertexKind) (ν : Fin 4) (c : ℝ) (κ : Fin 4 → ℝ)
    (a : Fin 3) : SeCtDual :=
  match k with
  | .gauge => TrivSqZeroExt.inl ((I * Q.e) • gamma ν)
  | .gaugeCt => TrivSqZeroExt.inl ((I * ((Q.δ₁ * Q.e : ℝ) : ℂ)) • gamma ν)
  | .fermionCt => (-I) • ((Q.m : ℂ) • seCtIns Q.δ₂ Q.δm c (cx κ) a)
  | .photonCt => TrivSqZeroExt.inl 0

theorem jet_vtxM (Q : Params) (k : Wick.VertexKind) (ν : Fin 4) (c : ℝ) (κ : Fin 4 → ℝ)
    (a : Fin 3) :
    Jet (fun t => vtxM Q k ν (Q.m • (κ + (t * c) • axis a))) (vtxD Q k ν c κ a) := by
  cases k
  · exact Jet.const _
  · exact Jet.const _
  · exact (jet_fermionCtMatrix Q.δ₂ Q.δm Q.m κ c a).smul (-I)
  · exact Jet.const _

variable {n L : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

namespace OpenData

variable {C : Contraction 1 1 κ} (O : OpenData C L)

/-- The transfer coefficient of a line on the incoming (`false`) or outgoing (`true`) side. -/
noncomputable def coef (b : Bool) : ℝ := if b then 1 / 2 else -1 / 2

/-- The ordered product of dual vertices and propagators, for given photon indices. -/
noncomputable def dualLine (Q : Params) (c : Fin n → ℝ) (q : Fin n → Fin 4 → ℝ) (a : Fin 3)
    (μ : Fin 4) (r : Fin L → Fin 4) : SeCtDual :=
  dualProd n (fun i => vtxD Q (κ (O.ord i)) (O.lab μ r (O.ord i)) (prev (-1 / 2) c i)
      (prev restU q i) a)
    fun i => ((1 / I) * (Q.m : ℂ)⁻¹) • seCtProp (c i) (cx (q i)) a

/-- **The projected integrand.** The loop momenta are `m ℓ`; the line `i` has the momentum
`m (q i)` at zero transfer, and the photon `c` the momentum `m (k c)`. -/
theorem linkProj_integrand (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (row : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (ℓ : Fin L → Fin 4 → ℝ)
    (side : Fin n → Bool) (q : Fin n → Fin 4 → ℝ) (k : Fin L → Fin 4 → ℝ)
    (hside : ∀ i, ext (.inl (O.line i)) = if side i then ![0, 1] else ![1, 0])
    (hphot : ∀ c, ext (.inr (O.phot c)) = ![0, 0])
    (hq : ∀ i, q i = restU + ∑ s, row (.inl (O.line i)) s • ℓ s)
    (hk : ∀ c, k c = ∑ s, row (.inr (O.phot c)) s • ℓ s)
    (hD : ∀ i, QED.Algebra.DiracTrace.dotV (cx (q i)) (cx (q i)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q C row ext fun s => Q.m • ℓ s) =
      (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
        (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k c)) *
        seCovPauliValue
          (fun μ => (∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
            O.dualLine Q (fun i => coef (side i)) q 0 μ r).fst)
          (fun a μ => (∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
            O.dualLine Q (fun i => coef (side i)) q a μ r).snd) := by
  set z := (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k c)) with hz
  have hsum : ∀ g : Line C, ∑ s, row g s • Q.m • ℓ s = Q.m • ∑ s, row g s • ℓ s := fun g => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _
  have key : ∀ a μ, Jet (fun t => linkIntegrand Q C row ext (fun s => Q.m • ℓ s)
      (Q.m • (restU + (t / 2) • axis a)) (Q.m • (restU - (t / 2) • axis a)) μ)
      (z • ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
        O.dualLine Q (fun i => coef (side i)) q a μ r) := by
    intro a μ
    let p : ℝ → Fin 4 → ℝ := fun t => Q.m • (restU - (t / 2) • axis a)
    let p' : ℝ → Fin 4 → ℝ := fun t => Q.m • (restU + (t / 2) • axis a)
    have hline : ∀ t i, rowMom row ext (p t) (p' t) (fun s => Q.m • ℓ s) (.inl (O.line i)) =
        Q.m • (q i + (t * coef (side i)) • axis a) := by
      intro t i
      simp only [rowMom, hside, hsum, hq, coef, p, p']
      cases side i <;> simp <;> module
    have hph : ∀ t c, rowMom row ext (p t) (p' t) (fun s => Q.m • ℓ s) (.inr (O.phot c)) =
        Q.m • k c := by
      intro t c
      simp only [rowMom, hphot, hsum, hk]
      simp
    have hprev : ∀ t i, prev (p t) (fun i => Q.m • (q i + (t * coef (side i)) • axis a)) i =
        Q.m • (prev restU q i + (t * prev (-1 / 2) (fun i => coef (side i)) i) • axis a) := by
      intro t i
      refine Fin.cases ?_ (fun i => rfl) i
      simp only [prev, Fin.cases_zero, p]
      module
    have hform : (fun t => linkIntegrand Q C row ext (fun s => Q.m • ℓ s) (p' t) (p t) μ) =
        fun t => z • ∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
          lineProd n (fun i => vtxM Q (κ (O.ord i)) (O.lab μ r (O.ord i))
            (Q.m • (prev restU q i + (t * prev (-1 / 2) (fun i => coef (side i)) i) • axis a)))
          (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m 0
            (Q.m • (q i + (t * coef (side i)) • axis a))) := by
      funext t
      ext i j
      simp only [linkIntegrand, Matrix.of_apply, O.regulatedAmplitude_eq, hline, hph, hprev, hε,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hz, mul_assoc]
    change Jet (fun t => linkIntegrand Q C row ext (fun s => Q.m • ℓ s) (p' t) (p t) μ) _
    rw [hform]
    refine Jet.smul z (Jet.sum _ fun r => Jet.smul _ (Jet.lineProd n (fun i => ?_) fun i => ?_))
    · exact jet_vtxM Q _ _ _ _ a
    · rw [mul_smul]
      exact (jet_electronPropagator hm (q i) (coef (side i)) a (hD i)).smul (1 / I)
  rw [linkProj_eq_of_jet hm key]
  exact seCovPauliValue_smul z _ _

/-- **The projection as a trace `seCtTrace`**, if the ordered product is `z` times `seCtLine`. -/
theorem linkProj_eq_seCtTrace (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (row : Line C → Fin L → ℤ) (ext : Line C → Fin 2 → ℤ) (ℓ : Fin L → Fin 4 → ℝ)
    (side : Fin n → Bool) (q : Fin n → Fin 4 → ℝ) (k : Fin L → Fin 4 → ℝ)
    (hside : ∀ i, ext (.inl (O.line i)) = if side i then ![0, 1] else ![1, 0])
    (hphot : ∀ c, ext (.inr (O.phot c)) = ![0, 0])
    (hq : ∀ i, q i = restU + ∑ s, row (.inl (O.line i)) s • ℓ s)
    (hk : ∀ c, k c = ∑ s, row (.inr (O.phot c)) s • ℓ s)
    (hD : ∀ i, QED.Algebra.DiracTrace.dotV (cx (q i)) (cx (q i)) + 1 ≠ 0)
    {N : ℕ} (od : Fin (N + 1) → Fin L) (j : Fin N) (w : Fin (N + 2) → ℂ)
    (S : Fin (N + 1) → Fin 3 → SeCtDual) (z : ℂ)
    (h : ∀ a μ r, O.dualLine Q (fun i => coef (side i)) q a μ r =
      z • seCtLine od j w (fun i => S i a) r μ) :
    linkProj Q.m (linkIntegrand Q C row ext fun s => Q.m • ℓ s) =
      (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
        (∏ c, (1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k c)) * z * seCtTrace od j w S := by
  rw [O.linkProj_integrand Q hm hε row ext ℓ side q k hside hphot hq hk hD, mul_assoc _ z]
  congr 1
  unfold seCtTrace
  rw [← seCovPauliValue_smul]
  have e : ∀ a μ, (∑ r : Fin L → Fin 4, (∏ c, sdTraceMetricSign (r c)) •
      O.dualLine Q (fun i => coef (side i)) q a μ r) =
      z • seCtContract od j w (fun i => S i a) μ := by
    intro a μ
    simp only [h, seCtContract, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _
  simp only [e]
  rfl

end OpenData

end QED.ChainProof.SetECtNumLink

end
