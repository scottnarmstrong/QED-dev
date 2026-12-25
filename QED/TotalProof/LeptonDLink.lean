/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.SetDPauliFixed
public import QED.ChainProof.SetDPauliValue
public import QED.ChainProof.SetALinkInt
public import QED.ChainProof.SetAPauliLinkGen
import QED.ChainProof.SetDPauliVertex
import QED.ChainProof.SetDWardSoftContinuity
import QED.ChainProof.SetDCovSoftTensor
import QED.ChainProof.SetDFixedLinkReality

/-!
# The fixed-regulator set (d) link for any lepton flavours

The closed loop of the light-by-light vertex is a sum over the flavours of the model. At fixed
regulators its Pauli value is therefore the sum, weighted by the flavour coefficients, of the
per-flavour values `sdPauliFlavour`. This is `QED/ChainProof/SetDFixedLink.lean` without the
restriction to the electron block: it needs the hypotheses `IntHypA`, positive flavour masses and
an open line of mass `P.m`.
-/

@[expose] public section

open Complex Matrix Filter Set
open scoped Topology
open QED.WickModel (Params IsOnePI)
open QED.ChainProof QED.ChainProof.SetDNest QED.ChainProof.SetDWard
open QED.ChainProof.SetALink (IntHypA)
open QED.ChainProof.SetDPauli
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero QED.TwoLoop
open QED.Dirac (vecAct)

namespace QED.TotalProof.LeptonD

variable {F : Type} [Fintype F] [DecidableEq F]

/-- The soft tensor of the closed loop: the flavour-weighted sum of the per-flavour tensors. -/
noncomputable def flavourTensor (Φ : Lepton.Flavors F) (e m mγ Λ : ℝ) (p' p : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ f, (Φ.coeff f : ℂ) • sdSoftTensor e m mγ Λ (Φ.mass f) p' p

/-- The standing hypotheses of the fixed link. -/
structure LinkHyp (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (rep : F → F) : Prop where
  hm : 0 < P.m
  hmγ : 0 < P.mγ
  hΛ : P.mγ ≤ P.Λ
  hmass : ∀ f, 0 < Φ.mass f
  hopen : Φ.mass Φ.openLine = P.m
  hint : ∀ ε : ℝ, 0 < ε → IntHypA { P with ε := ε } Φ D rep

private theorem familyVertex_ward_eq (P : Params) (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (rep : F → F)
    (hH : IntHypA P Φ D rep) (p' p : Fin 4 → ℝ) (ρ α β : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p ρ α β =
      (-(1 / I)) *
        (-(∑ μ, (Minkowski.lower (p' - p) μ : ℂ) *
          jointEnergyFirstIntegral 3
            (sdModelDerivative P Φ p (p' - p) (sdRaisedDirection ρ) α β (Dirac.gamma μ))) +
        ((P.ε : ℂ) * I) * jointEnergyFirstIntegral 3
          (sdModelRemainder P Φ p (p' - p) (sdRaisedDirection ρ) α β)) := by
  rw [SetDPauli.familyVertex_setD_eq_classes, Matrix.of_apply,
    ← sd_summedWard_regulated P Φ D rep hH p' p α β ρ]
  simp only [SetDPauli.fermionSign_repSD, Int.cast_neg, Int.cast_one, one_mul,
    Finset.sum_neg_distrib, mul_neg, neg_mul]

variable {P : Params} {Φ : Lepton.Flavors F} {D : Graded.Counterterms F} {rep : F → F}

private theorem parametric_vertex_is_limit (h : LinkHyp P Φ D rep) (p' p : Fin 4 → ℝ)
    (hpq : IsPairQ P.m p' p) :
    setDVertexLimit P Φ D p' p
      (fun ρ => ∑ μ, (-(Minkowski.lower (p' - p) μ : ℂ)) •
        flavourTensor Φ P.e P.m P.mγ P.Λ p' p μ ρ) := by
  intro ρ α β
  let q := p' - p
  let v := sdRaisedDirection ρ
  have ho : Φ.mass Φ.openLine = P.m := h.hopen
  have hq : 0 ≤ Minkowski.dot q q := hpq.2.2.2.2.le
  have hd (μ : Fin 4) := sd_modelDerivative_limit P Φ p' p v α β (Dirac.gamma μ)
    (by simpa only [ho] using h.hm) h.hmγ h.hΛ h.hmass (by simpa only [ho] using hpq.1)
    (by simpa only [ho] using hpq.2.1) hq
  have hr := sd_modelRemainder_regulator_limit_zero P Φ p' p v α β
    (by simpa only [ho] using h.hm) h.hmγ h.hΛ h.hmass (by simpa only [ho] using hpq.1)
    (by simpa only [ho] using hpq.2.1) hq
  let Q (μ : Fin 4) := sdModelNorm P * ∑ f, (Φ.coeff f : ℂ) *
    sdParamFlavourDerivative P.mγ P.Λ P.m (Φ.mass f) p q v α β (Dirac.gamma μ)
  have hx : Tendsto (fun ε : ℝ =>
      ∑ μ, (Minkowski.lower q μ : ℂ) * jointEnergyFirstIntegral 3
        (sdModelDerivative {P with ε := ε} Φ p q v α β (Dirac.gamma μ))) (𝓝[>] 0)
      (𝓝 (∑ μ, (Minkowski.lower q μ : ℂ) * Q μ)) := by
    refine tendsto_finsetSum Finset.univ fun μ _ => ?_
    simpa only [Q, ho] using (hd μ).const_mul (Minkowski.lower q μ : ℂ)
  have hlim := (hx.neg.add hr).const_mul (-(1 / I))
  have hv : (∑ μ, (-(Minkowski.lower (p' - p) μ : ℂ)) •
        flavourTensor Φ P.e P.m P.mγ P.Λ p' p μ ρ) α β =
      (-(1 / I)) * (-(∑ μ, (Minkowski.lower q μ : ℂ) * Q μ) + 0) := by
    have hT (μ : Fin 4) : flavourTensor Φ P.e P.m P.mγ P.Λ p' p μ ρ α β =
        ∑ f, (Φ.coeff f : ℂ) * sdSoftTensor P.e P.m P.mγ P.Λ (Φ.mass f) p' p μ ρ α β := by
      simp only [flavourTensor, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hT, add_zero,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Q, sdSoftTensor, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [sdSoftVertexNorm, sdModelNorm, q, v]
    ring
  change Tendsto (fun ε : ℝ =>
    Graded.familyVertex {P with ε := ε} Φ D
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p ρ α β) (𝓝[>] 0) _
  rw [← hv] at hlim
  refine hlim.congr' ?_
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hε] with ε hε
  exact (familyVertex_ward_eq {P with ε := ε} Φ D rep (h.hint ε hε) p' p ρ α β).symm

/-- The regulator-free vertex is the contraction of the flavour tensor with the transfer. -/
theorem vertexLimit_eq_derivative (h : LinkHyp P Φ D rep) (p' p : Fin 4 → ℝ)
    (hpq : IsPairQ P.m p' p) {V} (hV : setDVertexLimit P Φ D p' p V) (ρ : Fin 4) :
    V ρ = ∑ μ, (-(Minkowski.lower (p' - p) μ : ℂ)) •
      flavourTensor Φ P.e P.m P.mγ P.Λ p' p μ ρ := by
  ext α β
  exact tendsto_nhds_unique (hV ρ α β) (parametric_vertex_is_limit h p' p hpq ρ α β)

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : SetDSpinMatrix}

private theorem lower_contract (hS : IsSpinLift L S T) (q : Fin 4 → ℝ) (a : Fin 4) :
    ∑ i, (-(Minkowski.lower (L *ᵥ q) i : ℂ)) * (L i a : ℂ) =
      -(Minkowski.lower q a : ℂ) := by
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (by exact_mod_cast hS.lower_mulVec_contract q a)

private theorem tensor_contract_map (hS : IsSpinLift L S T) (q : Fin 4 → ℝ)
    (U W : Fin 4 → Fin 4 → SetDSpinMatrix)
    (hW : ∀ μ ρ, S * W μ ρ * T = ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • U a b)
    (ρ : Fin 4) :
    S * (∑ μ, (-(Minkowski.lower (L *ᵥ q) μ : ℂ)) • W μ ρ) * T =
      vecAct L (fun b => ∑ a, (-(Minkowski.lower q a : ℂ)) • U a b) ρ := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hW,
    Finset.smul_sum, vecAct]
  rw [sum3_rev]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← lower_contract hS q a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq F] in
private theorem flavourTensor_map (Φ : Lepton.Flavors F) (hS : IsSpinLift L S T)
    (e m mγ Λ : ℝ) (p' p : Fin 4 → ℝ) (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ)
    (hM : ∀ f, 0 < Φ.mass f)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (μ ρ : Fin 4) :
    S * flavourTensor Φ e m mγ Λ (L *ᵥ p') (L *ᵥ p) μ ρ * T =
      ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • flavourTensor Φ e m mγ Λ p' p a b := by
  have hc (f : F) :=
    SetDCov.sdSoftTensor_cov e m mγ Λ (Φ.mass f) L S T hS p' p hm hmγ hΛ (hM f) hp' hp hq μ ρ
  simp only [flavourTensor, Finset.sum_apply, Pi.smul_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, hc, Finset.smul_sum]
  symm
  rw [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => smul_comm _ _ _

private theorem vertexLimit_map (h : LinkHyp P Φ D rep) (hS : IsSpinLift L S T)
    (p' p : Fin 4 → ℝ) (hpq : IsPairQ P.m p' p)
    (hp₀' : 0 < (L *ᵥ p') 0) (hp₀ : 0 < (L *ᵥ p) 0)
    (V W : Fin 4 → SetDSpinMatrix) (hV : setDVertexLimit P Φ D p' p V)
    (hW : setDVertexLimit P Φ D (L *ᵥ p') (L *ᵥ p) W) (ρ : Fin 4) :
    S * W ρ * T = vecAct L V ρ := by
  have hqL : L *ᵥ p' - L *ᵥ p = L *ᵥ (p' - p) := (Matrix.mulVec_sub L p' p).symm
  have hpqL : IsPairQ P.m (L *ᵥ p') (L *ᵥ p) := by
    refine ⟨(hS.dot_mulVec p' p').trans hpq.1, (hS.dot_mulVec p p).trans hpq.2.1,
      hp₀', hp₀, ?_⟩
    rw [hqL, hS.dot_mulVec]
    exact hpq.2.2.2.2
  have h₁ : V = fun b => ∑ a, (-(Minkowski.lower (p' - p) a : ℂ)) •
      flavourTensor Φ P.e P.m P.mγ P.Λ p' p a b :=
    funext (vertexLimit_eq_derivative h p' p hpq hV)
  have h₂ : W ρ = ∑ a, (-(Minkowski.lower (L *ᵥ (p' - p)) a : ℂ)) •
      flavourTensor Φ P.e P.m P.mγ P.Λ (L *ᵥ p') (L *ᵥ p) a ρ :=
    (vertexLimit_eq_derivative h (L *ᵥ p') (L *ᵥ p) hpqL hW ρ).trans (by rw [← hqL])
  rw [h₁, h₂]
  exact tensor_contract_map hS (p' - p) (flavourTensor Φ P.e P.m P.mγ P.Λ p' p)
    (flavourTensor Φ P.e P.m P.mγ P.Λ (L *ᵥ p') (L *ᵥ p))
    (flavourTensor_map Φ hS P.e P.m P.mγ P.Λ p' p h.hm h.hmγ h.hΛ h.hmass hpq.1 hpq.2.1
      hpq.2.2.2.2.le) ρ

/-- The set (d) limits form a covariant family. -/
theorem covFamily_vertexLimit (h : LinkHyp P Φ D rep) :
    CovFamily P.m (setDVertexLimit P Φ D) :=
  SetDPauli.covFamily_setDVertexLimit P Φ D h.hm
    (fun p' p hpq => ⟨_, parametric_vertex_is_limit h p' p hpq⟩)
    (fun _ _ _ hS => vertexLimit_map h hS)

private theorem cycC_fixes_rest (m : ℝ) : cycC *ᵥ restMomentum m = restMomentum m := by
  funext i
  fin_cases i <;> simp [cycC, restMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

omit [DecidableEq F] in
private theorem rot_flavourTensor_rest (Φ : Lepton.Flavors F) (e m mγ Λ : ℝ)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM : ∀ f, 0 < Φ.mass f) :
    rotTensor cycC spinC spinCInv
        (flavourTensor Φ e m mγ Λ (restMomentum m) (restMomentum m)) =
      flavourTensor Φ e m mγ Λ (restMomentum m) (restMomentum m) := by
  have hS := isSpinLift_cycC
  have hq : 0 ≤ Minkowski.dot (restMomentum m - restMomentum m)
      (restMomentum m - restMomentum m) := by simp [Minkowski.dot]
  funext μ ρ
  have hW := flavourTensor_map Φ hS e m mγ Λ (restMomentum m) (restMomentum m) hm hmγ hΛ hM
    dot_restMomentum dot_restMomentum hq μ ρ
  rw [cycC_fixes_rest] at hW
  calc
    _ = spinCInv * (∑ a, ∑ b, ((cycC μ a : ℂ) * (cycC ρ b : ℂ)) •
          flavourTensor Φ e m mγ Λ (restMomentum m) (restMomentum m) a b) * spinC := by
        simp only [rotTensor, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [← hW, ← Matrix.mul_assoc spinCInv (spinC * _) spinCInv, ← Matrix.mul_assoc spinCInv spinC,
        hS.mul_eq_one', Matrix.one_mul, Matrix.mul_assoc, hS.mul_eq_one', Matrix.mul_one]

private theorem covariantPauliValue_add (e m : ℝ)
    (X Y : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m (X + Y) = covariantPauliValue e m X + covariantPauliValue e m Y := by
  simp only [covariantPauliValue_eq_transverse, Pi.add_apply, Finset.sum_add_distrib,
    Matrix.add_mul, trace_add, mul_add, add_div]
  ac_rfl

/-- The projection is homogeneous in the tensor. -/
theorem covariantPauliValue_smul (e m : ℝ) (c : ℂ)
    (X : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m (c • X) = c * covariantPauliValue e m X := by
  simp only [covariantPauliValue_eq_transverse, Pi.smul_apply, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← Finset.mul_sum, mul_left_comm (m : ℂ) c, mul_div_assoc]

private theorem covariantPauliValue_sum (e m : ℝ) {ι : Type*} (s : Finset ι)
    (X : ι → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m (∑ i ∈ s, X i) = ∑ i ∈ s, covariantPauliValue e m (X i) := by
  have h0 : covariantPauliValue e m 0 = 0 := by
    simpa using covariantPauliValue_smul e m 0 0
  exact map_sum (AddMonoidHom.mk ⟨covariantPauliValue e m, h0⟩ (covariantPauliValue_add e m)) X s

private theorem normalized_sdPauliFlavour (e m mγ Λ M : ℝ) (he : e ≠ 0) :
    covariantPauliValue e m (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m)) =
      (e : ℂ) ^ 6 / (64 * (Real.pi : ℂ) ^ 6) * (sdPauliFlavour e m mγ Λ M : ℂ) := by
  let z := covariantPauliValue e m (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m))
  have hz : (z.re : ℂ) = z := by
    apply Complex.ext
    · exact ofReal_re _
    · rw [ofReal_im, im_covariantPauliValue_sdSoftTensor_rest e m mγ Λ M]
  change z = _
  unfold sdPauliFlavour
  push_cast
  change z = _ * (_ * (z.re : ℂ))
  rw [hz]
  have heC : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

omit [DecidableEq F] in
private theorem covariantPauliValue_flavourTensor (Φ : Lepton.Flavors F) (e m mγ Λ : ℝ)
    (he : e ≠ 0) :
    covariantPauliValue e m (flavourTensor Φ e m mγ Λ (restMomentum m) (restMomentum m)) =
      (e : ℂ) ^ 6 * ((∑ f, Φ.coeff f * sdPauliFlavour e m mγ Λ (Φ.mass f) : ℝ) : ℂ) /
        (64 * (Real.pi : ℂ) ^ 6) := by
  simp only [flavourTensor, covariantPauliValue_sum, covariantPauliValue_smul,
    normalized_sdPauliFlavour _ _ _ _ _ he, ofReal_sum, ofReal_mul, Finset.mul_sum,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- **The fixed-regulator link for set (d)**: at fixed regulators the form factor tends to the
flavour-weighted sum of the per-flavour Pauli values. -/
theorem fixedLink (h : LinkHyp P Φ D rep) (he : P.e ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P.m ^ 2 →
      Minkowski.dot p p = -P.m ^ 2 → 0 < p' 0 → 0 < p 0 →
      0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
      (∃ V, Graded.IsFamilyVertexLimit P Φ D
        (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p V) ∧
      ∀ V, Graded.IsFamilyVertexLimit P Φ D
          (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p' p V →
        (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F) ∧
        ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F →
          ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P.e : ℂ) ^ 6 -
            ((∑ f, Φ.coeff f * sdPauliFlavour P.e P.m P.mγ P.Λ (Φ.mass f) : ℝ) : ℂ)‖ < η := by
  set a : ℝ := ∑ f, Φ.coeff f * sdPauliFlavour P.e P.m P.mγ P.Λ (Φ.mass f) with ha
  let Lim := setDVertexLimit P Φ D
  have H : CovFamily P.m Lim := covFamily_vertexLimit h
  have hM := isMirrorRel_setDVertexLimit P Φ D
  let W (Q : ℝ) := flavourTensor Φ P.e P.m P.mγ P.Λ (boostMomentum P.m Q) (restMomentum P.m)
  have hW : ContinuousAt W 0 := by
    have hc (f : F) : ContinuousAt (fun Q : ℝ => (Φ.coeff f : ℂ) •
        sdSoftTensor P.e P.m P.mγ P.Λ (Φ.mass f) (boostMomentum P.m Q) (restMomentum P.m)) 0 :=
      (continuousAt_sdSoftTensor_canonical P.e P.m P.mγ P.Λ (Φ.mass f) h.hm h.hmγ h.hΛ
        (h.hmass f)).const_smul (Φ.coeff f : ℂ)
    have hs := tendsto_finsetSum Finset.univ fun f _ => hc f
    have hfun : W = fun Q => ∑ f, (Φ.coeff f : ℂ) •
        sdSoftTensor P.e P.m P.mγ P.Λ (Φ.mass f) (boostMomentum P.m Q) (restMomentum P.m) := by
      funext Q
      rfl
    rw [hfun]
    exact hs
  have hDeriv : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, Lim (boostMomentum P.m Q) (restMomentum P.m) V →
      ∀ ρ, V ρ = ∑ μ,
        (-(Minkowski.lower (boostMomentum P.m Q - restMomentum P.m) μ : ℂ)) • W Q μ ρ := by
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    intro V hV ρ
    exact vertexLimit_eq_derivative h _ _ (H.isPairQ_canonical hQ) hV ρ
  have ht := tendsto_pauliAtCanonical_of_derivative he H hW hDeriv
  have hzero : boostMomentum P.m 0 = restMomentum P.m := by
    simp [boostMomentum, restMomentum]
  have hrot : rotTensor cycC spinC spinCInv (W 0) = W 0 := by
    simpa only [W, hzero] using
      rot_flavourTensor_rest Φ P.e P.m P.mγ P.Λ h.hm h.hmγ h.hΛ h.hmass
  rw [derivativePauliValue_eq_covariant_of_rot isSpinLift_cycC hrot] at ht
  have hval : covariantPauliValue P.e P.m (W 0) =
      (P.e : ℂ) ^ 6 * (a : ℂ) / (64 * (Real.pi : ℂ) ^ 6) := by
    simpa only [W, hzero, ha] using
      covariantPauliValue_flavourTensor Φ P.e P.m P.mγ P.Λ he
  rw [hval] at ht
  obtain ⟨q₀, hq₀, hq⟩ := H.formFactor_pauli_of_tendsto
    (fun _ _ hpq _ hV => H.isMirrorSymmetric_of_mirrorRel hM hpq hV) he ht η hη
  have heC : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm : 64 * (Real.pi : ℂ) ^ 6 *
      (((P.e : ℂ) ^ 6 * (a : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)) / (P.e : ℂ) ^ 6 = (a : ℂ) := by
    field_simp
  refine ⟨q₀, hq₀, fun p' p hp' hp hp'₀ hp₀ hpos hsmall => ?_⟩
  have hpq : IsPairQ P.m p' p := ⟨hp', hp, hp'₀, hp₀, hpos⟩
  refine ⟨H.exists' p' p hpq, fun V hV => ?_⟩
  simpa only [hnorm] using hq p' p hpq hsmall V hV

end QED.TotalProof.LeptonD

end
