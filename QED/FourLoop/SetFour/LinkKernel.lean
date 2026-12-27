/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkSoft
public import QED.FourLoop.SetFour.LinkGain
public import QED.FourLoop.SetFour.RingValue
import QED.FourLoop.SetFour.RestValue
import QED.ChainProof.SetDCovSoftTensor
import QED.ChainProof.SetDPauliCov

/-!
# The integral of the kernel at rest

The kernel `softKer` times three propagators with masses not below the photon mass is absolutely
integrable, and the integral is the Pauli projection of `sdPhysicalSoftTensor` (`softKer_value`).
Both are the limit of the same energy-first integrals at vanishing prescription. With the
photon functions `weightC` in place of the three propagators the integral is `ringValue`
(`ringValue_eq_softTensor`).
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Real

namespace QED.FourLoop.Link

open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest QED.ChainProof.SetDPauli
open QED.ChainProof.SetDCov
open QED.TwoLoop (jointEnergyFirstIntegral)
open QED.TwoLoop.PauliZero (restMomentum boostMomentum dot_restMomentum)
open QED.TwoLoop.LimitCovariance
open QED.ChainPilot QED.ChainPilot.KS
open QED.WickModel (Params)
open QED.OrderNine QED.Graded
open QED.Integration.LoopParam

variable {X : Params} {M : ℝ} {D : Ct}

/-! ### The square of the photon momenta -/

theorem continuous_softPoint (X : Params) : Continuous (softPoint X) :=
  continuous_tl.comp (f := fun ℓ : Fin 3 → Fin 4 → ℝ =>
    (![X.mγ / 4, 0, 0], 0, I, (fun s => ℓ s 0), fun s => Fin.tail (ℓ s)))
    (by unfold Fin.tail; fun_prop)

theorem softSq_meas (X : Params) (j : Fin 3) : Measurable (softSq X j) :=
  (differentiable_dotC.continuous.comp
    ((differentiable_lc _ _).continuous.comp (continuous_softPoint X))).measurable

theorem shellQ_rest (m : ℝ) : shellQ m 0 = 0 := by
  funext i
  fin_cases i <;> simp [shellQ, boostMomentum, restMomentum]

/-- The point with the prescription `ε`, cut off to `[0, 1]`, and `Q = 0`. -/
private noncomputable def corner (h : Physical X) (ε : ℝ) : Corner (topQ X) :=
  ⟨(projIcc 0 1 zero_le_one ε, 0), (projIcc 0 1 zero_le_one ε).2, le_rfl, (topQ_pos h).le⟩

theorem softSq_re (h : Physical X) (ℓ : Fin 3 → Fin 4 → ℝ) (j : Fin 3) :
    -(X.mγ ^ 2 / 2) ≤ (softSq X j ℓ).re := by
  obtain ⟨η, hη⟩ := photon_safe h le_rfl j
  have h1 := (hη (corner h 0)).square_flat (linF ((![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] :
    Fin 3 → Fin 3 → ℤ) j) fun s => ℓ s 0) (spat ((![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] :
    Fin 3 → Fin 3 → ℤ) j) ((![0, 0, -shellQ X.m 0] : Fin 3 → Fin 4 → ℝ) j)
      fun s => Fin.tail (ℓ s))
  have h2 := lc_tl ((shellRoute X).c (corner h 0)) ((shellRoute X).β (corner h 0))
    ((![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℤ) j)
    ((![0, 0, -shellQ X.m 0] : Fin 3 → Fin 4 → ℝ) j) I (fun s => ℓ s 0) fun s => Fin.tail (ℓ s)
  dsimp only at h1
  erw [← h2, shellQ_rest] at h1
  change -(X.mγ / 2) ^ 2 ≤ (softSq X j ℓ).re at h1
  nlinarith [sq_nonneg X.mγ]

/-! ### Integrals against a fixed weight -/

/-- The integral of `F` times the weight `w` converges and is `c`. -/
private structure Rep {Z : Type*} [MeasureSpace Z] (w F : Z → ℂ) (c : ℂ) : Prop where
  int : Integrable fun z => F z * w z
  val : c = ∫ z, F z * w z

private theorem Rep.const_mul {Z : Type*} [MeasureSpace Z] {w F : Z → ℂ} {c : ℂ}
    (H : Rep w F c) (a : ℂ) : Rep w (fun z => a * F z) (a * c) := by
  have e : (fun z => a * F z * w z) = fun z => a * (F z * w z) := by
    funext z; ring
  constructor
  · rw [e]
    exact H.int.const_mul a
  · rw [e, integral_const_mul, ← H.val]

private theorem Rep.sum {Z ι : Type*} [MeasureSpace Z] {w : Z → ℂ} {F : ι → Z → ℂ} {c : ι → ℂ}
    (s : Finset ι) (H : ∀ i ∈ s, Rep w (F i) (c i)) :
    Rep w (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, c i) := by
  have e : (fun z => (∑ i ∈ s, F i z) * w z) = fun z => ∑ i ∈ s, F i z * w z := by
    funext z; exact Finset.sum_mul _ _ _
  constructor
  · rw [e]
    exact integrable_finsetSum _ fun i hi => (H i hi).int
  · rw [e, integral_finsetSum _ fun i hi => (H i hi).int]
    exact Finset.sum_congr rfl fun i hi => (H i hi).val

/-- Three photon propagators with the masses `γ j`. -/
private noncomputable def masses (X : Params) (γ : Fin 3 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∏ j, (softSq X j ℓ + (γ j : ℂ) ^ 2)⁻¹

/-- **One word.** The limit of the energy-first integral at vanishing prescription is the
parametric value on one side, and the integral over the rotated momenta on the other side. -/
private theorem word_rep (h : Physical X) (hM : X.m ≤ M) {γ : Fin 3 → ℝ} (hγ : ∀ j, X.mγ ≤ γ j)
    (W : Word) (hW : W.mode = none → W.masked = true) (v : Fin 4 → ℝ) (K : ℂ) :
    Rep (masses X γ)
      (fun ℓ => I ^ 3 * (K * W.part X.m M 0 (restMomentum X.m) 0 v (softPoint X ℓ)))
      (sdParamWordValue W.o W.g γ X.m M (restMomentum X.m) 0 v W.masked W.mode W.j W.rs K) := by
  have hg := h.hγ
  have hm := h.hm
  set G : Corner (topQ X) → CLoops → ℂ := fun ω w =>
    K * W.part X.m M ω.1.1 (restMomentum X.m) (shellQ X.m ω.1.2) v w *
      ∏ i, (denC (γ i) ω.1.1 (photonC (shellQ X.m ω.1.2) i w))⁻¹ with hG
  have H : Tilt (shellRoute X) (sdWardRows W.o) (W.expo + photonExpo) G :=
    ((W.tilt_part h hM v).const_mul K).mul (Tilt.prod Finset.univ fun i _ =>
      tilt_pole h (by linarith [hγ i]) W.o i)
  have hF := W.fair hW
  have e0 (ℓ : Fin 3 → Fin 4 → ℝ) : turned (shellRoute X) G (corner h 0) ℓ =
      K * W.part X.m M 0 (restMomentum X.m) 0 v (softPoint X ℓ) * masses X γ ℓ := by
    have hp : ((projIcc (0 : ℝ) 1 zero_le_one 0 : Icc (0 : ℝ) 1) : ℝ) = 0 := by simp
    simp only [turned, path_eq, hG, corner, hp, shellQ_rest, masses, denC, softSq, ofReal_zero,
      zero_mul, sub_zero]
  have hi := (H.turned_integrable_of hF (corner h 0)).congr (.of_forall e0)
  -- the two limits
  have hq : 0 ≤ Minkowski.dot (restMomentum X.m - restMomentum X.m)
      (restMomentum X.m - restMomentum X.m) := by simp [Minkowski.dot]
  have hL := (sd_paramWord_integrable_and_limit W.o W.g γ X.m M (min (X.mγ ^ 2) (X.m ^ 2))
    (restMomentum X.m) (restMomentum X.m) v W.masked W.mode W.j W.rs K hW hm (by positivity)
    (fun i => (min_le_left _ _).trans (pow_le_pow_left₀ hg.le (hγ i) 2))
    ((min_le_right _ _).trans (pow_le_pow_left₀ hm.le hM 2)) dot_restMomentum dot_restMomentum
    hq).2
  rw [sub_self] at hL
  have hc : Continuous (corner h) := by
    unfold corner
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_projIcc).prodMk
      continuous_const) _
  have hR := (((H.continuous_integral_of hF).comp hc).const_mul (I ^ 3)).tendsto 0
  have hE : ∀ᶠ ε : ℝ in 𝓝[>] 0, I ^ 3 * ∫ ℓ, turned (shellRoute X) G (corner h ε) ℓ =
      jointEnergyFirstIntegral 3
        (sdParamWordKernel W.o W.g γ X.m M ε (restMomentum X.m) 0 v W.masked W.mode W.j W.rs
          K) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    have hp : ((projIcc (0 : ℝ) 1 zero_le_one ε : Icc (0 : ℝ) 1) : ℝ) = ε := by
      rw [projIcc_of_mem zero_le_one ⟨hε.1.le, hε.2.le⟩]
    rw [← H.integral_eq_of hF (ω := corner h ε) (by simpa [corner, hp] using hε.1)]
    refine congrArg _ (funext fun ℓ => ?_)
    rw [W.kernel_eq]
    simp only [hG, corner, hp, shellQ_rest]
  have key := tendsto_nhds_unique (hL.congr' (hE.mono fun _ h => h.symm))
    (hR.mono_left nhdsWithin_le_nhds)
  simp only [Function.comp_apply, e0] at key
  have e1 : (fun ℓ => I ^ 3 * (K * W.part X.m M 0 (restMomentum X.m) 0 v (softPoint X ℓ)) *
      masses X γ ℓ) = fun ℓ => I ^ 3 * (K * W.part X.m M 0 (restMomentum X.m) 0 v (softPoint X ℓ) *
        masses X γ ℓ) := by
    funext ℓ; ring
  constructor
  · rw [e1]
    exact hi.const_mul _
  · rw [e1, integral_const_mul]
    exact key

/-! ### The tensor -/

private theorem tensor_rep (h : Physical X) (hM : X.m ≤ M) {γ : Fin 3 → ℝ}
    (hγ : ∀ j, X.mγ ≤ γ j) (μ ρ α β : Fin 4) :
    Rep (masses X γ) (fun ℓ => softTensor X M ℓ μ ρ α β)
      (sdPhysicalSoftTensor 1 X.m M γ μ ρ α β) := by
  have e : (fun ℓ => softTensor X M ℓ μ ρ α β) = fun ℓ => sdSoftVertexNorm 1 *
      ∑ u₁ : Fin 4, ∑ u₀ : Fin 4, ∑ u₂ : Fin 4, ∑ o : Bool, ∑ g : Fin 3,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, I ^ 3 * (wordCoeff o g ![u₀, u₁, u₂] μ α β a b *
            (Word.mk o g false (some bump) j (sdParamSpinPairs a b)).part X.m M 0
              (restMomentum X.m) 0 (sdRaisedDirection ρ) (softPoint X ℓ)) := by
    funext ℓ
    simp only [softTensor, Matrix.of_apply, tensorKer, ← Finset.mul_sum]
    exact mul_left_comm _ _ _
  rw [e]
  refine Rep.const_mul ?_ _
  refine Rep.sum _ fun u₁ _ => Rep.sum _ fun u₀ _ => Rep.sum _ fun u₂ _ => Rep.sum _ fun o _ =>
    Rep.sum _ fun g _ => Rep.sum _ fun j _ => Rep.sum _ fun bump _ => Rep.sum _ fun a _ =>
    Rep.sum _ fun b _ => ?_
  exact word_rep h hM hγ ⟨o, g, false, some bump, j, sdParamSpinPairs a b⟩ (by simp)
    (sdRaisedDirection ρ) _

/-- **The tensor with three photon masses** is the integral over the rotated momenta. -/
theorem softTensor_value (h : Physical X) (hM : X.m ≤ M) {γ : Fin 3 → ℝ}
    (hγ : ∀ j, X.mγ ≤ γ j) (μ ρ α β : Fin 4) :
    sdPhysicalSoftTensor 1 X.m M γ μ ρ α β =
      ∫ ℓ, softTensor X M ℓ μ ρ α β * ∏ j, (softSq X j ℓ + (γ j : ℂ) ^ 2)⁻¹ :=
  (tensor_rep h hM hγ μ ρ α β).val

theorem continuous_eval_poly (P : MvPolynomial (Fin 4) ℂ) :
    Continuous fun k : Fin 4 → ℂ => MvPolynomial.eval k P := (polynomial_diff P).continuous

theorem Word.meas_part (W : Word) (m M ε : ℝ) (p q v : Fin 4 → ℝ) :
    Measurable (W.part m M ε p q v) := by
  have hl (i : Fin 9) : Measurable (lineC W.o W.g p q i) :=
    (differentiable_lc _ _).continuous.measurable
  have hd (N : ℝ) (i : Fin 9) : Measurable fun w => (denC N ε (lineC W.o W.g p q i w))⁻¹ :=
    ((differentiable_denC N ε).continuous.measurable.comp (hl i)).inv
  unfold Word.part
  refine Measurable.mul (Finset.measurable_prod _ fun i _ =>
    ((continuous_eval_poly _).measurable.comp (hl _)).mul (hd _ _)) ?_
  split_ifs
  · exact hd _ _
  · exact measurable_const

theorem softTensor_meas (X : Params) (M : ℝ) (μ ρ α β : Fin 4) :
    Measurable fun ℓ => softTensor X M ℓ μ ρ α β := by
  simp only [softTensor, Matrix.of_apply, tensorKer]
  refine Measurable.const_mul (Measurable.const_mul ?_ _) _
  refine Finset.measurable_sum _ fun u₁ _ => Finset.measurable_sum _ fun u₀ _ =>
    Finset.measurable_sum _ fun u₂ _ => Finset.measurable_sum _ fun o _ =>
    Finset.measurable_sum _ fun g _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun bump _ => Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun b _ => ?_
  exact ((Word.meas_part _ _ _ _ _ _ _).comp (continuous_softPoint X).measurable).const_mul _

/-! ### Convergence -/

/-- The decay of three propagators of the photon mass is the decay of three factors
`1 / (1 + |s|)`. -/
private theorem decay_of_masses (h : Physical X) {F : (Fin 3 → Fin 4 → ℝ) → ℂ} (hF : Measurable F)
    (hi : Integrable fun ℓ => F ℓ * masses X (fun _ => X.mγ) ℓ) :
    Integrable fun ℓ => ‖F ℓ‖ * ∏ j, (1 + ‖softSq X j ℓ‖)⁻¹ := by
  have hg := h.hγ
  have hm : Measurable fun ℓ => ∏ j, (1 + ‖softSq X j ℓ‖)⁻¹ :=
    Finset.measurable_prod _ fun j _ => ((softSq_meas X j).norm.const_add _).inv
  refine (hi.norm.const_mul ((1 + X.mγ ^ 2) ^ 3)).mono' (hF.norm.mul hm).aestronglyMeasurable
    (.of_forall fun ℓ => ?_)
  have hj (j : Fin 3) : (1 + ‖softSq X j ℓ‖)⁻¹ ≤
      (1 + X.mγ ^ 2) * ‖(softSq X j ℓ + (X.mγ : ℂ) ^ 2)⁻¹‖ := by
    have h1 : softSq X j ℓ + (X.mγ : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have h2 := congrArg Complex.re h0
      have h3 := softSq_re h ℓ j
      simp only [add_re, ← ofReal_pow, ofReal_re, zero_re] at h2
      nlinarith
    have h2 : ‖softSq X j ℓ + (X.mγ : ℂ) ^ 2‖ ≤ (1 + X.mγ ^ 2) * (1 + ‖softSq X j ℓ‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [← ofReal_pow, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg (sq_nonneg X.mγ) (norm_nonneg (softSq X j ℓ))]
    have h3 := norm_pos_iff.2 h1
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h0 : 0 ≤ ∏ j, (1 + ‖softSq X j ℓ‖)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) h0), norm_mul, masses, norm_prod]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    fun j _ => hj j) (norm_nonneg (F ℓ))).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem softTensor_integrable (h : Physical X) (hM : X.m ≤ M) (μ ρ α β : Fin 4) :
    Integrable fun ℓ => ‖softTensor X M ℓ μ ρ α β‖ * ∏ j, (1 + ‖softSq X j ℓ‖)⁻¹ :=
  decay_of_masses h (softTensor_meas X M μ ρ α β)
    (tensor_rep h hM (fun _ => le_rfl) μ ρ α β).int

/-! ### The Pauli projection -/

private theorem derivative_coeff (m : ℝ) :
    ∃ c : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℂ, ∀ (e : ℝ)
      (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      derivativePauliValue e m W = (∑ p, c p * W p.1 p.2.1 p.2.2.1 p.2.2.2) / e := by
  obtain ⟨u, A, d, hA⟩ : ∃ (u : Fin 4 → ℂ) (A : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (d : ℂ),
      ∀ (e : ℝ) (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ), derivativePauliValue e m W =
        (m : ℂ) * (∑ ρ, Matrix.trace ((∑ μ, u μ • W μ ρ) * A ρ)) / ((e : ℂ) * d) :=
    ⟨fun μ => _, fun ρ => _, _, fun e W => rfl⟩
  refine ⟨fun p => m * u p.1 * A p.2.1 p.2.2.2 p.2.2.1 / d, fun e W => ?_⟩
  rw [hA]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_div]
  refine ((Finset.sum_congr rfl fun ρ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

private def labels : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 3 → Fin 4) where
  toFun t := ![t.2.1, t.1, t.2.2]
  invFun u := (u 1, u 0, u 2)
  left_inv t := by rcases t with ⟨i, j, k⟩; rfl
  right_inv u := by funext i; fin_cases i <;> rfl

private theorem sum_labels (F : (Fin 3 → Fin 4) → ℂ) :
    (∑ u₁, ∑ u₀, ∑ u₂, F ![u₀, u₁, u₂]) = ∑ u, F u := by
  simpa only [Fintype.sum_prod_type, labels, Equiv.coe_fn_mk] using labels.sum_comp F

private theorem tensor_words (m M : ℝ) (γ : Fin 3 → ℝ) (μ ρ : Fin 4) :
    sdPhysicalSoftTensor 1 m M γ μ ρ =
      sdSoftVertexNorm 1 • ∑ o : Bool, ∑ g : Fin 3,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          sdCovWordValue o g γ m M (restMomentum m) 0 bump j (fun _ => false) μ ρ := by
  ext α β
  simp only [sdPhysicalSoftTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  congr 1
  rw [sum_labels (fun u => ∑ o : Bool, ∑ g : Fin 3,
    ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
        sdParamWordValue o g γ m M (restMomentum m) 0 (sdRaisedDirection ρ)
          false (some bump) j (sdParamSpinPairs a b)
          ((∏ i, sdParamPhotonFactor u i false) * sdParamSpinCoeff (fun i => Dirac.gamma (u i))
            (sdParamGammas o g u (Dirac.gamma μ)) α β a b))]
  simp only [sdCovWordValue, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The action of a Lorentz matrix on both vector indices. -/
private noncomputable def act (L : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → SetDSpinMatrix) (μ ρ : Fin 4) : SetDSpinMatrix :=
  ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • W a b

private theorem act_sum {ι : Type*} {L : Matrix (Fin 4) (Fin 4) ℝ} (s : Finset ι)
    (W : ι → Fin 4 → Fin 4 → SetDSpinMatrix) (μ ρ : Fin 4) :
    act L (fun a b => ∑ i ∈ s, W i a b) μ ρ = ∑ i ∈ s, act L (W i) μ ρ := by
  simp only [act, Finset.smul_sum]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

private theorem act_smul {L : Matrix (Fin 4) (Fin 4) ℝ} (c : ℂ)
    (W : Fin 4 → Fin 4 → SetDSpinMatrix) (μ ρ : Fin 4) :
    act L (fun a b => c • W a b) μ ρ = c • act L W μ ρ := by
  simp only [act, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _

/-- The tensor is invariant under the cyclic rotation of the axes. -/
private theorem tensor_rot {m b : ℝ} (hm : 0 < m) (hb : 0 < b) {γ : Fin 3 → ℝ}
    (hγ : ∀ i, b ≤ γ i ^ 2) (hM : b ≤ M ^ 2) :
    rotTensor cycC spinC spinCInv (sdPhysicalSoftTensor 1 m M γ) =
      sdPhysicalSoftTensor 1 m M γ := by
  have hS := isSpinLift_cycC
  have hr : cycC.mulVec (restMomentum m) = restMomentum m := by
    funext i
    fin_cases i <;> simp [cycC, restMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hq : 0 ≤ Minkowski.dot (restMomentum m - restMomentum m)
      (restMomentum m - restMomentum m) := by simp [Minkowski.dot]
  have hw (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) (μ ρ : Fin 4) :
      spinC * sdCovWordValue o g γ m M (restMomentum m) 0 bump j (fun _ => false) μ ρ * spinCInv =
        act cycC (sdCovWordValue o g γ m M (restMomentum m) 0 bump j fun _ => false) μ ρ := by
    have := sdCovWordValue_map hS o g γ m M b (restMomentum m) (restMomentum m) bump j
      (fun _ => false) μ ρ hm hb hγ hM dot_restMomentum dot_restMomentum hq
    rwa [hr, sub_self, Matrix.mulVec_zero] at this
  have hW (μ ρ : Fin 4) : spinC * sdPhysicalSoftTensor 1 m M γ μ ρ * spinCInv =
      act cycC (sdPhysicalSoftTensor 1 m M γ) μ ρ := by
    have e : sdPhysicalSoftTensor 1 m M γ = fun a b => sdSoftVertexNorm 1 • ∑ o : Bool,
        ∑ g : Fin 3, ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool,
          sdCovWordValue o g γ m M (restMomentum m) 0 bump j (fun _ => false) a b := by
      funext a b
      exact tensor_words m M γ a b
    rw [e]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, act_smul, act_sum,
      hw]
  funext μ ρ
  have e : rotTensor cycC spinC spinCInv (sdPhysicalSoftTensor 1 m M γ) μ ρ =
      spinCInv * act cycC (sdPhysicalSoftTensor 1 m M γ) μ ρ * spinC := by
    simp only [rotTensor, act, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, ← hW, ← Matrix.mul_assoc spinCInv (spinC * _), ← Matrix.mul_assoc spinCInv spinC,
    hS.mul_eq_one', Matrix.one_mul, Matrix.mul_assoc, hS.mul_eq_one', Matrix.mul_one]

/-! ### The kernel -/

private theorem kernel_rep (h : Physical X) (hM : X.m ≤ M) {γ : Fin 3 → ℝ}
    (hγ : ∀ j, X.mγ ≤ γ j) : Rep (masses X γ) (softKer X M)
      (covariantPauliValue 1 X.m (sdPhysicalSoftTensor 1 X.m M γ)) := by
  have hg := h.hγ
  have hm := h.hm
  rw [← derivativePauliValue_eq_covariant_of_rot isSpinLift_cycC (tensor_rot (M := M)
    (b := min (X.mγ ^ 2) (X.m ^ 2)) hm (by positivity)
    (fun i => (min_le_left _ _).trans (pow_le_pow_left₀ hg.le (hγ i) 2))
    ((min_le_right _ _).trans (pow_le_pow_left₀ hm.le hM 2)))]
  obtain ⟨c, hc⟩ := derivative_coeff X.m
  have e : softKer X M = fun ℓ => ∑ p, c p * softTensor X M ℓ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    funext ℓ
    rw [softKer, hc, ofReal_one, div_one]
  rw [e, hc, ofReal_one, div_one]
  exact Rep.sum _ fun p _ => (tensor_rep h hM hγ _ _ _ _).const_mul _

theorem softKer_meas (X : Params) (M : ℝ) : Measurable (softKer X M) := by
  obtain ⟨c, hc⟩ := derivative_coeff X.m
  have e : softKer X M = fun ℓ =>
      (∑ p, c p * softTensor X M ℓ p.1 p.2.1 p.2.2.1 p.2.2.2) / ((1 : ℝ) : ℂ) := by
    funext ℓ
    rw [softKer, hc]
  rw [e]
  exact (Finset.measurable_sum _ fun p _ => (softTensor_meas X M _ _ _ _).const_mul _).div_const _

/-- **Convergence of the kernel** with the decay of three propagators. -/
theorem softKer_integrable (h : Physical X) (hM : X.m ≤ M) :
    Integrable fun ℓ => ‖softKer X M ℓ‖ * ∏ j, (1 + ‖softSq X j ℓ‖)⁻¹ :=
  decay_of_masses h (softKer_meas X M) (kernel_rep h hM fun _ => le_rfl).int

/-- **The value of the kernel** with three photon masses. -/
theorem softKer_value (h : Physical X) (hM : X.m ≤ M) {γ : Fin 3 → ℝ} (hγ : ∀ j, X.mγ ≤ γ j) :
    covariantPauliValue 1 X.m (sdPhysicalSoftTensor 1 X.m M γ) =
      ∫ ℓ, softKer X M ℓ * ∏ j, (softSq X j ℓ + (γ j : ℂ) ^ 2)⁻¹ :=
  (kernel_rep h hM hγ).val

/-! ### The photon functions of the renormalized vacuum polarization -/

theorem mass_ge (h : Physical X) (f : Fin 3) : X.m ≤ X.mass f := by
  fin_cases f
  exacts [le_rfl, h.h₁.le, h.h₂.le]

/-- **The kernel with the photon functions** gives the value `ringValue`. -/
theorem ringValue_eq_softKer (h : Physical X) (hd : lower X D) :
    256 * π ^ 8 / X.e ^ 8 * (X.e ^ 6 * ∑ f, X.loopCoeff f *
      (∫ ℓ, softKer X (X.mass f) ℓ *
        weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ)).re) = Ring.ringValue X :=
  ringValue_of_kernel h hd (fun _ => (softKer_meas X _).aestronglyMeasurable) (softSq_meas X)
    (softSq_re h) (fun f => softKer_integrable h (mass_ge h f))
    fun _ _ hγ => softKer_value h (mass_ge h _) hγ

/-- The entries of the tensor with the photon functions are integrable. -/
theorem softTensor_weight_integrable (h : Physical X) (hM : X.m ≤ M) (μ ρ α β : Fin 4) :
    Integrable fun ℓ => softTensor X M ℓ μ ρ α β *
      weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ) :=
  integrable_weightC h (softTensor_meas X M μ ρ α β).aestronglyMeasurable (softSq_meas X)
    (softSq_re h) (softTensor_integrable h hM μ ρ α β)

/-- **The Pauli projection of the light-by-light tensor at rest** with one renormalized photon, in
the normalization of the eighth-order coefficient, is `ringValue`. -/
theorem ringValue_eq_softTensor (h : Physical X) (hd : lower X D) :
    256 * π ^ 8 / X.e ^ 8 * (derivativePauliValue X.e X.m fun μ ρ => Matrix.of fun α β =>
      (X.e : ℂ) ^ 7 * ∑ f, (X.loopCoeff f : ℂ) * ∫ ℓ, softTensor X (X.mass f) ℓ μ ρ α β *
        weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ)).re = Ring.ringValue X := by
  rw [← ringValue_eq_softKer h hd]
  congr 1
  obtain ⟨c, hc⟩ := derivative_coeff X.m
  have he : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.he
  have hk (f : Fin 3) : ∫ ℓ, softKer X (X.mass f) ℓ *
      weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ) =
        ∑ p, c p * ∫ ℓ, softTensor X (X.mass f) ℓ p.1 p.2.1 p.2.2.1 p.2.2.2 *
          weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ) := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun p _ =>
      (softTensor_weight_integrable h (mass_ge h f) _ _ _ _).const_mul _]
    refine integral_congr_ae (.of_forall fun ℓ => ?_)
    simp only [softKer, hc, ofReal_one, div_one, Finset.sum_mul, mul_assoc]
  have e : (derivativePauliValue X.e X.m fun μ ρ => Matrix.of fun α β =>
      (X.e : ℂ) ^ 7 * ∑ f, (X.loopCoeff f : ℂ) * ∫ ℓ, softTensor X (X.mass f) ℓ μ ρ α β *
        weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ)) =
      ((X.e ^ 6 : ℝ) : ℂ) * ∑ f, (X.loopCoeff f : ℂ) * ∫ ℓ, softKer X (X.mass f) ℓ *
        weightC X D (softSq X 0 ℓ) (softSq X 1 ℓ) (softSq X 2 ℓ) := by
    rw [hc]
    simp only [Matrix.of_apply, hk, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    field_simp
  rw [e, re_ofReal_mul, re_sum]
  simp only [re_ofReal_mul]

end QED.FourLoop.Link

end
