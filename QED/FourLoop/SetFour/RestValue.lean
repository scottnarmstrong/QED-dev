/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkDense
public import QED.FourLoop.SetFour.RingValue
public import QED.ChainProof.SetDPauliValue
import QED.TotalProof.LblEuclidAssembly
import QED.TotalProof.LblPhotonForm
import QED.TotalProof.LeptonDLink
import QED.TotalProof.LeptonDScaling

/-!
# The value of the light-by-light diagrams with one renormalized photon

Suppose that the Pauli projection of the three-loop light-by-light tensor with three photon masses
is the integral of a kernel times three propagators. The same integral with the photon functions
`weightC` is then `ringFlavour`, up to the normalization (`ringFlavour_of_kernel`), and the sum over
the masses of the loop is `ringValue` (`ringValue_of_kernel`). The kernel may be given in any
coordinates: the Euclidean form `massEuclid_complex` and the given form agree for all photon masses,
and `photon_dense` applies to their difference.
-/

public section

open MeasureTheory Set Filter Real
open QED.ChainPilot QED.ChainPilot.KS
open QED.WickModel (Params)
open QED.OrderNine QED.Graded
open QED.TotalProof QED.TotalProof.Lbl
open QED.ChainProof.SetDPauli
open QED.TwoLoop.UnitVPLink (photonD)

namespace QED.FourLoop.Link

variable {X : Params} {D : Ct}

/-! ### Two kernels -/

/-- Two integrals that agree for three propagators with arbitrary masses agree for the photon
functions with one renormalized vacuum polarization. -/
theorem photon_dense_two {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ν : Measure Z}
    {κ : Measure W} [SFinite ν] [SFinite κ] {K : Z → ℂ} {s : Fin 3 → Z → ℂ} {L : W → ℂ}
    {t : Fin 3 → W → ℂ} (h : Physical X)
    (hK : AEStronglyMeasurable K ν) (hs : ∀ j, Measurable (s j))
    (hre : ∀ z j, -(X.mγ ^ 2 / 2) ≤ (s j z).re)
    (hi : Integrable (fun z => ‖K z‖ * ∏ j, (1 + ‖s j z‖)⁻¹) ν)
    (hL : AEStronglyMeasurable L κ) (ht : ∀ j, Measurable (t j))
    (hre' : ∀ z j, -(X.mγ ^ 2 / 2) ≤ (t j z).re)
    (hi' : Integrable (fun z => ‖L z‖ * ∏ j, (1 + ‖t j z‖)⁻¹) κ)
    (h0 : ∀ γ : Fin 3 → ℝ, (∀ j, X.mγ ≤ γ j) →
      ∫ z, K z * ∏ j, (s j z + (γ j : ℂ) ^ 2)⁻¹ ∂ν = ∫ z, L z * ∏ j, (t j z + (γ j : ℂ) ^ 2)⁻¹ ∂κ) :
    ∫ z, K z * weightC X D (s 0 z) (s 1 z) (s 2 z) ∂ν =
      ∫ z, L z * weightC X D (t 0 z) (t 1 z) (t 2 z) ∂κ := by
  have el : MeasurableEmbedding (Sum.inl : Z → Z ⊕ W) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.2 hs⟩
  have er : MeasurableEmbedding (Sum.inr : W → Z ⊕ W) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.2 hs⟩
  let F : Z ⊕ W → ℂ := Sum.elim K fun w => -L w
  let S (j : Fin 3) : Z ⊕ W → ℂ := Sum.elim (s j) (t j)
  have hF : AEStronglyMeasurable F (ν.map Sum.inl + κ.map Sum.inr) :=
    AEStronglyMeasurable.add_measure (el.aestronglyMeasurable_map_iff.2 hK)
      (er.aestronglyMeasurable_map_iff.2 hL.neg)
  have hS (j : Fin 3) : Measurable (S j) := (hs j).sumElim (ht j)
  have hR : ∀ z j, -(X.mγ ^ 2 / 2) ≤ (S j z).re := fun z j => by
    cases z
    exacts [hre _ j, hre' _ j]
  have split (f : Z ⊕ W → ℂ) (h1 : Integrable (fun z => f (.inl z)) ν)
      (h2 : Integrable (fun w => f (.inr w)) κ) :
      ∫ z, f z ∂(ν.map Sum.inl + κ.map Sum.inr) = ∫ z, f (.inl z) ∂ν + ∫ w, f (.inr w) ∂κ := by
    rw [integral_add_measure (el.integrable_map_iff.2 h1) (er.integrable_map_iff.2 h2),
      el.integral_map, er.integral_map]
  have hz := photon_dense (D := D) (ν := ν.map Sum.inl + κ.map Sum.inr) (K := F) (s := S) h hF hS hR
    (Integrable.add_measure (el.integrable_map_iff.2 hi)
      (er.integrable_map_iff.2 (by simpa only [Function.comp_def, F, S, Sum.elim_inr, norm_neg]
        using hi'))) fun γ hγ => by
      refine (split (fun z => F z * ∏ j, (S j z + (γ j : ℂ) ^ 2)⁻¹)
        (integrable_three hK hs hre hi fun j => Fit.pole h.hγ (hγ j)) ?_).trans ?_
      · simpa only [F, S, Sum.elim_inr, Pi.neg_apply] using
          integrable_three hL.neg ht hre' (by simpa only [Pi.neg_apply, norm_neg] using hi')
            fun j => Fit.pole h.hγ (hγ j)
      · simp only [F, S, Sum.elim_inl, Sum.elim_inr, neg_mul, integral_neg]
        rw [h0 γ hγ, add_neg_cancel]
  rw [split (fun z => F z * weightC X D (S 0 z) (S 1 z) (S 2 z))
    (integrable_weightC h hK hs hre hi) (by
      simpa only [F, S, Sum.elim_inr, Pi.neg_apply] using
        integrable_weightC (D := D) h hL.neg ht hre'
          (by simpa only [Pi.neg_apply, norm_neg] using hi'))] at hz
  simp only [F, S, Sum.elim_inl, Sum.elim_inr, neg_mul, integral_neg] at hz
  exact add_neg_eq_zero.mp hz

/-! ### The weight at Euclidean momenta -/

theorem photC_real (X : Params) (s : ℝ) : photC X 0 s = (photonD X.mγ X.Λ s : ℂ) := by
  simp only [photC, photonD, Complex.ofReal_zero, zero_mul, sub_zero]
  push_cast
  simp only [one_div]

theorem weightC_real (h : Physical X) (hd : lower X D) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : weightC X D a b c =
      ((X.e ^ 2 / (4 * π ^ 2) * Ring.ringWeight X a b c : ℝ) : ℂ) := by
  have g {s : ℝ} (hs : 0 ≤ s) :
      gainC X D 0 s = ((X.e ^ 2 / (4 * π ^ 2) * KS.dressed X X s : ℝ) : ℂ) := by
    simp only [gainC, photC_real, transC_zero h hd hs, onePol, KS.dressed, Complex.ofReal_zero,
      zero_mul, sub_zero]
    push_cast
    ring
  rw [weightC, g ha, g hb, g hc, photC_real, photC_real, photC_real, Ring.ringWeight]
  push_cast
  ring

/-- The weight decays like three propagators. -/
theorem weightC_decay (h : Physical X) : ∃ C, 0 ≤ C ∧ ∀ s : Fin 3 → ℂ,
    (∀ j, -(X.mγ ^ 2 / 2) ≤ (s j).re) → ‖weightC X D (s 0) (s 1) (s 2)‖ ≤
      C * ∏ j, (1 + ‖s j‖)⁻¹ := by
  choose C hC hb using fun i j => (fit_weightPart (ν := (0 : Measure Unit)) (D := D) h i j).decay
  refine ⟨∑ i, ∏ j, C i j, Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun j _ => hC i j,
    fun s hs => ?_⟩
  rw [weightC_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hb i j _ (hs j)

/-! ### The value -/

private abbrev Pair := (Fin 4 → ℝ) × (Fin 4 → ℝ)

/-- The squares of the three Euclidean photon momenta. -/
private noncomputable def trio (k : Pair) : Fin 3 → ℝ := ![sqE k.1, sqE (k.2 - k.1), sqE k.2]

private theorem trio_nonneg (k : Pair) (j : Fin 3) : 0 ≤ trio k j := by
  fin_cases j <;> exact sqE_nonneg _

private theorem measurable_trio (j : Fin 3) : Measurable fun k => trio k j := by
  fin_cases j <;> · simp [trio, sqE]; fun_prop

/-- Propagators in units of `M`. -/
private theorem poles_scale {M : ℝ} (hM : 0 < M) (γ : Fin 3 → ℝ) (k : Pair) :
    poles (M⁻¹ • γ) (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) =
      M ^ 6 * ∏ j, (M ^ 2 * trio k j + γ j ^ 2)⁻¹ := by
  have e (s g : ℝ) : s + (M⁻¹ * g) ^ 2 = (M ^ 2)⁻¹ * (M ^ 2 * s + g ^ 2) := by
    have := hM.ne'
    field_simp
  simp only [poles, Fin.prod_univ_three, trio, Pi.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_div, mul_inv, inv_inv]
  ring

/-- The light-by-light tensor with a loop of mass `M`, in units of `M`. -/
theorem tensor_ratio {m M : ℝ} (hm : m ≠ 0) (hM : 0 < M) (γ : Fin 3 → ℝ) :
    covariantPauliValue 1 m (sdPhysicalSoftTensor 1 m M γ) =
      covariantPauliValue 1 (m / M) (sdPhysicalSoftTensor 1 (m / M) 1 (M⁻¹ • γ)) := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have h := LeptonD.physicalSoftTensor_scale hM (m / M) 1 (M⁻¹ • γ)
  rw [mul_div_cancel₀ _ hM.ne', mul_one, smul_inv_smul₀ hM.ne'] at h
  have h2 := LeptonD.covariantPauliValue_scale hM.ne' (div_ne_zero hm hM.ne')
    ((M : ℂ)⁻¹ • sdPhysicalSoftTensor 1 (m / M) 1 (M⁻¹ • γ))
  rw [mul_div_cancel₀ _ hM.ne'] at h2
  rw [h, h2, LeptonD.covariantPauliValue_smul, mul_inv_cancel_left₀ hMC]

/-- **The value with one renormalized photon.** If the Pauli projection of the light-by-light tensor
with the photon masses `γ` is the integral of the kernel `K` times three propagators, for all masses
`γ j ≥ X.mγ`, then the integral of `K` with the photon functions `weightC` is `ringFlavour`. -/
theorem ringFlavour_of_kernel {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {K : Z → ℂ} {s : Fin 3 → Z → ℂ} {M : ℝ} (h : Physical X) (hd : lower X D) (hM : 0 < M)
    (hK : AEStronglyMeasurable K ν) (hs : ∀ j, Measurable (s j))
    (hre : ∀ z j, -(X.mγ ^ 2 / 2) ≤ (s j z).re)
    (hi : Integrable (fun z => ‖K z‖ * ∏ j, (1 + ‖s j z‖)⁻¹) ν)
    (hv : ∀ γ : Fin 3 → ℝ, (∀ j, X.mγ ≤ γ j) →
      covariantPauliValue 1 X.m (sdPhysicalSoftTensor 1 X.m M γ) =
        ∫ z, K z * ∏ j, (s j z + (γ j : ℂ) ^ 2)⁻¹ ∂ν) :
    64 * π ^ 6 * (∫ z, K z * weightC X D (s 0 z) (s 1 z) (s 2 z) ∂ν).re =
      X.e ^ 2 / (4 * π ^ 2) * Ring.ringFlavour X M := by
  have hmM : 0 < X.m / M := div_pos h.hm hM
  have hpi := Real.pi_pos
  set c : ℝ := -(1 / (64 * π ^ 6 * (3072 * π ^ 4 * (X.m / M)))) with hc
  -- the Euclidean kernel
  let L (k : Pair) : ℂ := ((c * M ^ 6 : ℝ) : ℂ) * euclidContraction (X.m / M) k.1 k.2
  let t (j : Fin 3) (k : Pair) : ℂ := ((M ^ 2 * trio k j : ℝ) : ℂ)
  have ht (j : Fin 3) : Measurable (t j) :=
    Complex.measurable_ofReal.comp ((measurable_trio j).const_mul _)
  have htn (k : Pair) (j : Fin 3) : 0 ≤ M ^ 2 * trio k j :=
    mul_nonneg (sq_nonneg _) (trio_nonneg k j)
  have hre' : ∀ k j, -(X.mγ ^ 2 / 2) ≤ (t j k).re := fun k j => by
    rw [Complex.ofReal_re]
    exact (neg_nonpos.2 (by positivity)).trans (htn k j)
  have form {γ : Fin 3 → ℝ} (hγ : ∀ j, 0 < γ j) := massEuclid_complex hmM (γ := M⁻¹ • γ)
    fun j => by have := hγ j; simp only [Pi.smul_apply, smul_eq_mul]; positivity
  have pt (γ : Fin 3 → ℝ) (k : Pair) : L k * ∏ j, (t j k + (γ j : ℂ) ^ 2)⁻¹ =
      (c : ℂ) * ((poles (M⁻¹ • γ) (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) : ℂ) *
        euclidContraction (X.m / M) k.1 k.2) := by
    rw [poles_scale hM]
    simp only [L, t]
    push_cast
    ring
  have i1 := ((form (γ := fun _ => 1) fun _ => one_pos).1).const_mul (c : ℂ)
  simp only [← pt] at i1
  have hL : AEStronglyMeasurable L := by
    have hm : Measurable fun k : Pair => ∏ j, (t j k + ((1 : ℝ) : ℂ) ^ 2) :=
      Finset.measurable_prod _ fun j _ => (ht j).add_const _
    refine (i1.1.mul hm.aestronglyMeasurable).congr (Eventually.of_forall fun k => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ => ?_, mul_one]
    refine inv_mul_cancel₀ ?_
    have := htn k j
    simp only [t]
    norm_cast
    positivity
  have hi' : Integrable fun k => ‖L k‖ * ∏ j, (1 + ‖t j k‖)⁻¹ := by
    refine i1.norm.congr (Eventually.of_forall fun k => ?_)
    beta_reduce
    rw [norm_mul, norm_prod]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    have := htn k j
    simp only [t]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg this, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_pow,
      add_comm]
  have two := photon_dense_two (D := D) h hK hs hre hi hL ht hre' hi' fun γ hγ => by
    rw [← hv γ hγ, tensor_ratio h.hm.ne' hM, (form fun j => h.hγ.trans_le (hγ j)).2,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun k => (pt γ k).symm)
  -- the photon function in units of `M`
  let G (s₀ s₁ s₂ : ℝ) : ℝ := M ^ 6 * Ring.ringWeight X (M ^ 2 * s₀) (M ^ 2 * s₁) (M ^ 2 * s₂)
  have hw (k : Pair) : L k * weightC X D (t 0 k) (t 1 k) (t 2 k) =
      ((c * (X.e ^ 2 / (4 * π ^ 2)) * G (sqE k.1) (sqE (k.2 - k.1)) (sqE k.2) : ℝ) : ℂ) *
        euclidContraction (X.m / M) k.1 k.2 := by
    simp only [t, weightC_real h hd (htn k 0) (htn k 1) (htn k 2)]
    simp only [L, G, trio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  have hre2 : (∫ k, L k * weightC X D (t 0 k) (t 1 k) (t 2 k)).re =
      c * (X.e ^ 2 / (4 * π ^ 2)) * ∫ k, euclidWith G (X.m / M) k := by
    have hr : ∫ k, (L k * weightC X D (t 0 k) (t 1 k) (t 2 k)).re = _ :=
      integral_re (integrable_weightC (D := D) h hL ht hre' hi')
    rw [← integral_const_mul]
    refine hr.symm.trans (integral_congr_ae (Eventually.of_forall fun k => ?_))
    beta_reduce
    rw [hw, Complex.re_ofReal_mul, mul_assoc]
    rfl
  -- the photon function is symmetric and dominated by propagators
  obtain ⟨C, hC, hb⟩ := weightC_decay (D := D) h
  have he : 0 < X.e ^ 2 / (4 * π ^ 2) := by have := h.he; positivity
  have hG : -(1 / (3072 * π ^ 4 * (X.m / M))) * ∫ k, euclidWith G (X.m / M) k =
      Ring.ringFlavour X M := by
    refine euclid_eq_lblWith (γ := M⁻¹ • fun _ => 1) (C := (X.e ^ 2 / (4 * π ^ 2))⁻¹ * C) hmM
      (fun j => by simpa using hM) ?_ ?_ ?_
    · have m1 : Measurable (photonD X.mγ X.Λ) := by unfold photonD; fun_prop
      have m2 : Measurable (KS.dressed X X) := by
        unfold KS.dressed KS.bubble
        exact ((QED.Chain.ChainB.measurable_jSum _ _).comp (by fun_prop)).mul
          (measurable_id.mul m1)
      have a0 : Measurable fun s : ℝ × ℝ × ℝ => M ^ 2 * s.1 := by fun_prop
      have a1 : Measurable fun s : ℝ × ℝ × ℝ => M ^ 2 * s.2.1 := by fun_prop
      have a2 : Measurable fun s : ℝ × ℝ × ℝ => M ^ 2 * s.2.2 := by fun_prop
      exact ((((m1.comp a0).mul (m1.comp a1)).mul (m1.comp a2)).mul
        (((m2.comp a0).add (m2.comp a1)).add (m2.comp a2))).const_mul _
    · intro a b c
      simp only [G, Ring.ringWeight]
      ring
    · intro s₀ s₁ s₂ h0 h1 h2
      have k0 : 0 ≤ M ^ 2 * s₀ := by positivity
      have k1 : 0 ≤ M ^ 2 * s₁ := by positivity
      have k2 : 0 ≤ M ^ 2 * s₂ := by positivity
      have hb1 := hb ![((M ^ 2 * s₀ : ℝ) : ℂ), ((M ^ 2 * s₁ : ℝ) : ℂ), ((M ^ 2 * s₂ : ℝ) : ℂ)]
        fun j => by
          have : -(X.mγ ^ 2 / 2) ≤ 0 := neg_nonpos.2 (by positivity)
          fin_cases j
          exacts [this.trans k0, this.trans k1, this.trans k2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.prod_univ_three, weightC_real h hd k0 k1 k2, Complex.norm_real,
        Real.norm_of_nonneg k0, Real.norm_of_nonneg k1, Real.norm_of_nonneg k2, norm_mul,
        Real.norm_of_nonneg he.le, Real.norm_eq_abs] at hb1
      have e (s : ℝ) : s + (M⁻¹ * 1) ^ 2 = (M ^ 2)⁻¹ * (1 + M ^ 2 * s) := by
        have := hM.ne'
        field_simp
        ring
      have hp : poles (M⁻¹ • fun _ => 1) s₀ s₁ s₂ =
          M ^ 6 * ((1 + M ^ 2 * s₀)⁻¹ * (1 + M ^ 2 * s₁)⁻¹ * (1 + M ^ 2 * s₂)⁻¹) := by
        simp only [poles, Pi.smul_apply, smul_eq_mul, e, one_div, mul_inv, inv_inv]
        ring
      simp only [G]
      rw [hp, abs_mul, abs_of_pos (by positivity : 0 < M ^ 6)]
      calc _ = M ^ 6 * ((X.e ^ 2 / (4 * π ^ 2))⁻¹ * (X.e ^ 2 / (4 * π ^ 2) *
            |Ring.ringWeight X (M ^ 2 * s₀) (M ^ 2 * s₁) (M ^ 2 * s₂)|)) := by
            rw [inv_mul_cancel_left₀ he.ne']
        _ ≤ M ^ 6 * ((X.e ^ 2 / (4 * π ^ 2))⁻¹ * (C * ((1 + M ^ 2 * s₀)⁻¹ *
            (1 + M ^ 2 * s₁)⁻¹ * (1 + M ^ 2 * s₂)⁻¹))) := by gcongr
        _ = _ := by ring
  rw [two, hre2, ← hG, hc]
  have := hmM.ne'
  field_simp

/-- **The value with the Pauli–Villars sum over the mass of the light-by-light loop**, in the
normalization of the eighth-order coefficient. The kernel `K f` belongs to the loop with the mass
`X.mass f`, and the charge factor of the light-by-light tensor is `X.e ^ 6`. -/
theorem ringValue_of_kernel {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {K : Fin 3 → Z → ℂ} {s : Fin 3 → Z → ℂ} (h : Physical X) (hd : lower X D)
    (hK : ∀ f, AEStronglyMeasurable (K f) ν) (hs : ∀ j, Measurable (s j))
    (hre : ∀ z j, -(X.mγ ^ 2 / 2) ≤ (s j z).re)
    (hi : ∀ f, Integrable (fun z => ‖K f z‖ * ∏ j, (1 + ‖s j z‖)⁻¹) ν)
    (hv : ∀ f, ∀ γ : Fin 3 → ℝ, (∀ j, X.mγ ≤ γ j) →
      covariantPauliValue 1 X.m (sdPhysicalSoftTensor 1 X.m (X.mass f) γ) =
        ∫ z, K f z * ∏ j, (s j z + (γ j : ℂ) ^ 2)⁻¹ ∂ν) :
    256 * π ^ 8 / X.e ^ 8 * (X.e ^ 6 * ∑ f, X.loopCoeff f *
      (∫ z, K f z * weightC X D (s 0 z) (s 1 z) (s 2 z) ∂ν).re) = Ring.ringValue X := by
  have hM : ∀ f, 0 < X.mass f := by
    intro f
    fin_cases f
    exacts [h.hm, h.hm.trans h.h₁, h.hm.trans h.h₂]
  have hf (f : Fin 3) := ringFlavour_of_kernel h hd (hM f) (hK f) hs hre (hi f) (hv f)
  have he := h.he
  have hp := Real.pi_ne_zero
  have e (f : Fin 3) : (∫ z, K f z * weightC X D (s 0 z) (s 1 z) (s 2 z) ∂ν).re =
      X.e ^ 2 / (256 * π ^ 8) * Ring.ringFlavour X (X.mass f) := by
    have := hf f
    field_simp at this ⊢
    linear_combination this
  have e2 : Ring.ringValue X = ∑ f, X.loopCoeff f * Ring.ringFlavour X (X.mass f) := by
    simp only [Fin.sum_univ_three, Params.loopCoeff, Params.mass, Ring.ringValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  simp only [e, mul_left_comm _ (X.e ^ 2 / (256 * π ^ 8)), ← Finset.mul_sum]
  rw [e2]
  field_simp

end QED.FourLoop.Link

end
