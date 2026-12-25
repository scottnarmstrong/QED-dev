/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonCElectron
public import QED.TotalProof.LeptonCWeights

/-!
# Set (c) with heavy leptons: the value and its regulator limit

* `kDisp_eq_setCHeavy`: the dispersion integral of a bubble of mass `M ≥ m` is the set (c) term
  of a heavy lepton, `K(M²/m²) = setCHeavy (m/M)`;
* `kDisp_decouple_mass`: the regulator pair of a lepton of any mass `≥ m` decouples;
* `aC`: the fixed-regulator value of the vertex with `n` heavy leptons, the combination of the
  electron values `setCPauliValue P₀ (bC P₀)` over the blocks of `LeptonCWeights`;
* **`regLimitPV_aC`**: `aC → a1SixSetC + ∑ ℓ, setCHeavy (m/m_ℓ)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open QED.WickModel (Params)
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCPauli (setCPauliValue)
open QED.TotalProof.LeptonLink (regFlavors RegLimitPV)

namespace QED.TotalProof.LeptonC

/-! ### The dispersion integral of a heavy bubble -/

theorem kappaFour_eq (x : ℝ) : ThreeLoop.kappaFour x = setCKappa x := by
  unfold ThreeLoop.kappaFour setCKappa ThreeLoop.fFour setCF4 setCR1 setCR2 setCR3 setCR4 setCR5
    Polylog.Li
  rfl

theorem setCHeavy_integrand (y x : ℝ) :
    (ThreeLoop.kappaFour x - 2 * (1 - x) * ThreeLoop.piHatTwo (x ^ 2 / (1 - x))) *
        ThreeLoop.piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) =
      setCLambda x * piHat (y ^ 2 * setCKQ x) := by
  rw [kappaFour_eq]
  rfl

/-- **The dispersion integral of a bubble of mass `M ≥ m` is `setCHeavy (m/M)`.** -/
theorem kDisp_eq_setCHeavy {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    kDisp (M ^ 2 / m ^ 2) = setCHeavy (m / M) := by
  have hM0 : 0 < M := hm.trans_le hM
  have hs : 1 ≤ M ^ 2 / m ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hm.le hM 2
  rw [kDisp_eq hs, setCHeavy, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [setCHeavy_integrand]
  congr 2
  field_simp

/-- **A regulator pair decouples** from a lepton of any mass `m₁ ≥ m`. -/
theorem kDisp_decouple_mass {m m₁ : ℝ} (hm : 0 < m) (hm₁ : m ≤ m₁) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, R < M₁ → R < M₂ → 1 + c₁ + c₂ = 0 →
      m₁ ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      |c₁ * kDisp (M₁ ^ 2 / m ^ 2) + c₂ * kDisp (M₂ ^ 2 / m ^ 2)| < η := by
  have h0 : 0 < m₁ := hm.trans_le hm₁
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_order.1 tendsto_kTail).2 _ (half_pos hη))
  refine ⟨max m₁ (m * max R 1), fun M₁ M₂ c₁ c₂ h₁ h₂ hc hc' => ?_⟩
  have hbig : ∀ M, max m₁ (m * max R 1) < M → m₁ < M ∧ 1 ≤ M ^ 2 / m ^ 2 ∧
      kTail (M ^ 2 / m ^ 2) < η / 2 := fun M hM => by
    have a := (le_max_left _ _).trans_lt hM
    have b := (le_max_right _ _).trans_lt hM
    have b' : max R 1 < M / m := by rw [lt_div_iff₀ hm]; linarith
    have b1 : 1 ≤ M / m := (le_max_right _ _).trans b'.le
    have b2 : max R 1 ≤ M ^ 2 / m ^ 2 := by
      rw [← div_pow]
      nlinarith
    exact ⟨a, (le_max_right _ _).trans b2, hR _ ((le_max_left _ _).trans b2)⟩
  obtain ⟨a₁, hs₁, t₁⟩ := hbig M₁ h₁
  obtain ⟨a₂, hs₂, t₂⟩ := hbig M₂ h₂
  have i₁ := integrableOn_lambda_piHat hs₁
  have i₂ := integrableOn_lambda_piHat hs₂
  have j₁ := integrableOn_abs_lambda_piHat hs₁
  have j₂ := integrableOn_abs_lambda_piHat hs₂
  refine lt_of_le_of_lt ?_ ((add_lt_add t₁ t₂).trans_eq (add_halves η))
  rw [kDisp_eq hs₁, kDisp_eq hs₂, kTail, kTail, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i₁.const_mul _) (i₂.const_mul _), ← integral_add j₁ j₂, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (j₁.add j₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hQ := setCKQ_nonneg ⟨hx.1.le, hx.2.le⟩
  have hsc : ∀ M : ℝ, 0 < M → setCKQ x / (M ^ 2 / m ^ 2) =
      setCKQ x * (m ^ 2 / m₁ ^ 2) / (M ^ 2 / m₁ ^ 2) := fun M hM => by
    field_simp
  have hone : ∀ M : ℝ, m₁ < M → 1 ≤ M ^ 2 / m₁ ^ 2 := fun M hM => by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ h0.le hM.le 2
  have hpv : 1 + c₁ * (M₁ ^ 2 / m₁ ^ 2) + c₂ * (M₂ ^ 2 / m₁ ^ 2) = 0 := by
    have : m₁ ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination hc'
  have key := abs_pvComb_piHat (Q := setCKQ x * (m ^ 2 / m₁ ^ 2)) (by positivity)
    (hone M₁ a₁) (hone M₂ a₂) hc hpv
  rw [← hsc M₁ (h0.trans a₁), ← hsc M₂ (h0.trans a₂)] at key
  have e : c₁ * (setCLambda x * piHat (setCKQ x / (M₁ ^ 2 / m ^ 2))) +
      c₂ * (setCLambda x * piHat (setCKQ x / (M₂ ^ 2 / m ^ 2))) =
      setCLambda x * (c₁ * piHat (setCKQ x / (M₁ ^ 2 / m ^ 2)) +
        c₂ * piHat (setCKQ x / (M₂ ^ 2 / m ^ 2))) := by ring
  rw [e, Real.norm_eq_abs, abs_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left key (abs_nonneg _)

/-! ### The coefficients of a regulator pair -/

/-- The first loop coefficient fixed by the Pauli–Villars conditions. -/
noncomputable def pvc₁ (m M₁ M₂ : ℝ) : ℝ := (M₂ ^ 2 - m ^ 2) / (M₁ ^ 2 - M₂ ^ 2)

/-- The second loop coefficient fixed by the Pauli–Villars conditions. -/
noncomputable def pvc₂ (m M₁ M₂ : ℝ) : ℝ := (m ^ 2 - M₁ ^ 2) / (M₁ ^ 2 - M₂ ^ 2)

theorem sq_sub_ne {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h : M₁ ≠ M₂) :
    M₁ ^ 2 - M₂ ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (by positivity) (sub_ne_zero.2 h)

theorem pvc_conditions (m : ℝ) {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h : M₁ ≠ M₂) :
    1 + pvc₁ m M₁ M₂ + pvc₂ m M₁ M₂ = 0 ∧
      m ^ 2 + pvc₁ m M₁ M₂ * M₁ ^ 2 + pvc₂ m M₁ M₂ * M₂ ^ 2 = 0 := by
  have := sq_sub_ne h₁ h₂ h
  unfold pvc₁ pvc₂
  constructor <;> field_simp <;> ring

theorem eq_pvc {m M₁ M₂ c₁ c₂ : ℝ} (hm : 0 < m) (h₁ : m < M₁) (h₂ : m < M₂)
    (hc : 1 + c₁ + c₂ = 0) (hc' : m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) :
    c₁ = pvc₁ m M₁ M₂ ∧ c₂ = pvc₂ m M₁ M₂ := by
  have := sq_sub_ne (hm.trans h₁) (hm.trans h₂) (ChainProof.RegLink.ne_of_pv hm h₁ hc hc')
  unfold pvc₁ pvc₂
  constructor <;> rw [eq_div_iff this]
  · linear_combination hc' - M₂ ^ 2 * hc
  · linear_combination M₁ ^ 2 * hc - hc'

/-- **The bubble of one lepton with its regulator pair**, towards `K(m₁²/m²)`. -/
theorem regLimitPV_block {m m₁ : ℝ} (hm : 0 < m) (hm₁ : m ≤ m₁) :
    ChainProof.RegLink.RegLimitPV (kDisp (m₁ ^ 2 / m ^ 2)) fun _ _ M₁ M₂ =>
      kDisp (m₁ ^ 2 / m ^ 2) + pvc₁ m₁ M₁ M₂ * kDisp (M₁ ^ 2 / m ^ 2) +
        pvc₂ m₁ M₁ M₂ * kDisp (M₂ ^ 2 / m ^ 2) := by
  intro η hη
  obtain ⟨R, hR⟩ := kDisp_decouple_mass hm hm₁ hη
  refine ⟨max R 0, fun M₁ M₂ h₁ h₂ hne => ⟨1, one_pos, 0, fun _ _ _ _ _ => ?_⟩⟩
  obtain ⟨hc, hc'⟩ := pvc_conditions m₁ ((le_max_right _ _).trans_lt h₁)
    ((le_max_right _ _).trans_lt h₂) hne
  have h := hR M₁ M₂ _ _ ((le_max_left _ _).trans_lt h₁) ((le_max_left _ _).trans_lt h₂) hc hc'
  simpa only [add_assoc, add_sub_cancel_left] using h

/-! ### The fixed-regulator value -/

variable {n : ℕ}

/-- The flavours with the loop coefficients fixed by the masses. The photon masses are not read. -/
noncomputable abbrev flC (P₀ : Params) (mH : Fin n → ℝ) (M₁ M₂ : ℝ) (MH₁ MH₂ : Fin n → ℝ) :
    Lepton.Flavors (Fl n) :=
  regFlavors P₀ mH M₁ M₂ (pvc₁ P₀.m M₁ M₂) (pvc₂ P₀.m M₁ M₂) 0 0 MH₁ MH₂
    (fun ℓ => pvc₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ)) (fun ℓ => pvc₂ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ))

/-- **The fixed-regulator value of set (c) with `n` heavy leptons.** -/
noncomputable def aC (P₀ : Params) (mH : Fin n → ℝ) :
    ℝ → ℝ → ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
  fun mγ Λ M₁ M₂ MH₁ MH₂ => ∑ g ∈ others n, wt (flC P₀ mH M₁ M₂ MH₁ MH₂) P₀.m g *
    setCPauliValue P₀ (bC P₀) mγ Λ ((flC P₀ mH M₁ M₂ MH₁ MH₂).mass g)
      (auxX (flC P₀ mH M₁ M₂ MH₁ MH₂))

/-- The limit `(m_γ, Λ) → (0⁺, ∞)` of the electron value at fixed regulator fermions. -/
theorem tendsto_setCPauliValue {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {M₁ M₂ c₁ c₂ : ℝ} (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂) (hc : 1 + c₁ + c₂ = 0)
    (hc' : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) :
    Tendsto (fun r : ℝ × ℝ => setCPauliValue P₀ (bC P₀) r.1 r.2 M₁ M₂) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (kDispPV P₀.m M₁ M₂ c₁ c₂)) := by
  have h : Tendsto (fun r : ℝ × ℝ => bC P₀ r.1 r.2 M₁ M₂) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (P₀.e ^ 6 * kDispPV P₀.m M₁ M₂ c₁ c₂ / (64 * π ^ 6))) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨δ, hδ, Λ₀, hΛ₀⟩ := setCRegFixLim_electron he hm M₁ M₂ c₁ c₂ hM₁ hM₂ hc hc' η hη
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hδ) (Ioi_mem_atTop Λ₀)] with r hr
    exact hΛ₀ r.1 r.2 hr.1.1 hr.1.2 hr.2
  have h2 := (h.const_mul (64 * π ^ 6)).div_const (P₀.e ^ 6)
  have e : 64 * π ^ 6 * (P₀.e ^ 6 * kDispPV P₀.m M₁ M₂ c₁ c₂ / (64 * π ^ 6)) / P₀.e ^ 6 =
      kDispPV P₀.m M₁ M₂ c₁ c₂ := by
    field_simp
  rwa [e] at h2

/-- The flavour sum of the dispersion integrals is the sum over the leptons of their blocks. -/
theorem tendsto_aC {P₀ : Params} {mH : Fin n → ℝ} (he : P₀.e ≠ 0) {M₁ M₂ : ℝ}
    {MH₁ MH₂ : Fin n → ℝ} (hB : BlockAdm P₀ mH M₁ M₂ (pvc₁ P₀.m M₁ M₂) (pvc₂ P₀.m M₁ M₂) MH₁ MH₂
      (fun ℓ => pvc₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ)) (fun ℓ => pvc₂ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ))) :
    Tendsto (fun r : ℝ × ℝ => aC P₀ mH r.1 r.2 M₁ M₂ MH₁ MH₂) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (kDisp (P₀.m ^ 2 / P₀.m ^ 2) + pvc₁ P₀.m M₁ M₂ * kDisp (M₁ ^ 2 / P₀.m ^ 2) +
          pvc₂ P₀.m M₁ M₂ * kDisp (M₂ ^ 2 / P₀.m ^ 2) +
        ∑ ℓ, (kDisp (mH ℓ ^ 2 / P₀.m ^ 2) +
          pvc₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ) * kDisp (MH₁ ℓ ^ 2 / P₀.m ^ 2) +
          pvc₂ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ) * kDisp (MH₂ ℓ ^ 2 / P₀.m ^ 2)))) := by
  have h := tendsto_finsetSum (others n) fun g hg =>
    (tendsto_setCPauliValue he hB.hm (hB.lt_mass 0 0 hg) (hB.lt_X 0 0) (BlockAdm.pv₁ 0 0 g)
      (hB.pv₂ 0 0 g)).const_mul (wt (flC P₀ mH M₁ M₂ MH₁ MH₂) P₀.m g)
  have hs := hB.sum_wt_smul 0 0 fun M => kDisp (M ^ 2 / P₀.m ^ 2)
  have h1 : (P₀.m ^ 2 / P₀.m ^ 2 : ℝ) = 1 := div_self (pow_ne_zero 2 hB.hm.ne')
  refine (h.congr fun _ => rfl).trans_eq (congrArg 𝓝 (Eq.symm (Eq.trans ?_
    (hs.symm.trans (Finset.sum_congr rfl fun g _ => ?_)))))
  · rw [GradedProof.RPi4.sum_leptonFlavors_univ]
    simp [Fin.sum_univ_three, Lepton.leptonFlavors, Params.mass, Params.loopCoeff]
  · rw [smul_eq_mul, Fintype.sum_sum_type]
    simp [Fin.sum_univ_three, Lepton.leptonFlavors, Params.mass, Params.loopCoeff, kDispPV, h1]

/-- **The regulator limit of the value.** -/
theorem regLimitPV_aC {P₀ : Params} {mH : Fin n → ℝ} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    RegLimitPV (ThreeLoop.a1SixSetC + ∑ ℓ, setCHeavy (P₀.m / mH ℓ)) (aC P₀ mH) := by
  have hE := (RegLimitPV.of_electron (n := n) (regLimitPV_block hm le_rfl)).add
    (RegLimitPV.sum_heavy fun ℓ => regLimitPV_block hm (hmH ℓ).le)
  have h1 : kDisp (P₀.m ^ 2 / P₀.m ^ 2) = ThreeLoop.a1SixSetC := by
    rw [div_self (pow_ne_zero 2 hm.ne'), kDisp_one]
    exact setCKDisp_eq_aSetC_proved
  rw [h1, Finset.sum_congr rfl fun ℓ _ => kDisp_eq_setCHeavy hm (hmH ℓ).le] at hE
  intro η hη
  obtain ⟨R, hR⟩ := hE (η / 2) (half_pos hη)
  refine ⟨max R (P₀.m + ∑ ℓ, |mH ℓ|), fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne => ?_⟩
  have hsum : 0 ≤ ∑ ℓ, |mH ℓ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbe : ∀ M, max R (P₀.m + ∑ ℓ, |mH ℓ|) < M → P₀.m < M := fun M hM => by
    have := (le_max_right _ _).trans_lt hM
    linarith
  have hbh : ∀ M, max R (P₀.m + ∑ ℓ, |mH ℓ|) < M → ∀ ℓ, mH ℓ < M := fun M hM ℓ => by
    have := (le_max_right _ _).trans_lt hM
    have h2 := (le_abs_self (mH ℓ)).trans (Finset.single_le_sum (f := fun j => |mH j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ℓ))
    linarith
  have hpv := pvc_conditions P₀.m (hm.trans (hbe _ h₁)) (hm.trans (hbe _ h₂)) hne
  have hpvH := fun ℓ => pvc_conditions (mH ℓ) (hm.trans (hbe _ (hH₁ ℓ)))
    (hm.trans (hbe _ (hH₂ ℓ))) (hHne ℓ)
  have hT := tendsto_aC (mH := mH) he ⟨hm, hmH, hbe _ h₁, hbe _ h₂, hpv.1, hpv.2,
    fun ℓ => hbh _ (hH₁ ℓ) ℓ, fun ℓ => hbh _ (hH₂ ℓ) ℓ, fun ℓ => (hpvH ℓ).1, fun ℓ => (hpvH ℓ).2⟩
  rw [h1] at hT
  obtain ⟨⟨δ, Λ₀⟩, ⟨hδ, _⟩, hrect⟩ :=
    ((nhdsGT_basis (0 : ℝ)).prod atTop_basis_Ioi).eventually_iff.1
      (Metric.tendsto_nhds.1 hT (η / 2) (half_pos hη))
  obtain ⟨δ', hδ', Λ₁, hd⟩ := hR M₁ M₂ ((le_max_left _ _).trans_lt h₁)
    ((le_max_left _ _).trans_lt h₂) hne MH₁ MH₂ (fun ℓ => (le_max_left _ _).trans_lt (hH₁ ℓ))
    (fun ℓ => (le_max_left _ _).trans_lt (hH₂ ℓ)) hHne
  refine ⟨min δ δ', lt_min hδ hδ', max Λ₀ Λ₁, fun mγ Λ h0 hdl hL => ?_⟩
  have a := hrect (x := (mγ, Λ)) ⟨⟨h0, hdl.trans_le (min_le_left _ _)⟩,
    (le_max_left _ _).trans_lt hL⟩
  have b := hd mγ Λ h0 (hdl.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hL)
  rw [Real.dist_eq] at a
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add a b).trans_eq (add_halves η))

end QED.TotalProof.LeptonC

end
