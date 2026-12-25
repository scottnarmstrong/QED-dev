/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Chain.ChainBLimit
public import QED.Chain.HeavyLepton
public import QED.TotalProof.LeptonLink
public import QED.TotalProof.LeptonBLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set (b) with `n` heavy leptons: the value and its regulator limit

The combination of electron values of the fixed link is the integral over the photon variable of
the square of the sum of all regulated bubbles (`combValue_eq`). Each block (the electron, or one
heavy lepton) is one regulated bubble `jSum N₁ N₂ (y² s)`, `y` the ratio of the electron mass to
the lepton mass, so the value is a double sum of two-block integrals `bbT`, whose limits are the
`setBPair` (`regLimitPVTwo_bbT`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real
open QED.WickModel (Params)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Lepton.Proof.HM (hMass hCoeff)
open QED.ChainProof (chainFlavors ChainAdmissible chainRegMass)
open QED.Chain.ChainB QED.Chain.HeavyVP QED.TwoLoop.UnitVPLink
open QED.TotalProof.LeptonLink (RegLimitPVTwo)

namespace QED.TotalProof.LeptonB

variable {n : ℕ}

/-! ### The value as a quadratic form -/

/-- The two-bubble integral of the loop masses `M, M'`, in units of the electron mass `m`. -/
noncomputable def pairP (m mγ Λ M M' : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, pairIntegrand (M / m) (M' / m) (mγ / m) (Λ / m) x

theorem loopBil_pairP {F : Type} [Fintype F] (Φ : Flavors F) {m mγ Λ : ℝ} (hm : 0 < m)
    (hmγ : 0 < mγ) (hmΛ : mγ ≤ Λ) (hmass : ∀ f, Φ.mass f ≠ 0) :
    loopBil Φ (pairP m mγ Λ) = ∫ x in (0 : ℝ)..1, x ^ 2 * (photonVar x ^ 2 *
      photonD (mγ / m) (Λ / m) (photonVar x) ^ 3 *
        (∑ f, Φ.coeff f * specJ (Φ.mass f / m) (photonVar x)) ^ 2) := by
  have hi : ∀ f g, IntervalIntegrable (fun x => Φ.coeff f * Φ.coeff g *
      pairIntegrand (Φ.mass f / m) (Φ.mass g / m) (mγ / m) (Λ / m) x) volume 0 1 := fun f g =>
    (intervalIntegrable_chainPair (div_ne_zero (hmass f) hm.ne') (div_ne_zero (hmass g) hm.ne')
      (div_pos hmγ hm) (div_le_div_of_nonneg_right hmΛ hm.le)).const_mul _
  have e : loopBil Φ (pairP m mγ Λ) = ∫ x in (0 : ℝ)..1, ∑ f, ∑ g, Φ.coeff f * Φ.coeff g *
      pairIntegrand (Φ.mass f / m) (Φ.mass g / m) (mγ / m) (Λ / m) x := by
    have hs : ∀ f, IntervalIntegrable (fun x => ∑ g, Φ.coeff f * Φ.coeff g *
        pairIntegrand (Φ.mass f / m) (Φ.mass g / m) (mγ / m) (Λ / m) x) volume 0 1 := fun f => by
      have h := IntervalIntegrable.sum Finset.univ fun g _ => hi f g
      simpa only [Finset.sum_fn] using h
    rw [intervalIntegral.integral_finsetSum fun f _ => hs f]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [intervalIntegral.integral_finsetSum fun g _ => hi f g]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [intervalIntegral.integral_const_mul, smul_eq_mul]
    rfl
  rw [e]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sq (∑ f, _), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  unfold pairIntegrand
  ring

theorem chainRegMass_eq_loopBil {Q : Params} (hA : ChainAdmissible Q) :
    chainRegMass Q.m Q.mγ Q.Λ Q.M₁ Q.M₂ =
      loopBil (chainFlavors Q) (pairP Q.m Q.mγ Q.Λ) := by
  have hmass : ∀ f, (chainFlavors Q).mass f ≠ 0 := fun f =>
    QED.ChainProof.HCValue.mass_ne_zero_of_admissible hA f
  rw [loopBil_pairP _ hA.hm hA.hmγ hA.hmγΛ.le hmass]
  unfold chainRegMass chainReg
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h : ∑ f, (chainFlavors Q).coeff f * specJ ((chainFlavors Q).mass f / Q.m) (photonVar x) =
      jSum (Q.M₁ / Q.m) (Q.M₂ / Q.m) (photonVar x) := by
    rw [← QED.ChainProof.HCValue.sum_specJ_mul_sq hA]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [QED.ChainProof.HCValue.specJ_mul_sq hA.hm.ne']
    rfl
  simp only [h]

/-- The combination of the electron values is the quadratic form of the multi-lepton loop
measure. -/
theorem combValue_eq {B : Params} {H : Fin n → HeavyLepton} (hB : Base B H) :
    combValue B H = loopBil (leptonFlavors B H) (pairP B.m B.mγ B.Λ) := by
  rw [sum_loopBil hB]
  unfold combValue
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hm, -, hmγ, hΛ, -⟩ := setQ_fields B H i
  have h := chainRegMass_eq_loopBil (admissible_setQ hB i)
  rw [hm, hmγ, hΛ] at h
  rw [h, smul_eq_mul]

/-! ### The two-block integrals -/

/-- The integrand of two blocks: `y, y'` the mass ratios, `N₁, N₂` and `N₁', N₂'` the regulator
masses in units of the lepton of the block. -/
noncomputable def bbF (mγ Λ y y' N₁ N₂ N₁' N₂' x : ℝ) : ℝ :=
  x ^ 2 * (photonVar x ^ 2 * photonD mγ Λ (photonVar x) ^ 3 *
    (jSum N₁ N₂ (y ^ 2 * photonVar x) * jSum N₁' N₂' (y' ^ 2 * photonVar x)))

/-- The two-block integral at finite regulators. -/
noncomputable def bbT (mγ Λ y y' N₁ N₂ N₁' N₂' : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, bbF mγ Λ y y' N₁ N₂ N₁' N₂' x

/-- The two-block integral at `m_γ = 0`, `Λ = ∞`. -/
noncomputable def bbL (y y' N₁ N₂ N₁' N₂' : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) *
    (jSum N₁ N₂ (y ^ 2 * photonVar x) * jSum N₁' N₂' (y' ^ 2 * photonVar x))

theorem bbT_comm (mγ Λ y y' N₁ N₂ N₁' N₂' : ℝ) :
    bbT mγ Λ y y' N₁ N₂ N₁' N₂' = bbT mγ Λ y' y N₁' N₂' N₁ N₂ := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold bbF
  ring

theorem measurable_bbJ (y N₁ N₂ : ℝ) :
    Measurable fun x => jSum N₁ N₂ (y ^ 2 * photonVar x) :=
  (measurable_jSum N₁ N₂).comp (measurable_photonVar.const_mul _)

theorem measurable_bbF (mγ Λ y y' N₁ N₂ N₁' N₂' : ℝ) :
    Measurable (bbF mγ Λ y y' N₁ N₂ N₁' N₂') :=
  (measurable_id.pow_const 2).mul (((measurable_photonVar.pow_const 2).mul
    ((measurable_comp_photonVar (measurable_photonD mγ Λ)).pow_const 3)).mul
      ((measurable_bbJ y N₁ N₂).mul (measurable_bbJ y' N₁' N₂')))

theorem abs_bbJ_le {y N₁ N₂ x : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |jSum N₁ N₂ (y ^ 2 * photonVar x)| ≤ 3 * QED.Chain.piHat (photonVar x) := by
  have hv := (photonVar_pos hx).le
  have hs : 0 ≤ y ^ 2 * photonVar x := mul_nonneg (sq_nonneg y) hv
  refine (abs_jSum_le h1 h2 hs).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine QED.Chain.HeavyLepton.piHat_mono hs ?_
  exact mul_le_of_le_one_left hv (pow_le_one₀ hy hy1)

theorem abs_bbProd_le {y y' N₁ N₂ N₁' N₂' x : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy' : 0 ≤ y')
    (hy1' : y' ≤ 1) (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) (h1' : 1 ≤ N₁') (h2' : 1 ≤ N₂')
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |(1 - x) * (jSum N₁ N₂ (y ^ 2 * photonVar x) * jSum N₁' N₂' (y' ^ 2 * photonVar x))| ≤
      9 * ((1 - x) * QED.Chain.piHat (photonVar x) ^ 2) := by
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have a := abs_bbJ_le hy hy1 h1 h2 hx
  have b := abs_bbJ_le hy' hy1' h1' h2' hx
  have hab := mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  rw [abs_mul, abs_of_nonneg h1x, abs_mul]
  refine (mul_le_mul_of_nonneg_left hab h1x).trans (le_of_eq ?_)
  ring

theorem bbF_eq (mγ Λ y y' N₁ N₂ N₁' N₂' : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    bbF mγ Λ y y' N₁ N₂ N₁' N₂' x =
      (photonVar x * photonD mγ Λ (photonVar x)) ^ 3 * ((1 - x) *
        (jSum N₁ N₂ (y ^ 2 * photonVar x) * jSum N₁' N₂' (y' ^ 2 * photonVar x))) := by
  unfold bbF
  rw [← one_sub_mul_photonVar hx.2.ne]
  ring

theorem abs_bbF_le {mγ Λ y y' N₁ N₂ N₁' N₂' x : ℝ} (hmγ : 0 < mγ) (hmΛ : mγ ≤ Λ) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (hy' : 0 ≤ y') (hy1' : y' ≤ 1) (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) (h1' : 1 ≤ N₁')
    (h2' : 1 ≤ N₂') (hx : x ∈ Ioo (0 : ℝ) 1) :
    |bbF mγ Λ y y' N₁ N₂ N₁' N₂' x| ≤
      9 * ((1 - x) * QED.Chain.piHat (photonVar x) ^ 2) := by
  obtain ⟨d0, d1⟩ := photonD_bounds hmγ hmΛ (photonVar_pos hx).le
  have hc : (photonVar x * photonD mγ Λ (photonVar x)) ^ 3 ≤ 1 := pow_le_one₀ d0 d1
  rw [bbF_eq _ _ _ _ _ _ _ _ hx, abs_mul, abs_of_nonneg (pow_nonneg d0 3)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
  exact abs_bbProd_le hy hy1 hy' hy1' h1 h2 h1' h2' hx

theorem intervalIntegrable_bbF {mγ Λ y y' N₁ N₂ N₁' N₂' : ℝ} (hmγ : 0 < mγ) (hmΛ : mγ ≤ Λ)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy' : 0 ≤ y') (hy1' : y' ≤ 1) (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂)
    (h1' : 1 ≤ N₁') (h2' : 1 ≤ N₂') :
    IntervalIntegrable (bbF mγ Λ y y' N₁ N₂ N₁' N₂') volume 0 1 :=
  intervalIntegrable_of_bound (measurable_bbF _ _ _ _ _ _ _ _)
    (intervalIntegrable_piHat_sq.const_mul 9)
    fun _ hx => abs_bbF_le hmγ hmΛ hy hy1 hy' hy1' h1 h2 h1' h2' hx

/-! ### The limits -/

/-- The joint `(m_γ, Λ)` limit at fixed regulator masses. -/
theorem tendsto_bbT {y y' N₁ N₂ N₁' N₂' : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy' : 0 ≤ y')
    (hy1' : y' ≤ 1) (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) (h1' : 1 ≤ N₁') (h2' : 1 ≤ N₂') :
    Tendsto (fun p : ℝ × ℝ => bbT p.1 p.2 y y' N₁ N₂ N₁' N₂') (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (bbL y y' N₁ N₂ N₁' N₂')) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
    have e1 : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [e1.prod_inl atTop, (eventually_ge_atTop 1).prod_inr (𝓝[>] (0 : ℝ))]
      with p hp1 hp2
    exact ⟨hp1.1, hp1.2.le.trans hp2⟩
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
  have hIoo : ∀ x : ℝ, x ≠ 1 → x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  unfold bbT bbL
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => 9 * ((1 - x) * QED.Chain.piHat (photonVar x) ^ 2)) ?_ ?_
    (intervalIntegrable_piHat_sq.const_mul 9) ?_
  · exact Eventually.of_forall fun p => (measurable_bbF _ _ _ _ _ _ _ _).aestronglyMeasurable
  · filter_upwards [hev] with p hp
    filter_upwards [hne] with x hx1 hx
    rw [Real.norm_eq_abs]
    exact abs_bbF_le hp.1 hp.2 hy hy1 hy' hy1' h1 h2 h1' h2' (hIoo x hx1 hx)
  · filter_upwards [hne] with x hx1 hx
    have hx' := hIoo x hx1 hx
    have t := ((tendsto_mul_photonD (photonVar_pos hx')).pow 3).mul_const
      ((1 - x) * (jSum N₁ N₂ (y ^ 2 * photonVar x) * jSum N₁' N₂' (y' ^ 2 * photonVar x)))
    rw [one_pow, one_mul] at t
    exact t.congr fun p => (bbF_eq _ _ _ _ _ _ _ _ hx').symm

theorem tendsto_jSum {α : Type*} {l : Filter α} {N₁ N₂ : α → ℝ} (h1 : Tendsto N₁ l atTop)
    (h2 : Tendsto N₂ l atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a => jSum (N₁ a) (N₂ a) s) l (𝓝 (QED.Chain.piHat s)) := by
  have hinv : ∀ N : α → ℝ, Tendsto N l atTop → Tendsto (fun a => 1 / N a ^ 2) l (𝓝 0) := by
    intro N hN
    have h := (tendsto_inv_atTop_zero.comp hN).pow 2
    simpa [Function.comp_def, one_div, inv_pow] using h
  have h0 : Tendsto (fun a => s / 15 * (1 / N₁ a ^ 2 + 1 / N₂ a ^ 2)) l (𝓝 0) := by
    simpa using ((hinv N₁ h1).add (hinv N₂ h2)).const_mul (s / 15)
  have hd : Tendsto (fun a => deltaM (N₁ a) (N₂ a) s) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h1.eventually_ge_atTop 1, h2.eventually_ge_atTop 1] with a a1 a2
    exact abs_deltaM_le a1 a2 hs
  have h := hd.const_add (QED.Chain.piHat s)
  rw [add_zero] at h
  exact h.congr fun a => (jSum_eq_piHat_add hs).symm

/-- The limit of the regulator masses. -/
theorem tendsto_bbL {y y' : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy' : 0 ≤ y') (hy1' : y' ≤ 1) :
    Tendsto (fun N : (ℝ × ℝ) × (ℝ × ℝ) => bbL y y' N.1.1 N.1.2 N.2.1 N.2.2) atTop
      (𝓝 (setBPair y y')) := by
  have h11 : Tendsto (fun N : (ℝ × ℝ) × (ℝ × ℝ) => N.1.1) atTop atTop := by
    simp only [← prod_atTop_atTop_eq]
    exact tendsto_fst.comp tendsto_fst
  have h12 : Tendsto (fun N : (ℝ × ℝ) × (ℝ × ℝ) => N.1.2) atTop atTop := by
    simp only [← prod_atTop_atTop_eq]
    exact tendsto_snd.comp tendsto_fst
  have h21 : Tendsto (fun N : (ℝ × ℝ) × (ℝ × ℝ) => N.2.1) atTop atTop := by
    simp only [← prod_atTop_atTop_eq]
    exact tendsto_fst.comp tendsto_snd
  have h22 : Tendsto (fun N : (ℝ × ℝ) × (ℝ × ℝ) => N.2.2) atTop atTop := by
    simp only [← prod_atTop_atTop_eq]
    exact tendsto_snd.comp tendsto_snd
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
  have hIoo : ∀ x : ℝ, x ≠ 1 → x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  unfold bbL setBPair
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => 9 * ((1 - x) * QED.Chain.piHat (photonVar x) ^ 2)) ?_ ?_
    (intervalIntegrable_piHat_sq.const_mul 9) ?_
  · exact Eventually.of_forall fun N => ((measurable_const.sub measurable_id).mul
      ((measurable_bbJ _ _ _).mul (measurable_bbJ _ _ _))).aestronglyMeasurable
  · filter_upwards [h11.eventually_ge_atTop 1, h12.eventually_ge_atTop 1,
      h21.eventually_ge_atTop 1, h22.eventually_ge_atTop 1] with N a b c d
    filter_upwards [hne] with x hx1 hx
    rw [Real.norm_eq_abs]
    exact abs_bbProd_le hy hy1 hy' hy1' a b c d (hIoo x hx1 hx)
  · filter_upwards [hne] with x hx1 hx
    have hv := (photonVar_pos (hIoo x hx1 hx)).le
    have a := tendsto_jSum h11 h12 (mul_nonneg (sq_nonneg y) hv)
    have b := tendsto_jSum h21 h22 (mul_nonneg (sq_nonneg y') hv)
    have t := (a.mul b).const_mul (1 - x)
    rw [← mul_assoc] at t
    exact t

/-- **The regulator limit of two blocks**, whose regulator masses are measured in units `s` and
`s'`. -/
theorem regLimitPVTwo_bbT {m y y' s s' : ℝ} (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy' : 0 ≤ y') (hy1' : y' ≤ 1) :
    RegLimitPVTwo (setBPair y y') (fun mγ Λ M₁ M₂ N₁ N₂ =>
      bbT (mγ / m) (Λ / m) y y' (M₁ / s) (M₂ / s) (N₁ / s') (N₂ / s')) := by
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_bbL hy hy1 hy' hy1') (η / 2) hη2)
  set R := max 1 (max (max a.1.1 a.1.2) (max a.2.1 a.2.2)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRa : a.1.1 ≤ R ∧ a.1.2 ≤ R ∧ a.2.1 ≤ R ∧ a.2.2 ≤ R := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hR] <;> simp [le_max_iff]
  refine ⟨max (s * R) (s' * R), fun M₁ M₂ N₁ N₂ h1 h2 _ h1' h2' _ => ?_⟩
  have key : ∀ {t M : ℝ}, 0 < t → t * R < M → R ≤ M / t := fun ht h => by
    rw [le_div_iff₀ ht, mul_comm]
    exact h.le
  have e1 := key hs ((le_max_left _ _).trans_lt h1)
  have e2 := key hs ((le_max_left _ _).trans_lt h2)
  have e3 := key hs' ((le_max_right _ _).trans_lt h1')
  have e4 := key hs' ((le_max_right _ _).trans_lt h2')
  have hL := ha ((M₁ / s, M₂ / s), (N₁ / s', N₂ / s'))
    ⟨⟨hRa.1.trans e1, hRa.2.1.trans e2⟩, ⟨hRa.2.2.1.trans e3, hRa.2.2.2.trans e4⟩⟩
  have hT := tendsto_bbT hy hy1 hy' hy1' (hR1.trans e1) (hR1.trans e2) (hR1.trans e3)
    (hR1.trans e4)
  obtain ⟨⟨δ, Λ₀⟩, ⟨hδ, _⟩, hrect⟩ :=
    ((nhdsGT_basis (0 : ℝ)).prod atTop_basis_Ioi).eventually_iff.1
      (Metric.tendsto_nhds.1 hT (η / 2) hη2)
  refine ⟨m * δ, mul_pos hm hδ, m * Λ₀, fun mγ Λ hmγ hmd hΛ => ?_⟩
  have hmem : (mγ / m, Λ / m) ∈ Set.Ioo 0 δ ×ˢ Set.Ioi Λ₀ :=
    ⟨⟨div_pos hmγ hm, by rw [div_lt_iff₀ hm, mul_comm]; exact hmd⟩,
      show Λ₀ < Λ / m by rw [lt_div_iff₀ hm, mul_comm]; exact hΛ⟩
  have h := hrect hmem
  simp only [Real.dist_eq] at h hL
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h hL).trans_eq (add_halves η))

/-! ### The blocks of the multi-lepton loop measure -/

/-- The block of one heavy lepton, in units of its own mass. -/
theorem sum_hCoeff_specJ {m : ℝ} (hm : 0 < m) (h : HeavyLepton) (hmh : 0 < h.m)
    (hM₂ : h.m < h.M₂) (hPV₁ : 1 + h.c₁ + h.c₂ = 0)
    (hPV₂ : h.m ^ 2 + h.c₁ * h.M₁ ^ 2 + h.c₂ * h.M₂ ^ 2 = 0) (t : ℝ) :
    ∑ j, hCoeff h j * specJ (hMass h j / m) t =
      jSum (h.M₁ / h.m) (h.M₂ / h.m) ((m / h.m) ^ 2 * t) := by
  have h2 : 1 < h.M₂ / h.m := by rw [one_lt_div hmh]; exact hM₂
  have h3 : 1 ^ 2 + h.c₁ * (h.M₁ / h.m) ^ 2 + h.c₂ * (h.M₂ / h.m) ^ 2 = 0 := by
    have hne : h.m ^ 2 ≠ 0 := by positivity
    field_simp
    linarith
  have key : ∀ M : ℝ, specJ (M / m) t = specJ (M / h.m) ((m / h.m) ^ 2 * t) := by
    intro M
    have e := specJ_smul (t := h.m / m) (div_ne_zero hmh.ne' hm.ne') (M / h.m)
      ((m / h.m) ^ 2 * t)
    have e1 : h.m / m * (M / h.m) = M / m := by field_simp
    have e2 : (h.m / m) ^ 2 * ((m / h.m) ^ 2 * t) = t := by field_simp
    rwa [e1, e2] at e
  rw [← sum_heavy_specJ h2 hPV₁ h3, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hCoeff, hMass, heavyCoeff, heavyMass, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, key, div_self hmh.ne']

/-- The loop measure of the multi-lepton flavours, block by block. -/
theorem sum_leptonFlavors_specJ {B : Params} {H : Fin n → HeavyLepton} (hB : Base B H)
    (t : ℝ) :
    ∑ f, (leptonFlavors B H).coeff f * specJ ((leptonFlavors B H).mass f / B.m) t =
      jSum (B.M₁ / B.m) (B.M₂ / B.m) (1 ^ 2 * t) +
        ∑ ℓ, jSum ((H ℓ).M₁ / (H ℓ).m) ((H ℓ).M₂ / (H ℓ).m) ((B.m / (H ℓ).m) ^ 2 * t) := by
  have hm := hB.hm
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · have h := sum_hCoeff_specJ hm ⟨B.m, B.M₁, B.M₂, B.c₁, B.c₂⟩ hm hB.hM₂ hB.hPV₁ hB.hPV₂ t
    rw [div_self hm.ne'] at h
    exact h
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact sum_hCoeff_specJ hm (H ℓ) (hm.trans (hB.hH ℓ)) (hB.hH₂ ℓ) (hB.hHPV₁ ℓ)
      (hB.hHPV₂ ℓ) t

/-- **The value at finite regulators**, block by block. -/
noncomputable def bValue (m : ℝ) (mH : Fin n → ℝ) (mγ Λ M₁ M₂ : ℝ) (MH₁ MH₂ : Fin n → ℝ) : ℝ :=
  bbT (mγ / m) (Λ / m) 1 1 (M₁ / m) (M₂ / m) (M₁ / m) (M₂ / m) +
    ∑ ℓ, 2 * bbT (mγ / m) (Λ / m) 1 (m / mH ℓ) (M₁ / m) (M₂ / m) (MH₁ ℓ / mH ℓ)
      (MH₂ ℓ / mH ℓ) +
    ∑ ℓ, ∑ ℓ', bbT (mγ / m) (Λ / m) (m / mH ℓ) (m / mH ℓ') (MH₁ ℓ / mH ℓ) (MH₂ ℓ / mH ℓ)
      (MH₁ ℓ' / mH ℓ') (MH₂ ℓ' / mH ℓ')

theorem combValue_eq_bValue {B : Params} {H : Fin n → HeavyLepton} (hB : Base B H) :
    combValue B H = bValue B.m (fun ℓ => (H ℓ).m) B.mγ B.Λ B.M₁ B.M₂ (fun ℓ => (H ℓ).M₁)
      (fun ℓ => (H ℓ).M₂) := by
  have hm := hB.hm
  have hmass : ∀ f, (leptonFlavors B H).mass f ≠ 0 := by
    rintro (i | ⟨ℓ, j⟩)
    · fin_cases i
      · exact hm.ne'
      · exact (hm.trans hB.hM₁).ne'
      · exact (hm.trans hB.hM₂).ne'
    · have h := hm.trans (hB.hH ℓ)
      fin_cases j
      · exact h.ne'
      · exact (h.trans (hB.hH₁ ℓ)).ne'
      · exact (h.trans (hB.hH₂ ℓ)).ne'
  rw [combValue_eq hB, loopBil_pairP _ hm hB.hmγ hB.hmγΛ.le hmass]
  set μ := B.mγ / B.m with hμ
  set L := B.Λ / B.m with hL
  have hμ0 : 0 < μ := div_pos hB.hmγ hm
  have hμL : μ ≤ L := div_le_div_of_nonneg_right hB.hmγΛ.le hm.le
  -- the blocks: `none` the electron, `some ℓ` the heavy lepton `ℓ`
  let y : Option (Fin n) → ℝ := fun b => b.elim 1 fun ℓ => B.m / (H ℓ).m
  let N₁ : Option (Fin n) → ℝ := fun b => b.elim (B.M₁ / B.m) fun ℓ => (H ℓ).M₁ / (H ℓ).m
  let N₂ : Option (Fin n) → ℝ := fun b => b.elim (B.M₂ / B.m) fun ℓ => (H ℓ).M₂ / (H ℓ).m
  have hy : ∀ b, 0 ≤ y b ∧ y b ≤ 1 := by
    rintro (_ | ℓ)
    · exact ⟨zero_le_one, le_rfl⟩
    · have h := hm.trans (hB.hH ℓ)
      exact ⟨(div_pos hm h).le, (div_le_one h).2 (hB.hH ℓ).le⟩
  have hN : ∀ b, 1 ≤ N₁ b ∧ 1 ≤ N₂ b := by
    rintro (_ | ℓ)
    · exact ⟨(one_le_div hm).2 hB.hM₁.le, (one_le_div hm).2 hB.hM₂.le⟩
    · have h := hm.trans (hB.hH ℓ)
      exact ⟨(one_le_div h).2 (hB.hH₁ ℓ).le, (one_le_div h).2 (hB.hH₂ ℓ).le⟩
  have hsum : ∀ t, ∑ f, (leptonFlavors B H).coeff f *
      specJ ((leptonFlavors B H).mass f / B.m) t = ∑ b, jSum (N₁ b) (N₂ b) (y b ^ 2 * t) := by
    intro t
    rw [sum_leptonFlavors_specJ hB, Fintype.sum_option]
    rfl
  have hi : ∀ b b', IntervalIntegrable (bbF μ L (y b) (y b') (N₁ b) (N₂ b) (N₁ b') (N₂ b'))
      volume 0 1 := fun b b' =>
    intervalIntegrable_bbF hμ0 hμL (hy b).1 (hy b).2 (hy b').1 (hy b').2 (hN b).1 (hN b).2
      (hN b').1 (hN b').2
  have e : (∫ x in (0 : ℝ)..1, x ^ 2 * (photonVar x ^ 2 * photonD μ L (photonVar x) ^ 3 *
      (∑ f, (leptonFlavors B H).coeff f *
        specJ ((leptonFlavors B H).mass f / B.m) (photonVar x)) ^ 2)) =
      ∑ b, ∑ b', bbT μ L (y b) (y b') (N₁ b) (N₂ b) (N₁ b') (N₂ b') := by
    have hs : ∀ b, IntervalIntegrable (fun x => ∑ b',
        bbF μ L (y b) (y b') (N₁ b) (N₂ b) (N₁ b') (N₂ b') x) volume 0 1 := fun b => by
      have h := IntervalIntegrable.sum Finset.univ fun b' _ => hi b b'
      simpa only [Finset.sum_fn] using h
    have e' : ∑ b, ∑ b', bbT μ L (y b) (y b') (N₁ b) (N₂ b) (N₁ b') (N₂ b') =
        ∫ x in (0 : ℝ)..1, ∑ b, ∑ b',
          bbF μ L (y b) (y b') (N₁ b) (N₂ b) (N₁ b') (N₂ b') x := by
      rw [intervalIntegral.integral_finsetSum fun b _ => hs b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_finsetSum fun b' _ => hi b b']
      rfl
    rw [e']
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hsum, sq (∑ b, _), Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rfl
  rw [e]
  unfold bValue
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option]
  rw [Finset.sum_add_distrib, ← hμ, ← hL]
  have hc : ∑ ℓ, bbT μ L (y (some ℓ)) (y none) (N₁ (some ℓ)) (N₂ (some ℓ)) (N₁ none) (N₂ none) =
      ∑ ℓ, bbT μ L (y none) (y (some ℓ)) (N₁ none) (N₂ none) (N₁ (some ℓ)) (N₂ (some ℓ)) :=
    Finset.sum_congr rfl fun ℓ _ => bbT_comm _ _ _ _ _ _ _ _
  rw [hc, ← Finset.mul_sum]
  simp only [y, N₁, N₂, Option.elim_none, Option.elim_some]
  ring

end QED.TotalProof.LeptonB

end
