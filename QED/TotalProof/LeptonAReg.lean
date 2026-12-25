/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonAFixed
public import QED.TotalProof.LeptonAIdent
public import QED.TotalProof.LeptonLink
public import QED.Frozen.ThreeLoop.IsSetA
import QED.Frozen.Graded.VacuumPolarizationPartTwoLeptonLimit

/-!
# The coefficient of set (a) with heavy leptons

For `n` heavy leptons the diagrams with the fourth-order vacuum polarization in the photon line of
the one-loop vertex have the coefficient `A₁⁽⁶⁾(a) + ∑_ℓ setAHeavy (m/m_ℓ)`.

* `laPol`: the fixed-regulator form factor `Q(s) - Q(0)`; it depends on the regulator masses
  only, because the Pauli–Villars conditions fix the coefficients.
* `laA`: the fixed-regulator value of set (a); **`la_link`**: its fixed link.
* `la_abs_piHat4_sub_le`: `Π̂⁽⁴⁾` is Lipschitz on `[0, ∞)`; `la_heavy_integrable`.
* **`la_regLimitPV`**: the regulator limit of `laA`. Its argument is `K = m² x²/(1-x)`, so the
  lepton `ℓ` enters at `K/m_ℓ² = (m/m_ℓ)² x²/(1-x)`.
* **`isOrderSevenPauliLimit_setA_lepton`**: the coefficient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real
open QED.WickModel (Params IsOnePI)

namespace QED.TotalProof.LeptonA

open QED.TwoLoop.UnitVPLink QED.Chain
open QED.ChainProof QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt QED.ChainProof.SetARegLim
open QED.GradedProof.RPi4

/-! ### `Π̂⁽⁴⁾` on `[0, ∞)` -/

/-- **`Π̂⁽⁴⁾` is Lipschitz on `[0, ∞)`.** -/
theorem la_abs_piHat4_sub_le {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |piHat4 s - piHat4 s'| ≤ ksLip * |s - s'| := by
  have hi : ∀ {t : ℝ}, 0 ≤ t → IntervalIntegrable (ksKer t) volume 0 1 :=
    fun ht => intervalIntegrable_piHat4_integrand ht
  rw [piHat4_eq_integral_ksKer, piHat4_eq_integral_ksKer,
    ← intervalIntegral.integral_sub (hi hs) (hi hs')]
  have hg : IntervalIntegrable (fun δ => |s - s'| * |ksRho δ|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_abs_ksRho.const_mul _
  have h := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun δ => ksKer s δ - ksKer s' δ) (Eventually.of_forall fun δ hδ => ?_) hg
  · rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
    rw [ksLip]
    linarith
  · obtain ⟨h0, h1⟩ := hδ
    rcases h1.lt_or_eq with h1 | rfl
    · have hd : 0 < 1 - δ ^ 2 := by nlinarith
      have ha : 0 < s * (1 - δ ^ 2) + 4 := by positivity
      have hb : 0 < s' * (1 - δ ^ 2) + 4 := by positivity
      have key : ksKer s δ - ksKer s' δ = ksRho δ * (s - s') *
          (8 * δ / ((s * (1 - δ ^ 2) + 4) * (s' * (1 - δ ^ 2) + 4))) := by
        have e : ∀ t : ℝ, 0 < t * (1 - δ ^ 2) + 4 →
            ksKer t δ = ksRho δ * (2 * δ * t / (t * (1 - δ ^ 2) + 4)) := by
          intro t ht
          have : t + 4 / (1 - δ ^ 2) = (t * (1 - δ ^ 2) + 4) / (1 - δ ^ 2) := by field_simp
          rw [ksKer, this]
          field_simp
        rw [e s ha, e s' hb]
        field_simp
        ring
      have hq0 : 0 ≤ 8 * δ / ((s * (1 - δ ^ 2) + 4) * (s' * (1 - δ ^ 2) + 4)) := by positivity
      have hq1 : 8 * δ / ((s * (1 - δ ^ 2) + 4) * (s' * (1 - δ ^ 2) + 4)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h4 := mul_le_mul (le_add_of_nonneg_left (mul_nonneg hs hd.le))
          (le_add_of_nonneg_left (a := (4 : ℝ)) (mul_nonneg hs' hd.le)) (by norm_num) ha.le
        linarith
      rw [Real.norm_eq_abs, key, abs_mul, abs_mul, abs_of_nonneg hq0]
      calc |ksRho δ| * |s - s'| * _ ≤ |ksRho δ| * |s - s'| * 1 := by gcongr
        _ = |s - s'| * |ksRho δ| := by ring
    · simp only [ksKer]
      norm_num
      positivity

theorem la_continuousOn_piHat4 : ContinuousOn piHat4 (Ici 0) :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨ksLip, ksLip_nonneg⟩) fun s hs s' hs' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact la_abs_piHat4_sub_le hs hs').continuousOn

/-- `|(1 - x) Π̂⁽⁴⁾(c x²/(1-x))| ≤ ksLip c` on `(0, 1)`. -/
theorem la_heavy_bound {c x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |(1 - x) * piHat4 (c * (x ^ 2 / (1 - x)))| ≤ ksLip * c := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hs : 0 ≤ c * (x ^ 2 / (1 - x)) := by positivity
  have h := la_abs_piHat4_sub_le hs le_rfl
  rw [piHat4_zero, sub_zero, sub_zero, abs_of_nonneg hs] at h
  rw [abs_mul, abs_of_pos h1]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  calc (1 - x) * |piHat4 (c * (x ^ 2 / (1 - x)))|
      ≤ (1 - x) * (ksLip * (c * (x ^ 2 / (1 - x)))) := by gcongr
    _ = ksLip * c * x ^ 2 := by field_simp
    _ ≤ ksLip * c := mul_le_of_le_one_right (mul_nonneg ksLip_nonneg hc) hx2

/-- The integrand of one heavy lepton is interval integrable. -/
theorem la_heavy_integrable {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable (fun x => (1 - x) * piHat4 (c * (x ^ 2 / (1 - x)))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' (g := fun _ => ksLip * c) (integrable_const _) ?_
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact la_heavy_bound hc hx))
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  refine ContinuousOn.mul (by fun_prop) (la_continuousOn_piHat4.comp ?_ fun x hx => ?_)
  · exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => by linarith [hx.2])
  · have h1 : 0 < 1 - x := by linarith [hx.2]
    exact mem_Ici.2 (by positivity)

/-! ### The value at fixed regulators -/

variable {n : ℕ}

/-- The flavours at given regulator masses, with the coefficients that the Pauli–Villars
conditions fix. -/
noncomputable abbrev laΦ (P₀ : Params) (mH : Fin n → ℝ) (M₁ M₂ mγ Λ : ℝ) (MH₁ MH₂ : Fin n → ℝ) :
    Lepton.Flavors (Fin 3 ⊕ Fin n × Fin 3) :=
  LeptonLink.regFlavors P₀ mH M₁ M₂ (pvC₁ P₀.m M₁ M₂) (-1 - pvC₁ P₀.m M₁ M₂) mγ Λ MH₁ MH₂
    (fun ℓ => pvC₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ)) (fun ℓ => -1 - pvC₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ))

/-- **The fixed-regulator form factor** of the vacuum polarization of all leptons. -/
noncomputable def laPol (P₀ : Params) (mH : Fin n → ℝ) (mγ Λ M₁ M₂ : ℝ) (MH₁ MH₂ : Fin n → ℝ)
    (s : ℝ) : ℂ :=
  qPair (laΦ P₀ mH M₁ M₂ mγ Λ MH₁ MH₂) Graded.leptonRep P₀.e mγ Λ s -
    qPair (laΦ P₀ mH M₁ M₂ mγ Λ MH₁ MH₂) Graded.leptonRep P₀.e mγ Λ 0

/-- **The fixed-regulator value of set (a)** with `n` heavy leptons. -/
noncomputable def laA (P₀ : Params) (mH : Fin n → ℝ) (mγ Λ M₁ M₂ : ℝ) (MH₁ MH₂ : Fin n → ℝ) :
    ℝ :=
  laValue (regP P₀ M₁ M₂ (pvC₁ P₀.m M₁ M₂) (-1 - pvC₁ P₀.m M₁ M₂) mγ Λ)
    (laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂)

/-- The value reads the form factor only on `(0, ∞)`. -/
theorem laValue_congr {P : Params} {Pol Pol' : ℝ → ℂ} (h : ∀ s, 0 < s → Pol s = Pol' s) :
    laValue P Pol = laValue P Pol' := by
  have : laR Pol P.mγ P.Λ = laR Pol' P.mγ P.Λ := by
    funext K
    unfold laR
    split_ifs with hK
    · rw [h K hK]
    · rfl
  rw [laValue, laValue, this]

theorem la_sq_ne {M₁ M₂ : ℝ} (h1 : 0 < M₁) (h2 : 0 < M₂) (hne : M₁ ≠ M₂) :
    M₁ ^ 2 - M₂ ^ 2 ≠ 0 := by
  intro h
  exact hne ((pow_left_inj₀ h1.le h2.le two_ne_zero).1 (by linarith))

variable {P₀ : Params} {mH : Fin n → ℝ}

/-- Admissible regulators and renormalized counterterms give the data of `LAAdm`. -/
theorem la_adm (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ)
    {M₁ M₂ c₁ c₂ mγ Λ : ℝ} {MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ} (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂)
    (hc₁ : 1 + c₁ + c₂ = 0) (hc₂ : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0)
    (hMH₁ : ∀ ℓ, mH ℓ < MH₁ ℓ) (hMH₂ : ∀ ℓ, mH ℓ < MH₂ ℓ) (hcH₁ : ∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0)
    (hcH₂ : ∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) (hmγ : 0 < mγ)
    (hmΛ : mγ < Λ) {D : LeptonCt n}
    (hD : Graded.IsRenormalizedThrough (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (LeptonLink.regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep 2) :
    LAAdm (regP P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (LeptonLink.regFlavors P₀ mH M₁ M₂ c₁ c₂ mγ Λ MH₁ MH₂ cH₁ cH₂) D Graded.leptonRep where
  he := he
  hm := hm
  hopen := rfl
  hmass := le_leptonFlavors_mass (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) (heavyH mH MH₁ MH₂ cH₁ cH₂) hM₁ hM₂
    hmH hMH₁ hMH₂
  hmγ := hmγ
  hmΛ := hmΛ
  hrep := leptonRep_idem
  hPV₁ := leptonFlavors_blockPV₁ (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) (heavyH mH MH₁ MH₂ cH₁ cH₂) hc₁ hcH₁
  hPV₂ := leptonFlavors_blockPV₂ (regP P₀ M₁ M₂ c₁ c₂ mγ Λ) (heavyH mH MH₁ MH₂ cH₁ cH₂) hc₂ hcH₂
  hR := hD

/-- A transverse form factor exists. -/
theorem LAAdm.exists_isPol {F : Type} [Fintype F] [DecidableEq F] {P : Params}
    {Φ : Lepton.Flavors F} {D : Graded.Counterterms F} {rep : F → F} (hA : LAAdm P Φ D rep) :
    ∃ Pol, IsPol P Φ D (4 * P.m ^ 2) Pol :=
  exists_pol P Φ D rep P.m hA.hm hA.hmass hA.hmγ hA.hΛ hA.hrep hA.hPV₁ hA.hPV₂ hA.hR

/-- Every transverse form factor is `Q(s) - Q(0)`. -/
theorem LAAdm.pol_eq {F : Type} [Fintype F] [DecidableEq F] {P : Params}
    {Φ : Lepton.Flavors F} {D : Graded.Counterterms F} {rep : F → F} (hA : LAAdm P Φ D rep)
    {Pol : ℝ → ℂ} (hPol : IsPol P Φ D (4 * P.m ^ 2) Pol) {s : ℝ} (hs : 0 ≤ s) :
    Pol s = qPair Φ rep P.e P.mγ P.Λ s - qPair Φ rep P.e P.mγ P.Λ 0 :=
  pol_eq_qPair_sub Φ rep hA.hm hA.hmass hA.hrep hA.hPV₁ hA.hPV₂ P D hA.he hA.hmγ hA.hΛ hA.hR hPol
    (by have := hA.hm; nlinarith)

/-- **The fixed link of set (a)** with `n` heavy leptons. -/
theorem la_link (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    LeptonLink.FixedLink (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C) P₀ mH (laA P₀ mH) := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hc₁ hc₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hcH₁ hcH₂ hmγ hΛ hmΛ _ D hD
    η hη
  have hmH0 : ∀ ℓ, 0 < mH ℓ := fun ℓ => hm.trans (hmH ℓ)
  have hne := la_sq_ne (hm.trans hM₁) (hm.trans hM₂) (RegLink.ne_of_pv hm hM₁ hc₁ hc₂)
  have hneH := fun ℓ => la_sq_ne ((hmH0 ℓ).trans (hMH₁ ℓ)) ((hmH0 ℓ).trans (hMH₂ ℓ))
    (RegLink.ne_of_pv (hmH0 ℓ) (hMH₁ ℓ) (hcH₁ ℓ) (hcH₂ ℓ))
  obtain ⟨rfl, rfl⟩ := pvCoeffs_unique hm hM₁ hc₁ hc₂ (pvC_sum P₀.m M₁ M₂) (pvC_mass hne)
  have hu := fun ℓ => pvCoeffs_unique (hmH0 ℓ) (hMH₁ ℓ) (hcH₁ ℓ) (hcH₂ ℓ)
    (pvC_sum (mH ℓ) (MH₁ ℓ) (MH₂ ℓ)) (pvC_mass (hneH ℓ))
  obtain rfl : cH₁ = fun ℓ => pvC₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ) := funext fun ℓ => (hu ℓ).1
  obtain rfl : cH₂ = fun ℓ => -1 - pvC₁ (mH ℓ) (MH₁ ℓ) (MH₂ ℓ) := funext fun ℓ => (hu ℓ).2
  have hA := la_adm he hm hmH hM₁ hM₂ hc₁ hc₂ hMH₁ hMH₂ hcH₁ hcH₂ hmγ hmΛ hD
  obtain ⟨Pol, hPol⟩ := hA.exists_isPol
  obtain ⟨q₀, hq₀, hall⟩ := la_fixedLink hA hPol hη
  rw [laValue_congr (Pol' := laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂)
    fun s hs => hA.pol_eq hPol hs.le] at hall
  exact ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq hqq => hall p' p ⟨hp', hp, hp0', hp0, hq⟩ hqq⟩

/-! ### The regulator limit -/

/-- **The sealed limit and majorant at `laPol`**, over distinct regulator masses. -/
theorem la_body (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) {Pinf : ℝ → ℂ} {C : ℝ}
    (hB : RPi4Body P₀ mH Pinf C) (S : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ RM : ℝ, ∀ M₁ M₂ : ℝ, RM < M₁ → RM < M₂ → M₁ ≠ M₂ → ∀ MH₁ MH₂ : Fin n → ℝ,
      (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, MH₁ ℓ ≠ MH₂ ℓ) →
      ∃ δ > 0, ∃ Λ₀ : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → mγ < δ → Λ₀ < Λ → mγ < Λ ∧
        (Measurable (laR (laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂) mγ Λ) ∧
          ∃ B : ℝ, ∀ t, 0 ≤ t → |laR (laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂) mγ Λ t| ≤ B) ∧
        (∀ s, 0 ≤ s → s ≤ S →
          ‖laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂ s / (P₀.e : ℂ) ^ 4 - Pinf s‖ < η) ∧
        ∀ s, 0 ≤ s → ‖laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂ s / (P₀.e : ℂ) ^ 4‖ ≤
          C * (1 + Real.log (1 + s / P₀.m ^ 2)) ^ 2 := by
  have hmH0 : ∀ ℓ, 0 < mH ℓ := fun ℓ => hm.trans (hmH ℓ)
  obtain ⟨RM, hRM⟩ := hB 0 S η (by nlinarith) hη
  refine ⟨max RM (P₀.m + ∑ i, |mH i|), fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne => ?_⟩
  have hS0 : 0 ≤ ∑ i, |mH i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have low : ∀ {M : ℝ}, max RM (P₀.m + ∑ i, |mH i|) < M → RM < M ∧ P₀.m < M ∧ ∀ ℓ, mH ℓ < M :=
    fun {M} h => by
      have h' := max_lt_iff.1 h
      exact ⟨h'.1, by linarith, fun ℓ => by linarith [la_le_sum_abs mH ℓ, h'.2]⟩
  obtain ⟨hR₁, hM₁, -⟩ := low h₁
  obtain ⟨hR₂, hM₂, -⟩ := low h₂
  have hMH₁ : ∀ ℓ, mH ℓ < MH₁ ℓ := fun ℓ => (low (hH₁ ℓ)).2.2 ℓ
  have hMH₂ : ∀ ℓ, mH ℓ < MH₂ ℓ := fun ℓ => (low (hH₂ ℓ)).2.2 ℓ
  have hc₁ := pvC_sum P₀.m M₁ M₂
  have hc₂ := pvC_mass (m := P₀.m) (la_sq_ne (hm.trans hM₁) (hm.trans hM₂) hne)
  have hcH₁ := fun ℓ => pvC_sum (mH ℓ) (MH₁ ℓ) (MH₂ ℓ)
  have hcH₂ := fun ℓ => pvC_mass (m := mH ℓ)
    (la_sq_ne ((hmH0 ℓ).trans (hMH₁ ℓ)) ((hmH0 ℓ).trans (hMH₂ ℓ)) (hHne ℓ))
  obtain ⟨δ, hδ, R, hR⟩ := hRM M₁ M₂ _ _ hM₁ hM₂ hR₁ hR₂ hc₁ hc₂ MH₁ MH₂ _ _ hMH₁ hMH₂
    (fun ℓ => (low (hH₁ ℓ)).1) (fun ℓ => (low (hH₂ ℓ)).1) hcH₁ hcH₂
  refine ⟨δ, hδ, max R δ, fun mγ Λ h0 h1 h2 => ?_⟩
  have hmΛ : mγ < Λ := h1.trans ((le_max_right _ _).trans_lt h2)
  obtain ⟨⟨D, hD⟩, hall⟩ := hR mγ Λ h0 (h0.trans hmΛ) h1 ((le_max_left _ _).trans_lt h2)
  have hA := la_adm he hm hmH hM₁ hM₂ hc₁ hc₂ hMH₁ hMH₂ hcH₁ hcH₂ h0 hmΛ hD
  obtain ⟨Pol, hPol⟩ := hA.exists_isPol
  have e : ∀ s, 0 ≤ s → Pol s = laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂ s := fun s hs => hA.pol_eq hPol hs
  obtain ⟨hlim, hmaj⟩ := (hall D hD).2 Pol hPol
  have eR : laR Pol mγ Λ = laR (laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂) mγ Λ := by
    funext K
    unfold laR
    split_ifs with hK
    · rw [e K hK.le]
    · rfl
  obtain ⟨hmeas, -, hbd⟩ := laR_reg hA hPol
  refine ⟨hmΛ, eR ▸ ⟨hmeas, hbd⟩, fun s h0 hs => ?_, fun s hs => ?_⟩
  · rw [← e s h0]
    exact hlim s h0 hs
  · rw [← e s hs]
    exact hmaj s hs

/-- The regulated integrand is interval integrable. -/
theorem la_reg_integrable {R : ℝ → ℝ} (hR : Measurable R) {B : ℝ}
    (hB : ∀ t, 0 ≤ t → |R t| ≤ B) (a m : ℝ) :
    IntervalIntegrable (fun y => a * (y ^ 2 * R (m ^ 2 * photonVar y))) volume 0 1 := by
  have hv : Measurable photonVar := by unfold photonVar; fun_prop
  have hmeas : Measurable fun y => a * (y ^ 2 * R (m ^ 2 * photonVar y)) :=
    measurable_const.mul ((measurable_id.pow_const 2).mul (hR.comp (measurable_const.mul hv)))
  refine (intervalIntegrable_const (c := |a| * B)).mono_fun hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun y hy => ?_)
  rw [uIoc_of_le zero_le_one] at hy
  have hK : 0 ≤ m ^ 2 * photonVar y := by
    unfold photonVar
    have : 0 ≤ 1 - y := by linarith [hy.2]
    positivity
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  simp only [Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [hB _ hK, abs_nonneg (R (m ^ 2 * photonVar y))]

/-- The limit integrand of all leptons. -/
noncomputable def laG (m : ℝ) (mH : Fin n → ℝ) (y : ℝ) : ℝ :=
  (1 - y) * piHat4 (y ^ 2 / (1 - y)) +
    ∑ ℓ, (1 - y) * piHat4 ((m / mH ℓ) ^ 2 * (y ^ 2 / (1 - y)))

/-- **The limit integral** is `A₁⁽⁶⁾(a) + ∑_ℓ setAHeavy (m/m_ℓ)`. -/
theorem laG_integral (m : ℝ) (mH : Fin n → ℝ) :
    IntervalIntegrable (laG m mH) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, laG m mH y = ThreeLoop.a1SixSetA + ∑ ℓ, setAHeavy (m / mH ℓ) := by
  obtain ⟨hGi, hGv⟩ := setA_integral
  have hH := fun ℓ => la_heavy_integrable (sq_nonneg (m / mH ℓ))
  have hS : IntervalIntegrable
      (fun y => ∑ ℓ, (1 - y) * piHat4 ((m / mH ℓ) ^ 2 * (y ^ 2 / (1 - y)))) volume 0 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun ℓ _ => hH ℓ
  refine ⟨hGi.add hS, ?_⟩
  unfold laG
  rw [intervalIntegral.integral_add hGi hS, hGv,
    intervalIntegral.integral_finsetSum fun ℓ _ => hH ℓ]
  rfl

/-- The limit integrand from `Π_∞`. -/
theorem laG_eq (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) {Pinf : ℝ → ℂ} {C : ℝ}
    (hB : RPi4Body P₀ mH Pinf C) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    laG P₀.m mH y = (1 - y) * (16 * π ^ 4 * (Pinf (kY P₀.m y)).re) := by
  have hK := kY_pos hm hy
  have hd : ∀ ℓ, kY P₀.m y / mH ℓ ^ 2 = (P₀.m / mH ℓ) ^ 2 * (y ^ 2 / (1 - y)) := fun ℓ => by
    unfold kY photonVar
    ring
  rw [la_pinf_eq P₀ mH he hm hmH hB (by nlinarith)]
  simp only [ksPinf, ksG, kY_div hm, hd, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
  rw [laG, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun ℓ _ => by field_simp

theorem laG_bound (m : ℝ) (mH : Fin n → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    |laG m mH y| ≤ ksLip * 1 + ∑ ℓ, ksLip * (m / mH ℓ) ^ 2 := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun ℓ _ => la_heavy_bound (sq_nonneg _) hy)))
  simpa using la_heavy_bound zero_le_one hy

/-- The regulated integrand on `(0, 1)`. -/
theorem la_integrand_eq (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (Pol : ℝ → ℂ) (mγ Λ : ℝ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    16 * π ^ 4 * P₀.m ^ 2 / P₀.e ^ 4 * (y ^ 2 * laR Pol mγ Λ (P₀.m ^ 2 * photonVar y)) =
      (1 - y) * (16 * π ^ 4 * (Pol (kY P₀.m y) / (P₀.e : ℂ) ^ 4).re *
        (kY P₀.m y * photonD mγ Λ (kY P₀.m y)) ^ 2) := by
  have h1 : 1 - y ≠ 0 := by linarith [hy.2]
  have hK : 0 < P₀.m ^ 2 * photonVar y := kY_pos hm hy
  simp only [laR, hK, ↓reduceIte, kY]
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  unfold photonVar
  field_simp

/-- **The regulator limit of set (a)** with `n` heavy leptons. -/
theorem la_regLimitPV (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    LeptonLink.RegLimitPV (ThreeLoop.a1SixSetA + ∑ ℓ, setAHeavy (P₀.m / mH ℓ))
      (laA P₀ mH) := by
  obtain ⟨Pinf, C, hB⟩ := QED.Graded.vacuumPolarizationPart_two_lepton_limit P₀ mH he hm hmH
  replace hB : RPi4Body P₀ mH Pinf C := hB
  obtain ⟨hGi, hGv⟩ := laG_integral P₀.m mH
  have hc0 : 0 < 16 * π ^ 4 := by positivity
  obtain ⟨C', hC'⟩ : ∃ C', C' = max (16 * π ^ 4 * (10 * |C|))
      (ksLip * 1 + ∑ ℓ, ksLip * (P₀.m / mH ℓ) ^ 2) := ⟨_, rfl⟩
  have hC'1 : 16 * π ^ 4 * (10 * |C|) ≤ C' := hC' ▸ le_max_left _ _
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hC'1
  have hQ : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 →
      (1 - y) * |16 * π ^ 4 * (Pinf (kY P₀.m y)).re| ≤ C' := fun {y} hy => by
    have h := (laG_bound P₀.m mH hy).trans (hC' ▸ le_max_right _ _ : _ ≤ C')
    rwa [laG_eq he hm hmH hB hy, abs_mul, abs_of_pos (by linarith [hy.2] : 0 < 1 - y)] at h
  intro η hη
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = min (η / (8 * (2 * C' + 1))) (1 / 4) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by rw [hy₀]; exact lt_min (by positivity) (by norm_num)
  have hy₀4 : y₀ ≤ 1 / 4 := by rw [hy₀]; exact min_le_right _ _
  have hy₀η : y₀ * (8 * (2 * C' + 1)) ≤ η := by
    have := min_le_left (η / (8 * (2 * C' + 1))) (1 / 4)
    rw [← hy₀, le_div_iff₀ (by positivity)] at this
    exact this
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = η / (16 * (2 * C' + 1)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  obtain ⟨η', hη'⟩ : ∃ η', η' = η / (8 * (16 * π ^ 4)) := ⟨_, rfl⟩
  have hη'0 : 0 < η' := by rw [hη']; positivity
  have hK₀0 : 0 < P₀.m ^ 2 * y₀ ^ 2 := by positivity
  obtain ⟨RM, hRM⟩ := la_body he hm hmH hB (P₀.m ^ 2 / y₀) hη'0
  refine ⟨RM, fun M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne => ?_⟩
  obtain ⟨δ, hδ, Λ₀, hΛ₀⟩ := hRM M₁ M₂ h₁ h₂ hne MH₁ MH₂ hH₁ hH₂ hHne
  refine ⟨min δ (min 1 (ε₁ * (P₀.m ^ 2 * y₀ ^ 2) / 2)),
    lt_min hδ (lt_min one_pos (by positivity)),
    max Λ₀ (max 1 (2 * (P₀.m ^ 2 / y₀) / ε₁)), fun mγ Λ h0 h1 h2 => ?_⟩
  obtain ⟨hmγδ, h1'⟩ := lt_min_iff.1 h1
  obtain ⟨hmγ1, hmγε⟩ := lt_min_iff.1 h1'
  obtain ⟨hΛ₀Λ, h2'⟩ := max_lt_iff.1 h2
  obtain ⟨hΛ1, hΛK⟩ := max_lt_iff.1 h2'
  obtain ⟨hmΛ, ⟨hmeas, B, hBd⟩, hlim, hmaj⟩ := hΛ₀ mγ Λ h0 hmγδ hΛ₀Λ
  set Pol := laPol P₀ mH mγ Λ M₁ M₂ MH₁ MH₂
  have hFi := la_reg_integrable hmeas hBd (16 * π ^ 4 * P₀.m ^ 2 / P₀.e ^ 4) P₀.m
  have hval : laA P₀ mH mγ Λ M₁ M₂ MH₁ MH₂ = ∫ y in (0 : ℝ)..1,
      16 * π ^ 4 * P₀.m ^ 2 / P₀.e ^ 4 * (y ^ 2 * laR Pol mγ Λ (P₀.m ^ 2 * photonVar y)) :=
    laValue_eq (P := regP P₀ M₁ M₂ (pvC₁ P₀.m M₁ M₂) (-1 - pvC₁ P₀.m M₁ M₂) mγ Λ) he Pol
  rw [hval, ← hGv, ← intervalIntegral.integral_sub hFi hGi]
  have key : ∀ y ∈ Ioo (0 : ℝ) 1,
      16 * π ^ 4 * P₀.m ^ 2 / P₀.e ^ 4 * (y ^ 2 * laR Pol mγ Λ (P₀.m ^ 2 * photonVar y)) -
        laG P₀.m mH y =
      (1 - y) * (16 * π ^ 4 * (Pol (kY P₀.m y) / (P₀.e : ℂ) ^ 4).re *
        (kY P₀.m y * photonD mγ Λ (kY P₀.m y)) ^ 2 - 16 * π ^ 4 * (Pinf (kY P₀.m y)).re) := by
    intro y hy
    rw [la_integrand_eq he hm Pol mγ Λ hy, laG_eq he hm hmH hB hy, ← mul_sub]
  have hle := abs_integral_le_three (B := 2 * C') (b := η / 8 + 2 * C' * ε₁) hy₀0.le
    (by linarith : y₀ ≤ 1 - y₀) (by linarith) (hFi.sub hGi) (fun y hy => ?_) (fun y hy => ?_)
  · exact hle.trans_lt (three_lt hC'0 hη hy₀0 hy₀η hε₁)
  · rcases hy.2.lt_or_eq with h | h
    · have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, h⟩
      have hK := kY_pos hm hy'
      obtain ⟨hw0, hw1, -⟩ := mul_photonD_mem h0 hmΛ hK
      rw [key y hy']
      exact abs_out_le (by linarith) hw0 hw1
        ((one_sub_mul_abs_le hm hy' (hmaj _ hK.le)).trans hC'1) (hQ hy')
    · subst h
      simp [photonVar, laR, laG]
      positivity
  · have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy₀0.trans hy.1, by linarith [hy.2]⟩
    have hK := kY_pos hm hy'
    obtain ⟨hw0, hw1, -⟩ := mul_photonD_mem h0 hmΛ hK
    obtain ⟨hK0, hK1⟩ := kY_mem hm hy₀0 hy
    rw [key y hy']
    refine abs_mid_le (by linarith [hy'.2]) (by linarith [hy'.1]) hw0 hw1 (hQ hy') ?_
      (one_sub_mul_photonD_le h0 hmΛ hK₀0 hK0 hK1 hε₁0 hmγ1 hmγε hΛ1 hΛK)
    rw [← mul_sub, abs_mul, abs_of_pos hc0, ← Complex.sub_re]
    have := (Complex.abs_re_le_norm _).trans (hlim _ hK.le hK1).le
    calc 16 * π ^ 4 * |(Pol (kY P₀.m y) / (P₀.e : ℂ) ^ 4 - Pinf (kY P₀.m y)).re|
        ≤ 16 * π ^ 4 * η' := mul_le_mul_of_nonneg_left this hc0.le
      _ = η / 8 := by rw [hη']; field_simp

/-! ### The coefficient -/

/-- **The coefficient of set (a) with `n` heavy leptons**: the electron's value
`A₁⁽⁶⁾(a)` and, for every heavy lepton, its fourth-order vacuum polarization at the mass ratio
`m/m_ℓ`. -/
theorem isOrderSevenPauliLimit_setA_lepton (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    ThreeLoop.IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetA C)
      (ThreeLoop.a1SixSetA + ∑ ℓ, setAHeavy (P₀.m / mH ℓ)) :=
  LeptonLink.pauli_limit_of_links _ _ P₀ mH (la_link he hm hmH) (la_regLimitPV he hm hmH) he hm
    hmH

end QED.TotalProof.LeptonA

end
