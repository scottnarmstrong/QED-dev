/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblElectron
public import QED.TotalProof.LblEuclidSoft
public import QED.TotalProof.LblPhotonForm
public import QED.TotalProof.LblRedMain
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The light-by-light value with a vacuum polarization in one photon

The integral `a1EightSetIVa` of the light-by-light integrand at equal masses against the sum of the
renormalized one-loop vacuum polarization at the three photon momenta, and its regularized form.

* `lblDressed y μ Λ P`: the 12-term integral with the function `P` inserted in each of the three
  photons in turn; the photon with the insertion has two regulated propagators, the other two have
  one;
* `lblDressed_eq_euclid`: the same number as a Euclidean integral over two four-momenta;
* `setIVaFlavour`: a light-by-light loop of mass `M` and a vacuum polarization of mass `N`;
  `setIVaValue`: the two independent Pauli–Villars sums over the electron and the two regulator
  fermions;
* `tendsto_setIVaFlavour`: the photon limit at fixed fermion masses;
* `regLimitPV_a1EightSetIVa`: the limit of all regulators is `a1EightSetIVa`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open QED.ThreeLoop (piHatTwo)
open QED.ChainProof.RegDecouple (pvC₁ pvC₂ pvValue)
open QED.ChainProof.RegLink (RegLimitPV)

namespace QED.TotalProof.Lbl

/-! ### The numbers -/

/-- The light-by-light integral at equal masses with the renormalized one-loop vacuum polarization
inserted in each of the three photons in turn. -/
noncomputable def a1EightSetIVa : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain, integrand 1 q * photonSum piHatTwo q

/-- The integral which defines `a1EightSetIVa` converges absolutely. -/
theorem integrableOn_a1EightSetIVa :
    IntegrableOn (fun q => integrand 1 q * photonSum piHatTwo q) domain := by
  have h := integrableOn_integrand_piSum one_pos zero_le_one
  simpa only [one_mul] using h

/-- The regularized light-by-light integral, in units of the mass of its loop, with the function `P`
of the squared momentum inserted in each of the three photons in turn. Every photon propagator is
regulated, also the two propagators next to `P`. -/
noncomputable def lblDressed (y μ Λ : ℝ) (P : ℝ → ℝ) : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain,
    integrand y q * (reg₃ μ Λ q * photonSum (fun s => reg μ Λ s * P s) q)

/-- The regularized value of a light-by-light loop of mass `M` with a vacuum polarization by a
fermion of mass `N`, for the external mass `m` and the photon regulators `μ`, `Λ`. -/
noncomputable def setIVaFlavour (m μ Λ M N : ℝ) : ℝ :=
  lblDressed (m / M) (μ / M) (Λ / M) fun s => piHatTwo (M ^ 2 / N ^ 2 * s)

/-- The regularized value with the Pauli–Villars sums over the fermions `m`, `M₁`, `M₂` in both
closed loops. -/
noncomputable def setIVaValue (m μ Λ M₁ M₂ : ℝ) : ℝ :=
  pvValue m (fun μ' Λ' M => pvValue m (fun μ'' Λ'' N => setIVaFlavour m μ'' Λ'' M N) μ' Λ' M₁ M₂)
    μ Λ M₁ M₂

/-! ### The Euclidean integral -/

/-- The photon function with one insertion. -/
noncomputable def dressedPhoton (μ Λ : ℝ) (P : ℝ → ℝ) (s₀ s₁ s₂ : ℝ) : ℝ :=
  photonE μ Λ s₀ * photonE μ Λ s₁ * photonE μ Λ s₂ *
    (reg μ Λ s₀ * P s₀ + reg μ Λ s₁ * P s₁ + reg μ Λ s₂ * P s₂)

theorem lblDressed_eq_lblWith (y μ Λ : ℝ) (P : ℝ → ℝ) :
    lblDressed y μ Λ P = lblWith (dressedPhoton μ Λ P) y := by
  unfold lblDressed lblWith
  congr 2
  funext q
  rw [reg₃_eq]
  unfold photonFactor dressedPhoton photon₃ photonSum
  ring

/-- At fixed regulators the function next to `P` is bounded. -/
private theorem abs_reg_mul_piHat_le {μ Λ c s : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (hc : 0 ≤ c)
    (hs : 0 ≤ s) : |reg μ Λ s * piHatTwo (c * s)| ≤ Λ ^ 2 * c := by
  rcases hs.eq_or_lt with rfl | hs0
  · simp only [reg, zero_mul, abs_zero]
    positivity
  have hΛ := hμ.trans_le h
  have h1 : reg μ Λ s * s ≤ Λ ^ 2 := by
    unfold reg
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc', div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos hs0 hs0) (pow_pos hμ 2), mul_pos hs0 (pow_pos hμ 2),
      mul_pos (pow_pos hΛ 2) (pow_pos hΛ 2), mul_pos (mul_pos hs0 (pow_pos hΛ 2)) (pow_pos hΛ 2),
      mul_pos (mul_pos (pow_pos hΛ 2) (pow_pos hΛ 2)) (pow_pos hμ 2),
      mul_pos (mul_pos hs0 (pow_pos hΛ 2)) (pow_pos hμ 2)]
  have r0 := reg_nonneg hμ h hs0
  have p0 := LeptonInt.piHatTwo_nonneg (mul_nonneg hc hs)
  have p1 := LeptonInt.piHatTwo_le_div (mul_nonneg hc hs)
  rw [abs_of_nonneg (mul_nonneg r0 p0)]
  calc _ ≤ reg μ Λ s * (c * s) := by
        gcongr
        linarith [mul_nonneg hc hs]
    _ = reg μ Λ s * s * c := by ring
    _ ≤ _ := by gcongr

private theorem photonE_mem {μ Λ s : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (hs : 0 ≤ s) :
    0 ≤ photonE μ Λ s ∧ photonE μ Λ s ≤ 1 / (s + μ ^ 2) := by
  have hΛ := hμ.trans_le h
  unfold photonE
  refine ⟨sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by gcongr)), ?_⟩
  exact sub_le_self _ (by positivity)

/-- **The regularized value as a Euclidean integral** over two four-momenta, with the photon
function `dressedPhoton`; this is the form of the 12-term integral which the parametric integrals
produce. -/
theorem lblDressed_eq_euclid {y μ Λ c : ℝ} (hy : 0 < y) (hμ : 0 < μ) (h : μ ≤ Λ) (hc : 0 ≤ c) :
    lblDressed y μ Λ (fun s => piHatTwo (c * s)) = -(1 / (3072 * Real.pi ^ 4 * y)) *
      ∫ k, euclidWith (dressedPhoton μ Λ fun s => piHatTwo (c * s)) y k := by
  rw [lblDressed_eq_lblWith]
  have mP : Measurable fun s => piHatTwo (c * s) := measurable_piHatTwo.comp (by fun_prop)
  have mR := measurable_reg μ Λ
  refine (euclid_eq_lblWith (γ := fun _ => μ) (C := 3 * (Λ ^ 2 * c)) hy (fun _ => hμ) ?_ ?_
    ?_).symm
  · have mE : Measurable (photonE μ Λ) := by unfold photonE; fun_prop
    have a0 : Measurable fun s : ℝ × ℝ × ℝ => s.1 := by fun_prop
    have a1 : Measurable fun s : ℝ × ℝ × ℝ => s.2.1 := by fun_prop
    have a2 : Measurable fun s : ℝ × ℝ × ℝ => s.2.2 := by fun_prop
    exact (((mE.comp a0).mul (mE.comp a1)).mul (mE.comp a2)).mul
      ((((mR.comp a0).mul (mP.comp a0)).add ((mR.comp a1).mul (mP.comp a1))).add
        ((mR.comp a2).mul (mP.comp a2)))
  · intro a b c
    unfold dressedPhoton
    ring
  · intro s₀ s₁ s₂ h0 h1 h2
    obtain ⟨p0, q0⟩ := photonE_mem hμ h h0
    obtain ⟨p1, q1⟩ := photonE_mem hμ h h1
    obtain ⟨p2, q2⟩ := photonE_mem hμ h h2
    have b0 := abs_reg_mul_piHat_le hμ h hc h0
    have b1 := abs_reg_mul_piHat_le hμ h hc h1
    have b2 := abs_reg_mul_piHat_le hμ h hc h2
    have b := abs_add_three (reg μ Λ s₀ * piHatTwo (c * s₀)) (reg μ Λ s₁ * piHatTwo (c * s₁))
      (reg μ Λ s₂ * piHatTwo (c * s₂))
    have e : poles (fun _ => μ) s₀ s₁ s₂ =
        1 / (s₀ + μ ^ 2) * (1 / (s₁ + μ ^ 2)) * (1 / (s₂ + μ ^ 2)) := by
      unfold poles
      field_simp
    unfold dressedPhoton
    rw [abs_mul, abs_of_nonneg (by positivity), e, mul_comm]
    gcongr
    linarith

/-! ### The photon limit -/

/-- The bound of a sum over the photons of a slowly growing function. -/
theorem abs_photonSum_le_grow {P : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hP : ∀ s, 0 < s → |P s| ≤ D * (1 + s) ^ (1 / 8 : ℝ)) {q : ℝ × ℝ × ℝ} (hq : q ∈ domain) :
    |photonSum P q| ≤ 6 * D * grow (1 / 8) q.1 q.2.1 := by
  have h := abs_photonSum_le (P := P) (D := 2 * D * grow (1 / 8) q.1 q.2.1) hq fun s hs hsq => by
    refine (hP s hs).trans ?_
    have k : (1 + s) ^ (1 / 8 : ℝ) ≤ 2 * grow (1 / 8) q.1 q.2.1 := by
      unfold grow
      calc (1 + s) ^ (1 / 8 : ℝ) ≤ (2 * (1 + q.1 ^ 2 + q.2.1 ^ 2)) ^ (1 / 8 : ℝ) := by
            gcongr
            linarith
        _ = 2 ^ (1 / 8 : ℝ) * (1 + q.1 ^ 2 + q.2.1 ^ 2) ^ (1 / 8 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 ^ (1 : ℝ) * (1 + q.1 ^ 2 + q.2.1 ^ 2) ^ (1 / 8 : ℝ) := by
            gcongr
            · norm_num
            · norm_num
        _ = _ := by rw [Real.rpow_one]
    calc _ ≤ D * (2 * grow (1 / 8) q.1 q.2.1) := by gcongr
      _ = _ := by ring
  linarith

private theorem eventually_reg : ∀ᶠ r : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < r.1 ∧ r.1 ≤ r.2 := by
  have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ ∧ μ ≤ 1 :=
    Filter.Eventually.filter_mono le_rfl (Ioc_mem_nhdsGT one_pos)
  filter_upwards [h1.prod_mk (eventually_ge_atTop (1 : ℝ))] with r h
  exact ⟨h.1.1, h.1.2.trans h.2⟩

private theorem abs_reg_le_one {μ Λ s : ℝ} (hμ : 0 < μ) (h : μ ≤ Λ) (hs : 0 < s) :
    |reg μ Λ s| ≤ 1 := by
  rw [abs_of_nonneg (reg_nonneg hμ h hs)]
  exact reg_le_one hs

/-- At fixed photon regulators the regularized integral converges absolutely. -/
theorem integrableOn_lblDressed {y μ Λ : ℝ} (hy : 0 < y) (hμ : 0 < μ) (h : μ ≤ Λ) {P : ℝ → ℝ}
    (hPm : Measurable P) {D : ℝ} (hD : 0 ≤ D)
    (hP : ∀ s, 0 < s → |P s| ≤ D * (1 + s) ^ (1 / 8 : ℝ)) :
    IntegrableOn (fun q => integrand y q *
      (reg₃ μ Λ q * photonSum (fun s => reg μ Λ s * P s) q)) domain := by
  have m3 : Measurable (reg₃ μ Λ) := (((measurable_reg _ _).comp (by fun_prop)).mul
    ((measurable_reg _ _).comp (by fun_prop))).mul ((measurable_reg _ _).comp measurable_thirdSq)
  refine integrableOn_integrand_mul hy
    (m3.mul (measurable_photonSum ((measurable_reg _ _).mul hPm)))
    (D := 6 * D) fun q hq => ?_
  have h3 : |reg₃ μ Λ q| ≤ 1 := by
    unfold reg₃
    exact abs_mul_le_one (abs_mul_le_one (abs_reg_le_one hμ h (pow_pos hq.1 2))
      (abs_reg_le_one hμ h (pow_pos hq.2.1 2)))
      (abs_reg_le_one hμ h (thirdSq_pos hq.1 hq.2.1 hq.2.2.1))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans
    (abs_photonSum_le_grow hD (fun s hs => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_reg_le_one hμ h hs)).trans (hP s hs)) hq)

/-- **Removal of the photon regulators** in the light-by-light integral with a slowly growing
function `P` in one photon, by dominated convergence. -/
theorem tendsto_lblDressed {y : ℝ} (hy : 0 < y) {P : ℝ → ℝ} (hPm : Measurable P) {D : ℝ}
    (hD : 0 ≤ D) (hP : ∀ s, 0 < s → |P s| ≤ D * (1 + s) ^ (1 / 8 : ℝ)) :
    Tendsto (fun r : ℝ × ℝ => lblDressed y r.1 r.2 P) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (1 / (24 * Real.pi) * ∫ q in domain, integrand y q * photonSum P q)) := by
  have hint : IntegrableOn (fun q => integrand y q * (6 * D * grow (1 / 8) q.1 q.2.1)) domain :=
    integrableOn_integrand_mul hy ((measurable_grow _).const_mul _) (D := 6 * D) fun q _ => by
      rw [abs_of_nonneg]
      have : 0 ≤ grow (1 / 8) q.1 q.2.1 := by unfold grow; positivity
      positivity
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖integrand y q * (6 * D * grow (1 / 8) q.1 q.2.1)‖) ?_ ?_ hint.norm ?_)
  · refine Eventually.of_forall fun r => ?_
    refine (integrableOn_lblMaster hy).aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable ?_)
    have m3 : Measurable (reg₃ r.1 r.2) := (((measurable_reg _ _).comp (by fun_prop)).mul
      ((measurable_reg _ _).comp (by fun_prop))).mul ((measurable_reg _ _).comp measurable_thirdSq)
    exact m3.mul (measurable_photonSum ((measurable_reg _ _).mul hPm))
  · filter_upwards [eventually_reg] with r hr
    refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
    have a1 := abs_reg_le_one hr.1 hr.2 (pow_pos hq.1 2)
    have a2 := abs_reg_le_one hr.1 hr.2 (pow_pos hq.2.1 2)
    have a3 := abs_reg_le_one hr.1 hr.2 (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)
    have h3 : |reg₃ r.1 r.2 q| ≤ 1 := by
      unfold reg₃
      exact abs_mul_le_one (abs_mul_le_one a1 a2) a3
    have hS := abs_photonSum_le_grow (P := fun s => reg r.1 r.2 s * P s) hD (fun s hs => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_reg_le_one hr.1 hr.2 hs)).trans
        (hP s hs)) hq
    rw [norm_mul, norm_mul, norm_mul (integrand y q) (6 * D * _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (integrand y q))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (abs_nonneg _) h3).trans hS).trans (le_abs_self _)
  · refine ae_restrict_of_forall_mem measurableSet_domain fun q hq => ?_
    have l1 := tendsto_reg (pow_pos hq.1 2)
    have l2 := tendsto_reg (pow_pos hq.2.1 2)
    have l3 := tendsto_reg (thirdSq_pos hq.1 hq.2.1 hq.2.2.1)
    have h := (((l1.mul l2).mul l3).mul (((l1.mul_const (P (q.1 ^ 2))).add
      (l2.mul_const (P (q.2.1 ^ 2)))).add
      (l3.mul_const (P (thirdSq q.1 q.2.1 q.2.2))))).const_mul (integrand y q)
    simp only [one_mul] at h
    exact h

private theorem abs_piHat_le_rpow {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    |piHatTwo (c * s)| ≤ 8 / 3 * (1 + c) ^ (1 / 8 : ℝ) * (1 + s) ^ (1 / 8 : ℝ) := by
  have h0 := mul_nonneg hc hs.le
  rw [abs_of_nonneg (LeptonInt.piHatTwo_nonneg h0)]
  refine (piHatTwo_le_rpow h0).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  nlinarith

/-- The Pauli–Villars sum over the fermion in the vacuum polarization can be taken in the function
of the photon momentum. -/
theorem pvValue_setIVaFlavour {m μ Λ M M₁ M₂ : ℝ} (hm : 0 < m) (hμ : 0 < μ) (h : μ ≤ Λ)
    (hM : 0 < M) (h1 : 0 < M₁) (h2 : 0 < M₂) :
    pvValue m (fun μ' Λ' N => setIVaFlavour m μ' Λ' M N) μ Λ M₁ M₂ =
      lblDressed (m / M) (μ / M) (Λ / M) fun s => piHatTwo (M ^ 2 / m ^ 2 * s) +
        pvC₁ m M₁ M₂ * piHatTwo (M ^ 2 / M₁ ^ 2 * s) +
        pvC₂ m M₁ M₂ * piHatTwo (M ^ 2 / M₂ ^ 2 * s) := by
  have iN : ∀ N, 0 < N → IntegrableOn (fun q => integrand (m / M) q * (reg₃ (μ / M) (Λ / M) q *
      photonSum (fun s => reg (μ / M) (Λ / M) s * piHatTwo (M ^ 2 / N ^ 2 * s)) q)) domain :=
    fun N hN => integrableOn_lblDressed (by positivity) (by positivity) (by gcongr)
      (P := fun s => piHatTwo (M ^ 2 / N ^ 2 * s)) (measurable_piHatTwo.comp (by fun_prop))
      (D := 8 / 3 * (1 + M ^ 2 / N ^ 2) ^ (1 / 8 : ℝ)) (by positivity)
      fun s hs => abs_piHat_le_rpow (by positivity) hs
  have i1 := (iN M₁ h1).const_mul (pvC₁ m M₁ M₂)
  have i2 := (iN M₂ h2).const_mul (pvC₂ m M₁ M₂)
  have i12 := i1.add i2
  simp only [pvValue, setIVaFlavour, lblDressed]
  rw [mul_left_comm, mul_left_comm (pvC₂ m M₁ M₂), add_assoc, ← mul_add, ← mul_add,
    ← integral_const_mul, ← integral_const_mul (pvC₂ m M₁ M₂), ← integral_add i1 i2]
  refine congrArg _ ((integral_add (iN m hm) i12).symm.trans (integral_congr_ae
    (Eventually.of_forall fun q => ?_)))
  simp only [photonSum, Pi.add_apply]
  ring

/-- The value without photon regulators, in units of the electron mass. -/
noncomputable def setIVaLimit (m M N : ℝ) : ℝ :=
  1 / (24 * Real.pi) * ∫ q in domain,
    elKernel (m / M) q * photonSum (fun s => piHatTwo (m ^ 2 / N ^ 2 * s)) q

/-- From units of the loop mass to units of the electron mass. -/
private theorem setIVaLimit_eq {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (N : ℝ) :
    1 / (24 * Real.pi) * ∫ q in domain, integrand (m / M) q *
      photonSum (fun s => piHatTwo (M ^ 2 / N ^ 2 * s)) q = setIVaLimit m M N := by
  rw [setIntegral_integrand_eq (by positivity : 0 < m / M)]
  unfold setIVaLimit
  have k : ∀ q : ℝ × ℝ × ℝ, photonSum (fun s => piHatTwo (M ^ 2 / N ^ 2 * s)) (dil (m / M) q) =
      photonSum (fun s => piHatTwo (m ^ 2 / N ^ 2 * s)) q := fun q => by
    have t : thirdSq (m / M * q.1) (m / M * q.2.1) q.2.2 =
        (m / M) ^ 2 * thirdSq q.1 q.2.1 q.2.2 := by unfold thirdSq; ring
    have c : ∀ s : ℝ, M ^ 2 / N ^ 2 * ((m / M) ^ 2 * s) = m ^ 2 / N ^ 2 * s := fun s => by
      rw [← mul_assoc]
      congr 1
      field_simp
    simp only [photonSum, dil, t, mul_pow, c]
  simp only [k]

private theorem tendsto_div_regulators {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r : ℝ × ℝ => (r.1 / M, r.2 / M)) (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝[>] 0 ×ˢ atTop) := by
  have h1 : Tendsto (fun x : ℝ => x / M) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ => x / M) (𝓝 0) (𝓝 (0 / M)) := tendsto_id.div_const M
      rw [zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_pos hx hM
  exact (h1.comp tendsto_fst).prodMk ((tendsto_id.atTop_div_const hM).comp tendsto_snd)

/-- The photon limit at fixed masses of the two closed loops. -/
theorem tendsto_setIVaFlavour {m M N : ℝ} (hm : 0 < m) (hM : 0 < M) (hN : 0 < N) :
    Tendsto (fun r : ℝ × ℝ => setIVaFlavour m r.1 r.2 M N) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (setIVaLimit m M N)) := by
  have hy : 0 < m / M := by positivity
  have hc : 0 ≤ M ^ 2 / N ^ 2 := by positivity
  have hD : 0 ≤ 8 / 3 * (1 + M ^ 2 / N ^ 2) ^ (1 / 8 : ℝ) := by positivity
  rw [← setIVaLimit_eq hm hM]
  unfold setIVaFlavour
  generalize M ^ 2 / N ^ 2 = c at *
  generalize m / M = y at *
  have hP : Measurable fun s => piHatTwo (c * s) := measurable_piHatTwo.comp (by fun_prop)
  have h1 := tendsto_lblDressed hy hP hD fun s hs => abs_piHat_le_rpow hc hs
  have h2 := h1.comp (tendsto_div_regulators hM)
  simpa only [Function.comp_def] using h2

/-! ### The heavy fermions -/

/-- The integral of the light-by-light integrand in units of the electron mass against a slowly
growing function: it is `O(y)` with `y` the inverse of the loop mass, and so are its logarithmic
differences. -/
theorem exists_elForm_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ × ℝ × ℝ → ℝ) (D : ℝ), Measurable ρ →
    0 ≤ D → (∀ q ∈ domain, |ρ q| ≤ D * grow (1 / 8) q.1 q.2.1) →
    (∀ y : ℝ, 0 < y → y ≤ 1 → IntegrableOn (fun q => elKernel y q * ρ q) domain ∧
      |∫ q in domain, elKernel y q * ρ q| ≤ C * D * y) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
      |(∫ q in domain, elKernel b q * ρ q) - ∫ q in domain, elKernel a q * ρ q| ≤
        C * D * Real.log (b / a) * (a + b) := by
  obtain ⟨C, hC, h⟩ := exists_elKernel_bound
  have T0 := majTotal_nonneg
  refine ⟨C * majTotal, by positivity, fun ρ D hρ hD hb => ?_⟩
  -- a function bounded by the majorant, times `ρ`
  have key : ∀ (f F : ℝ × ℝ × ℝ → ℝ), (∀ q ∈ domain, |f q| * grow (1 / 8) q.1 q.2.1 ≤ F q) →
      ∀ q ∈ domain, ‖f q * ρ q‖ ≤ D * F q := by
    intro f F hf q hq
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ |f q| * (D * grow (1 / 8) q.1 q.2.1) := by gcongr; exact hb q hq
      _ = D * (|f q| * grow (1 / 8) q.1 q.2.1) := by ring
      _ ≤ _ := by gcongr; exact hf q hq
  have hI : ∀ y : ℝ, 0 < y → y ≤ 1 → IntegrableOn (fun q => elKernel y q * ρ q) domain := by
    intro y hy hy1
    refine Integrable.mono' (((integrableOn_elMaj hy).const_mul C).const_mul D)
      ((measurable_elKernel y hy).mul hρ.aestronglyMeasurable) ?_
    exact ae_restrict_of_forall_mem measurableSet_domain
      (key _ (fun q => C * elMaj y q) fun q hq => (h q hq).1 y hy hy1)
  refine ⟨fun y hy hy1 => ⟨hI y hy hy1, ?_⟩, fun a b ha hab hb1 => ?_⟩
  · refine (norm_integral_le_of_norm_le (G := ℝ)
      (((integrableOn_elMaj hy).const_mul C).const_mul D)
      (ae_restrict_of_forall_mem measurableSet_domain
        (key _ (fun q => C * elMaj y q) fun q hq => (h q hq).1 y hy hy1))).trans_eq ?_
    rw [integral_const_mul, integral_const_mul, integral_elMaj hy]
    ring
  · have hb0 := ha.trans_le hab
    rw [← integral_sub (hI b hb0 hb1) (hI a ha (hab.trans hb1))]
    simp only [← sub_mul]
    have iM := (integrableOn_elMaj ha).add (integrableOn_elMaj hb0)
    refine (norm_integral_le_of_norm_le (G := ℝ)
      ((iM.const_mul (C * Real.log (b / a))).const_mul D)
      (ae_restrict_of_forall_mem measurableSet_domain
        (key (fun q => elKernel b q - elKernel a q) _ fun q hq =>
          (h q hq).2 a b ha hab hb1))).trans_eq ?_
    rw [integral_const_mul, integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (integrableOn_elMaj ha) (integrableOn_elMaj hb0), integral_elMaj ha,
      integral_elMaj hb0]
    ring

private theorem photonSum_add (P P' : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    photonSum (fun s => P s + P' s) q = photonSum P q + photonSum P' q := by
  unfold photonSum; ring

/-- **Decoupling of the regulator fermions** in both closed loops, without photon regulators. -/
theorem exists_setIVaLimit_bound {m : ℝ} (hm : 0 < m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ R M₁ M₂ : ℝ, m ≤ R → R < M₁ → R < M₂ → M₁ ≠ M₂ →
      |pvValue m (fun _ _ M => pvValue m (fun _ _ N => setIVaLimit m M N) 0 0 M₁ M₂) 0 0 M₁ M₂ -
        a1EightSetIVa| ≤ C * ((m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) + m / R) := by
  obtain ⟨C, hC, h⟩ := exists_elForm_bound
  refine ⟨384 * C, by positivity, fun R M₁ M₂ hR h1 h2 hne => ?_⟩
  have R0 : 0 < R := hm.trans_le hR
  have M0 : ∀ {M}, R < M → 0 < M := fun hM => R0.trans hM
  have hp : 0 < 24 * Real.pi := by positivity
  set e : ℝ := (m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) with he
  have e0 : 0 ≤ e := by positivity
  have e1 : e ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
    rw [div_le_one (by positivity)]
    gcongr
  -- the weights
  let P₀ : ℝ → ℝ := piHatTwo
  let P₁ : ℝ → ℝ := pvPiHat m M₁ M₂
  have mP₀ : Measurable (photonSum P₀) := measurable_photonSum measurable_piHatTwo
  have mP₁ : Measurable (photonSum P₁) := measurable_photonSum (measurable_pvPiHat _ _ _)
  have b0 : ∀ q ∈ domain, |photonSum P₀ q| ≤ 24 * grow (1 / 8) q.1 q.2.1 := fun q hq => by
    have k := abs_photonSum_piHat_le zero_le_one hq
    simp only [one_mul] at k
    refine k.trans ?_
    have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := by unfold grow; positivity
    have : (1 + 2 * 1 : ℝ) ^ (1 / 8 : ℝ) ≤ 3 := by
      calc (1 + 2 * 1 : ℝ) ^ (1 / 8 : ℝ) ≤ (1 + 2 * 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := by rw [Real.rpow_one]; norm_num
    gcongr
    linarith
  have b1 : ∀ q ∈ domain, |photonSum P₁ q| ≤ 72 * e * grow (1 / 8) q.1 q.2.1 := fun q hq => by
    have k := abs_photonSum_le_grow (P := P₁) (D := 12 * e) (by positivity) (fun s hs => by
      refine (abs_pvPiHat_le hm hR h1 h2 hne hs).trans ?_
      rw [← mul_assoc]
      gcongr
      linarith) hq
    linarith
  have bT : ∀ q ∈ domain, |photonSum P₀ q + photonSum P₁ q| ≤ 96 * grow (1 / 8) q.1 q.2.1 := by
    intro q hq
    have g0 : 0 ≤ grow (1 / 8) q.1 q.2.1 := by unfold grow; positivity
    have := mul_le_mul_of_nonneg_right e1 g0
    linarith [abs_add_le (photonSum P₀ q) (photonSum P₁ q), b0 q hq, b1 q hq]
  have H0 := (h _ 24 mP₀ (by norm_num) b0).1
  have H1 := (h _ (72 * e) mP₁ (by positivity) b1).1
  have HT := h _ 96 (mP₀.add mP₁) (by norm_num) bT
  -- the inner sum at a fixed mass of the light-by-light loop
  have inner : ∀ M, 0 < M → m ≤ M →
      pvValue m (fun _ _ N => setIVaLimit m M N) 0 0 M₁ M₂ = 1 / (24 * Real.pi) *
        ∫ q in domain, elKernel (m / M) q * (photonSum P₀ q + photonSum P₁ q) := by
    intro M hM hmM
    have y0 : 0 < m / M := by positivity
    have y1 : m / M ≤ 1 := (div_le_one hM).2 hmM
    have iN : ∀ N, 0 < N → IntegrableOn (fun q => elKernel (m / M) q *
        photonSum (fun s => piHatTwo (m ^ 2 / N ^ 2 * s)) q) domain := fun N hN =>
      ((h _ (8 * (1 + 2 * (m ^ 2 / N ^ 2)) ^ (1 / 8 : ℝ))
        (measurable_photonSum (measurable_piHatTwo.comp (by fun_prop))) (by positivity)
        fun q hq => abs_photonSum_piHat_le (by positivity) hq).1 _ y0 y1).1
    have i1 := (iN M₁ (M0 h1)).const_mul (pvC₁ m M₁ M₂)
    have i2 := (iN M₂ (M0 h2)).const_mul (pvC₂ m M₁ M₂)
    have i12 := i1.add i2
    simp only [pvValue, setIVaLimit]
    rw [mul_left_comm, mul_left_comm (pvC₂ m M₁ M₂), add_assoc, ← mul_add, ← mul_add,
      ← integral_const_mul, ← integral_const_mul (pvC₂ m M₁ M₂), ← integral_add i1 i2]
    refine congrArg _ ((integral_add (iN m hm) i12).symm.trans (integral_congr_ae
      (Eventually.of_forall fun q => ?_)))
    simp only [photonSum, P₀, P₁, pvPiHat, div_self (pow_pos hm 2).ne', one_mul, Pi.add_apply]
    ring
  let B : ℝ → ℝ := fun M => ∫ q in domain, elKernel (m / M) q * (photonSum P₀ q + photonSum P₁ q)
  have hy : ∀ M, R < M → 0 < m / M ∧ m / M ≤ m / R ∧ m / M ≤ 1 := fun M hM => by
    have := M0 hM
    refine ⟨by positivity, by gcongr, (div_le_one this).2 (hR.trans hM.le)⟩
  have hPV : |pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂| ≤ 2 * (192 * C * (m / R)) := by
    refine pv_combination_le hm hR (fun M hM => ?_) (fun a b ha hab => ?_) h1 h2 hne
    · obtain ⟨y0, y1, y2⟩ := hy M hM
      refine ((HT.1 _ y0 y2).2).trans ?_
      have := mul_le_mul_of_nonneg_left y1 hC
      have : 0 ≤ C * (m / R) := by positivity
      linarith
    · obtain ⟨y0, y1, y2⟩ := hy a ha
      obtain ⟨z0, z1, z2⟩ := hy b (ha.trans hab)
      have a0 := M0 ha
      have l0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div a0).2 hab.le)
      have k := HT.2 (m / b) (m / a) z0 (by gcongr) y2
      have er : m / a / (m / b) = b / a := by
        have := a0.trans hab
        field_simp
      rw [er] at k
      rw [abs_sub_comm]
      refine k.trans ?_
      calc C * 96 * Real.log (b / a) * (m / b + m / a)
          ≤ C * 96 * Real.log (b / a) * (m / R + m / R) := by gcongr
        _ = _ := by ring
  have hS : |∫ q in domain, elKernel 1 q * photonSum P₁ q| ≤ 72 * C * e := by
    have := (H1 1 one_pos le_rfl).2
    linarith
  have hsplit : B m = (∫ q in domain, integrand 1 q * photonSum piHatTwo q) +
      ∫ q in domain, elKernel 1 q * photonSum P₁ q := by
    have y1 := H0 1 one_pos le_rfl
    have y2 := H1 1 one_pos le_rfl
    simp only [B, div_self hm.ne', mul_add]
    rw [integral_add y1.1 y2.1]
    simp only [elKernel_one, P₀]
  have hV : pvValue m (fun _ _ M => pvValue m (fun _ _ N => setIVaLimit m M N) 0 0 M₁ M₂) 0 0
      M₁ M₂ - a1EightSetIVa = 1 / (24 * Real.pi) *
        ((∫ q in domain, elKernel 1 q * photonSum P₁ q) +
          (pvC₁ m M₁ M₂ * B M₁ + pvC₂ m M₁ M₂ * B M₂)) := by
    have i0 := inner m hm le_rfl
    have i1 := inner M₁ (M0 h1) (hR.trans h1.le)
    have i2 := inner M₂ (M0 h2) (hR.trans h2.le)
    change pvValue m _ 0 0 M₁ M₂ = 1 / (24 * Real.pi) * B m at i0
    change pvValue m _ 0 0 M₁ M₂ = 1 / (24 * Real.pi) * B M₁ at i1
    change pvValue m _ 0 0 M₁ M₂ = 1 / (24 * Real.pi) * B M₂ at i2
    rw [pvValue, i0, i1, i2, hsplit, a1EightSetIVa]
    ring
  have hp1 : 1 / (24 * Real.pi) ≤ 1 := by
    rw [div_le_one hp]
    linarith [Real.pi_gt_three]
  rw [hV, abs_mul, abs_of_pos (by positivity)]
  have mR : 0 ≤ C * (m / R) := by positivity
  have me : 0 ≤ C * e := by positivity
  calc _ ≤ 1 * (72 * C * e + 2 * (192 * C * (m / R))) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add hS hPV)
    _ ≤ _ := by linarith

/-- **The limit of all regulators.** The regularized value of the light-by-light loop with a vacuum
polarization in one photon, with the Pauli–Villars sums in both closed loops, tends to
`a1EightSetIVa`: first the photon regulators are removed at fixed regulator masses, then these
masses, which only have to be distinct, tend to infinity. -/
theorem regLimitPV_a1EightSetIVa {m : ℝ} (hm : 0 < m) :
    RegLimitPV a1EightSetIVa (setIVaValue m) := by
  intro η hη
  have hη₂ := half_pos hη
  obtain ⟨C, hC, hb⟩ := exists_setIVaLimit_bound hm
  have hlim : Tendsto (fun R : ℝ => C * ((m ^ 2 / R ^ 2) ^ (1 / 8 : ℝ) + m / R)) atTop (𝓝 0) := by
    have k1 : Tendsto (fun R : ℝ => m ^ 2 / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have k2 := k1.rpow_const (p := (1 / 8 : ℝ)) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at k2
    have k3 : Tendsto (fun R : ℝ => m / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (k2.add k3).const_mul C
  obtain ⟨R, hR, hRm⟩ := ((hlim.eventually_lt_const hη₂).and (eventually_ge_atTop m)).exists
  refine ⟨R, fun M₁ M₂ h1 h2 hne => ?_⟩
  have hM₁ : 0 < M₁ := hm.trans (hRm.trans_lt h1)
  have hM₂ : 0 < M₂ := hm.trans (hRm.trans_lt h2)
  let L := pvValue m (fun _ _ M => pvValue m (fun _ _ N => setIVaLimit m M N) 0 0 M₁ M₂) 0 0 M₁ M₂
  have hL : |L - a1EightSetIVa| < η / 2 := (hb R M₁ M₂ hRm h1 h2 hne).trans_lt hR
  have hin : ∀ M, 0 < M → Tendsto (fun r : ℝ × ℝ =>
      pvValue m (fun μ Λ N => setIVaFlavour m μ Λ M N) r.1 r.2 M₁ M₂) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (pvValue m (fun _ _ N => setIVaLimit m M N) 0 0 M₁ M₂)) := fun M hM =>
    ((tendsto_setIVaFlavour hm hM hm).add
      ((tendsto_setIVaFlavour hm hM hM₁).const_mul _)).add
      ((tendsto_setIVaFlavour hm hM hM₂).const_mul _)
  have hPV : Tendsto (fun r : ℝ × ℝ => setIVaValue m r.1 r.2 M₁ M₂) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) :=
    ((hin m hm).add ((hin M₁ hM₁).const_mul _)).add ((hin M₂ hM₂).const_mul _)
  obtain ⟨⟨δ, Λ₀⟩, ⟨hδ, _⟩, hrect⟩ := ((nhdsGT_basis (0 : ℝ)).prod atTop_basis_Ioi).eventually_iff.1
    (Metric.tendsto_nhds.1 hPV (η / 2) hη₂)
  refine ⟨δ, hδ, Λ₀, fun mγ Λ hmγ hmγδ hΛ => ?_⟩
  have hmem : (mγ, Λ) ∈ Set.Ioo 0 δ ×ˢ Set.Ioi Λ₀ := ⟨⟨hmγ, hmγδ⟩, hΛ⟩
  have hph : |setIVaValue m mγ Λ M₁ M₂ - L| < η / 2 := by
    simpa only [Real.dist_eq] using hrect hmem
  calc _ ≤ |setIVaValue m mγ Λ M₁ M₂ - L| + |L - a1EightSetIVa| := abs_sub_le _ _ _
    _ < η := by linarith

end QED.TotalProof.Lbl

end
