/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.ChainLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the subtracted polarization in QED-dev to the chain moments

Unit electron mass. This starts at the scalar outer functional, downstream of
the four-dimensional matrix amplitude and the form-factor projection.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology QED.Chain QED.Chain.ChainB
open QED.TwoLoop.UnitVPLink QED.Chain.HeavyVP QED.WickModel QED.Polylog

namespace QED.ChainPilot

/-- The normalized outer functional. The factor e^(2n) is left on the right. -/
theorem chain_outer_eq (n : ℕ) {e M₁ M₂ c₁ c₂ mγ Λ : ℝ} (h1 : 1 < M₁) (h2 : 1 < M₂)
    (hpv1 : 1 + c₁ + c₂ = 0) (hpv2 : 1 ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) :
    (4 * π ^ 2) ^ (n + 1) * outerF2 (fun s =>
        (heavyPi e 1 M₁ M₂ c₁ c₂ s - heavyPi e 1 M₁ M₂ c₁ c₂ 0) ^ n *
          s ^ n * photonD mγ Λ s ^ (n + 1)) =
      e ^ (2 * n) * regMoment n mγ Λ M₁ M₂ := by
  have hpt : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) 1 →
      x ^ 2 * ((heavyPi e 1 M₁ M₂ c₁ c₂ (photonVar x) - heavyPi e 1 M₁ M₂ c₁ c₂ 0) ^ n *
        photonVar x ^ n * photonD mγ Λ (photonVar x) ^ (n + 1)) =
        (e ^ 2 / (4 * π ^ 2)) ^ n * regDensity n mγ Λ M₁ M₂ x := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    unfold heavyPi
    rw [flavourPi_sub_zero (heavyMass_ne_zero one_pos h1 h2)
        (photonVar_nonneg ⟨hx.1.le, hx.2⟩), sum_heavy_specJ h2 hpv1 hpv2,
        ← one_sub_mul_photonVar hx1, regDensity, mul_pow, mul_pow, pow_succ, pow_succ]
    ring
  unfold outerF2 regMoment
  rw [intervalIntegral.integral_congr_ae hpt, intervalIntegral.integral_const_mul,
    div_pow, pow_succ, pow_mul]
  have hπ := Real.pi_ne_zero
  field_simp

/-- The identity written with the project's actual one-loop vacuum polarization. -/
theorem chain_model_outer_eq (n : ℕ) (P : Params) (hm : P.m = 1)
    (h1 : 1 < P.M₁) (h2 : 1 < P.M₂) (hpv1 : 1 + P.c₁ + P.c₂ = 0)
    (hpv2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    (hδ : P.δ₃ = vacuumPolarizationLoop P 0) :
    (4 * π ^ 2) ^ (n + 1) * outerF2 (fun s =>
        (vacuumPolarizationLoop P s - P.δ₃) ^ n * s ^ n * photonD P.mγ P.Λ s ^ (n + 1)) =
      P.e ^ (2 * n) * regMoment n P.mγ P.Λ P.M₁ P.M₂ := by
  rw [hm] at hpv2
  rw [hδ, vacuumPolarizationLoop_eq_heavyPi, hm]
  exact chain_outer_eq n h1 h2 hpv1 hpv2

/-- The unit-charge, unit-mass outer functional. -/
noncomputable def outer (n : ℕ) (mγ Λ M₁ M₂ c₁ c₂ : ℝ) : ℝ :=
  (4 * π ^ 2) ^ (n + 1) * outerF2 (fun s =>
    (heavyPi 1 1 M₁ M₂ c₁ c₂ s - heavyPi 1 1 M₁ M₂ c₁ c₂ 0) ^ n *
      s ^ n * photonD mγ Λ s ^ (n + 1))

/-- Rectangular cutoffs from convergence along the product filter. -/
theorem joint_cutoffs (f : ℝ → ℝ → ℝ → ℝ → ℝ) (v₀ : ℝ) (h :
    Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.1.1 p.1.2 p.2.1 p.2.2)
      ((𝓝[>] 0 ×ˢ atTop) ×ˢ (atTop ×ˢ atTop)) (𝓝 v₀)) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ M₁ M₂ mγ Λ : ℝ,
      R < M₁ → R < M₂ → 0 < mγ → mγ < δ → L < Λ →
      |f mγ Λ M₁ M₂ - v₀| < η := by
  obtain ⟨a, ha, b, hb, hall⟩ := eventually_prod_iff.1
    (Metric.tendsto_nhds.1 h η hη)
  obtain ⟨u, hu, v, hv, ha'⟩ := eventually_prod_iff.1 ha
  obtain ⟨r, hr, t, ht, hb'⟩ := eventually_prod_iff.1 hb
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hu
  obtain ⟨L, hL⟩ := eventually_atTop.1 hv
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hr
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ht
  refine ⟨max R₁ R₂, δ, hδ, L, ?_⟩
  intro M₁ M₂ mγ Λ h1 h2 hγ hγ' hΛ
  rw [← Real.dist_eq]
  have hm := hb' (hR₁ M₁ ((le_max_left _ _).trans h1.le))
    (hR₂ M₂ ((le_max_right _ _).trans h2.le))
  have hg := ha' (hsub (show mγ ∈ Ioo 0 δ from ⟨hγ, hγ'⟩)) (hL Λ hΛ.le)
  exact hall hg hm

/-- Uniform even in the two photon cutoffs once both regulator fermions are heavy. -/
theorem chain_outer_limit (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ M₁ M₂ mγ Λ c₁ c₂ : ℝ,
      R < M₁ → R < M₂ → 0 < mγ → mγ < δ → L < Λ →
      1 + c₁ + c₂ = 0 → 1 ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      |outer n mγ Λ M₁ M₂ c₁ c₂ - moment n| < η := by
  obtain ⟨R, δ, hδ, L, h⟩ := joint_cutoffs (regMoment n) (moment n)
    (regMoment_tendsto n) η hη
  refine ⟨max 1 R, δ, hδ, L, ?_⟩
  intro M₁ M₂ mγ Λ c₁ c₂ h1 h2 hγ hγ' hΛ hpv1 hpv2
  rw [max_lt_iff] at h1 h2
  have he := chain_outer_eq n (e := 1) (mγ := mγ) (Λ := Λ) h1.1 h2.1 hpv1 hpv2
  rw [one_pow, one_mul] at he
  rw [outer, he]
  exact h M₁ M₂ mγ Λ h1.2 h2.2 hγ hγ' hΛ

/-- The normalized scalar outer limit for the eighth-order triple bubble. -/
theorem eight_outer_limit (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ M₁ M₂ mγ Λ c₁ c₂ : ℝ,
      R < M₁ → R < M₂ → 0 < mγ → mγ < δ → L < Λ →
      1 + c₁ + c₂ = 0 → 1 ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      |outer 3 mγ Λ M₁ M₂ c₁ c₂ - (151849 / 40824 + 32 / 63 * zeta3 - 2 / 45 * π ^ 4)| < η := by
  rw [← eight_chain_value.2]
  exact chain_outer_limit 3 η hη

/-- The normalized scalar outer limit for the tenth-order quadruple bubble. -/
theorem ten_outer_limit (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∃ δ > 0, ∃ L : ℝ, ∀ M₁ M₂ mγ Λ c₁ c₂ : ℝ,
      R < M₁ → R < M₂ → 0 < mγ → mγ < δ → L < Λ →
      1 + c₁ + c₂ = 0 → 1 ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      |outer 4 mγ Λ M₁ M₂ c₁ c₂ - (-3689383 / 656100 - 128 / 675 * zeta3 +
        64 / 9 * zeta5 - 21928 / 1403325 * π ^ 4)| < η := by
  rw [← ten_chain_value.2]
  exact chain_outer_limit 4 η hη

end QED.ChainPilot

end
