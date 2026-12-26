/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.ChainValues
public import QED.Chain.ChainBLimit
public import QED.Polylog.ParamHPL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli–Villars limits of equal-mass vacuum-polarization chains

The normalized scalar functional uses the project's one-loop photon function.
The proof works for every number of insertions with no condition on the ratio of
regulator masses. The passage from the joint Wick integrals to this functional
is a different problem.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology QED.Chain QED.Chain.ChainB
open QED.TwoLoop.UnitVPLink QED.Chain.HeavyVP QED.Polylog.ParamHPL

namespace QED.ChainPilot

/-- A uniform endpoint majorant, valid along the Euclidean photon curve. -/
theorem bubble_le_log {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    piHat (photonVar x) ≤ -log (1 - x) / 3 := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hs := (photonVar_pos hx).le
  set S := photonVar x
  have hc : ContinuousOn (fun t : ℝ => t * (1 - t) * log (1 + t * (1 - t) * S))
      (uIcc 0 1) := by
    refine (by fun_prop : ContinuousOn (fun t : ℝ => t * (1 - t)) (uIcc 0 1)).mul
      (ContinuousOn.log (by fun_prop) ?_)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    exact ne_of_gt (by linarith [mul_nonneg h hs] : 0 < 1 + t * (1 - t) * S)
  have hd : Continuous (fun t : ℝ => t * (1 - t) * -log (1 - x)) := by fun_prop
  have ha : ∫ t in (0 : ℝ)..1, t * (1 - t) * -log (1 - x) = -log (1 - x) / 6 := by
    have h := fun t (_ : t ∈ uIcc (0 : ℝ) 1) =>
      ((hasDerivAt_poly7 0 0 (-log (1 - x) / 2) (log (1 - x) / 3) 0 0 0 0 t).congr_deriv
        (by ring : _ = t * (1 - t) * -log (1 - x)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hd.intervalIntegrable 0 1)]
    ring
  have hl : ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + t * (1 - t) * S) ≤
      ∫ t in (0 : ℝ)..1, t * (1 - t) * -log (1 - x) := by
    refine intervalIntegral.integral_mono_on zero_le_one hc.intervalIntegrable
      (hd.intervalIntegrable 0 1) fun t ht => ?_
    have h : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    refine mul_le_mul_of_nonneg_left ?_ h
    rw [← log_inv]
    refine log_le_log (by linarith [mul_nonneg h hs]) ?_
    rw [← one_div, le_div_iff₀ hx1]
    have hS : (1 - x) * S = x ^ 2 := one_sub_mul_photonVar hx.2.ne
    have ht1 : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hxx : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
    calc
      _ = 1 - x + t * (1 - t) * ((1 - x) * S) := by ring
      _ ≤ 1 := by rw [hS]; nlinarith [mul_le_mul_of_nonneg_right ht1 (sq_nonneg x)]
  rw [ha] at hl
  unfold piHat
  linarith

/-- The dimensionless chain moment, with no regulators. -/
noncomputable def moment (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) * piHat (photonVar x) ^ n

theorem moment_integrable (n : ℕ) :
    IntervalIntegrable (fun x => (1 - x) * piHat (photonVar x) ^ n) volume 0 1 := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (integrableOn_abs_log_one_sub_pow_Ioo n)
  refine intervalIntegrable_of_bound ?_ h fun x hx => ?_
  · exact (measurable_const.sub measurable_id).mul
      ((measurable_comp_photonVar measurable_piHat).pow_const n)
  have hp := piHat_nonneg (photonVar_pos hx).le
  have hx1 := (sub_pos.mpr hx.2).le
  have hl : piHat (photonVar x) ≤ |log (1 - x)| := by
    linarith [bubble_le_log hx, neg_le_abs (log (1 - x)), abs_nonneg (log (1 - x))]
  rw [abs_of_nonneg (mul_nonneg hx1 (pow_nonneg hp n))]
  exact (mul_le_of_le_one_left (pow_nonneg hp n) (by linarith [hx.1])).trans
    (pow_le_pow_left₀ hp hl n)

/-- A sharper bound obtained by using both signs of the regulator correction. -/
theorem bubble_sum_bound {M₁ M₂ s : ℝ} (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) (hs : 0 ≤ s) :
    |jSum M₁ M₂ s| ≤ piHat s := by
  rw [jSum_eq_piHat_add hs, abs_le]
  constructor <;> linarith [neg_two_piHat_le_deltaM h1 h2 hs, (deltaM_bounds h1 h2 hs).2]

/-- Finite photon and fermion regulators, unit mass, normalized by the loop factors. -/
noncomputable def regDensity (n : ℕ) (mγ Λ M₁ M₂ x : ℝ) : ℝ :=
  (1 - x) * (photonVar x * photonD mγ Λ (photonVar x)) ^ (n + 1) *
    jSum M₁ M₂ (photonVar x) ^ n

noncomputable def regMoment (n : ℕ) (mγ Λ M₁ M₂ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, regDensity n mγ Λ M₁ M₂ x

theorem regDensity_measurable (n : ℕ) (mγ Λ M₁ M₂ : ℝ) :
    Measurable (regDensity n mγ Λ M₁ M₂) :=
  ((measurable_const.sub measurable_id).mul
    ((measurable_photonVar.mul (measurable_comp_photonVar
      (measurable_photonD mγ Λ))).pow_const (n + 1))).mul
        ((measurable_comp_photonVar (measurable_jSum M₁ M₂)).pow_const n)

theorem regDensity_bound (n : ℕ) {mγ Λ M₁ M₂ x : ℝ}
    (hγ : 0 < mγ) (hΛ : mγ ≤ Λ) (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    |regDensity n mγ Λ M₁ M₂ x| ≤ (1 - x) * piHat (photonVar x) ^ n := by
  have hx1 := (sub_pos.mpr hx.2).le
  have hs := (photonVar_pos hx).le
  obtain ⟨hd, hd'⟩ := photonD_bounds hγ hΛ hs
  rw [regDensity, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hd, abs_of_nonneg hx1]
  exact mul_le_mul (mul_le_of_le_one_right hx1 (pow_le_one₀ hd hd'))
    (pow_le_pow_left₀ (abs_nonneg _) (bubble_sum_bound h1 h2 hs) n)
    (pow_nonneg (abs_nonneg _) _) hx1

theorem regMoment_integrable (n : ℕ) {mγ Λ M₁ M₂ : ℝ} (hγ : 0 < mγ) (hΛ : mγ ≤ Λ)
    (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) :
    IntervalIntegrable (regDensity n mγ Λ M₁ M₂) volume 0 1 :=
  intervalIntegrable_of_bound (regDensity_measurable ..) (moment_integrable n)
    fun _ hx => regDensity_bound n hγ hΛ h1 h2 hx

theorem bubble_sum_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun M : ℝ × ℝ => jSum M.1 M.2 s) (atTop ×ˢ atTop) (𝓝 (piHat s)) := by
  have h := tendsto_of_abs_le_inv_sq (F := fun a b => deltaM a b s) (C := s / 15)
    fun _ _ h1 h2 => abs_deltaM_le h1 h2 hs
  have h' := h.const_add (piHat s)
  rw [add_zero] at h'
  exact h'.congr fun p => (jSum_eq_piHat_add hs).symm

/-- Even the joint four-regulator limit exists for this scalar functional. -/
theorem regMoment_tendsto (n : ℕ) :
    Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => regMoment n p.1.1 p.1.2 p.2.1 p.2.2)
      ((𝓝[>] 0 ×ˢ atTop) ×ˢ (atTop ×ˢ atTop)) (𝓝 (moment n)) := by
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
    have e1 : ∀ᶠ m in 𝓝[>] (0 : ℝ), m ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [e1.prod_inl atTop, (eventually_ge_atTop 1).prod_inr (𝓝[>] (0 : ℝ))]
      with p hp1 hp2
    exact ⟨hp1.1, hp1.2.le.trans hp2⟩
  have hev' : ∀ᶠ M : ℝ × ℝ in atTop ×ˢ atTop, 1 ≤ M.1 ∧ 1 ≤ M.2 :=
    ((eventually_ge_atTop 1).prod_inl atTop).and ((eventually_ge_atTop 1).prod_inr atTop)
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by simp [ae_iff, measure_singleton]
  unfold regMoment moment
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => (1 - x) * piHat (photonVar x) ^ n) ?_ ?_ (moment_integrable n) ?_
  · exact Eventually.of_forall fun p => (regDensity_measurable ..).aestronglyMeasurable
  · filter_upwards [hev.prod_inl _, hev'.prod_inr _] with p hp hM
    filter_upwards [hne] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.norm_eq_abs]
    exact regDensity_bound n hp.1 hp.2 hM.1 hM.2 ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  · filter_upwards [hne] with x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    have hs := photonVar_pos (x := x) ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    have hd := ((tendsto_mul_photonD hs).pow (n + 1)).const_mul (1 - x)
    rw [one_pow, mul_one] at hd
    exact (hd.comp tendsto_fst).mul (((bubble_sum_tendsto hs.le).pow n).comp tendsto_snd)

end QED.ChainPilot

end
