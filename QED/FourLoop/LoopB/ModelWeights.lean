/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkModel
public import QED.FourLoop.LoopB.PathElectron
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Group IV(b): powers of the bounds of single lines are integrable

* `elecWeight_path`: **the bound of the electron line on the path has the properties
  `ElecWeight`**;
* `photFac small s`: the inverse square of a photon momentum, for small or for large momenta, with
  the additional growth `s`;
* `integrable_outerFac`, `integrable_photFac_small`, `integrable_photFac_large`,
  `integrable_loopFac`: the powers `θ⁻¹` of the factors are integrable, for `θ` in an interval.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.LoopB.Link

/-- **The electron line on the path.** -/
theorem elecWeight_path : ElecWeight pathElec where
  measurable := measurable_pathElec
  nonneg := pathElec_nonneg
  large := ⟨4 / 3, pathElec_large⟩
  small _ hn _ hθ := pathElec_small hn hθ

/-- The factor of a photon, for small or for large momenta. -/
noncomputable def photFac (small : Bool) (s : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  if decide (‖v‖ < 1) = small then ‖v‖ ^ (-2 : ℤ) * (1 + ‖v‖) ^ s else 0

theorem photFac_add (s : ℝ) (v : Fin 4 → ℝ) :
    ‖v‖ ^ (-2 : ℤ) * (1 + ‖v‖) ^ s = photFac true s v + photFac false s v := by
  by_cases h : ‖v‖ < 1 <;> simp [photFac, h]

theorem measurable_photFac (b : Bool) (s : ℝ) : Measurable (photFac b s) := by
  have h : MeasurableSet {v : Fin 4 → ℝ | decide (‖v‖ < 1) = b} := by
    cases b
    · simpa using measurableSet_le measurable_const measurable_norm
    · simpa using measurableSet_lt measurable_norm measurable_const
  unfold photFac
  exact Measurable.ite h (by fun_prop) measurable_const

theorem photFac_nonneg (b : Bool) (s : ℝ) (v : Fin 4 → ℝ) : 0 ≤ photFac b s v := by
  unfold photFac
  split_ifs <;> positivity

theorem measurable_outerFac {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) (n : ℕ) :
    Measurable (outerFac e n) := by
  have := he.measurable
  unfold outerFac
  fun_prop

theorem outerFac_nonneg {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) (n : ℕ) (v : Fin 4 → ℝ) :
    0 ≤ outerFac e n v := by
  have := he.nonneg v
  unfold outerFac
  positivity

theorem measurable_loopFac (u : ℕ) : Measurable (loopFac u) := by
  unfold loopFac
  split_ifs <;> fun_prop

theorem loopFac_nonneg (u : ℕ) (v : Fin 4 → ℝ) : 0 ≤ loopFac u v := by
  unfold loopFac
  split_ifs <;> positivity

/-! ### Integrability -/

/-- A function that decays with a power above `4` for large momenta is integrable there. -/
theorem integrableOn_large {f : (Fin 4 → ℝ) → ℝ} (hf : Measurable f) {C r θ : ℝ} (hθ : 0 < θ)
    (hr : θ < r / 4) (h0 : ∀ v, 0 ≤ f v) (h : ∀ v, 1 ≤ ‖v‖ → f v ≤ C * (1 + ‖v‖) ^ (-r)) :
    IntegrableOn (fun v => f v ^ θ⁻¹) {v | ‖v‖ < 1}ᶜ := by
  have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
    measurable_const
  have h4 : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < r * θ⁻¹ := by
    rw [Module.finrank_fin_fun, ← div_eq_mul_inv, lt_div_iff₀ hθ]
    push_cast
    linarith
  refine Integrable.mono' ((integrable_one_add_norm (μ := volume) h4).const_mul
    ((max C 0) ^ θ⁻¹)).integrableOn (hf.pow_const _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hm.compl).2 (.of_forall fun v hv => ?_)
  have hv1 : 1 ≤ ‖v‖ := not_lt.1 hv
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 v) _)]
  have h5 : f v ≤ max C 0 * (1 + ‖v‖) ^ (-r) :=
    (h v hv1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine (Real.rpow_le_rpow (h0 v) h5 (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (le_max_right _ _) (by positivity), ← Real.rpow_mul (by positivity), neg_mul]

theorem integrable_split {f : (Fin 4 → ℝ) → ℝ} (h1 : IntegrableOn f {v | ‖v‖ < 1})
    (h2 : IntegrableOn f {v | ‖v‖ < 1}ᶜ) : Integrable f := by
  rw [← integrableOn_univ, ← Set.union_compl_self {v : Fin 4 → ℝ | ‖v‖ < 1}]
  exact h1.union h2

/-- For large momenta a power of the length is a power of `1 + ‖v‖`. -/
theorem zpow_neg_two_le {v : Fin 4 → ℝ} (hv : 1 ≤ ‖v‖) :
    ‖v‖ ^ (-2 : ℤ) ≤ 4 * (1 + ‖v‖) ^ (-2 : ℝ) := by
  have h0 : 0 < ‖v‖ := by linarith
  rw [Real.rpow_neg (by positivity), zpow_neg, show ‖v‖ ^ (2 : ℤ) = ‖v‖ ^ 2 from zpow_ofNat _ 2,
    show (1 + ‖v‖) ^ (2 : ℝ) = (1 + ‖v‖) ^ 2 from Real.rpow_ofNat _ 2, ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **An outer photon with its electron.** -/
theorem integrable_outerFac {e : (Fin 4 → ℝ) → ℝ} (he : ElecWeight e) {n : ℕ} (hn : n ≤ 3) {θ : ℝ}
    (h1 : need n < θ) (h2 : θ < (4 - n - slack) / 4) :
    Integrable fun v => outerFac e n v ^ θ⁻¹ := by
  have hθ : 0 < θ := by
    have h3 : (3 - n : ℝ) / 4 < θ := (le_max_left _ _).trans_lt h1
    have : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    linarith
  have hs : 0 ≤ slack := by norm_num [slack]
  have hm := measurable_outerFac he n
  refine integrable_split ?_ ?_
  · refine Integrable.mono' ((he.small n hn θ h1).const_mul (((2 : ℝ) ^ slack) ^ θ⁻¹))
      (hm.pow_const _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (measurableSet_lt measurable_norm measurable_const)).2
      (.of_forall fun v hv => ?_)
    have hv1 : ‖v‖ < 1 := hv
    have hp : 0 ≤ ‖v‖ ^ n * ‖v‖ ^ (-2 : ℤ) * e v := mul_nonneg (by positivity) (he.nonneg v)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (outerFac_nonneg he n v) _),
      ← Real.mul_rpow (by positivity) hp]
    refine Real.rpow_le_rpow (outerFac_nonneg he n v) ?_ (by positivity)
    rw [outerFac, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) hs) hp
  · obtain ⟨C, hC⟩ := he.large
    refine integrableOn_large (C := 16 * max C 0) hm hθ h2 (outerFac_nonneg he n) fun v hv => ?_
    have h3 : 0 < 1 + ‖v‖ := by positivity
    have h4 : ‖v‖ ^ n ≤ (1 + ‖v‖) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
    have h5 := zpow_neg_two_le hv
    have h6 : e v ≤ max C 0 * (4 * (1 + ‖v‖) ^ (-2 : ℝ)) :=
      (hC v hv).trans (mul_le_mul (le_max_left _ _) h5 (by positivity) (le_max_right _ _))
    have h7 := he.nonneg v
    have h8 : 0 ≤ max C 0 := le_max_right _ _
    calc outerFac e n v ≤ (1 + ‖v‖) ^ (n : ℝ) * (4 * (1 + ‖v‖) ^ (-2 : ℝ)) *
          (max C 0 * (4 * (1 + ‖v‖) ^ (-2 : ℝ))) * (1 + ‖v‖) ^ slack := by
          unfold outerFac
          gcongr
      _ = 16 * max C 0 * ((1 + ‖v‖) ^ (n : ℝ) * (1 + ‖v‖) ^ (-2 : ℝ) * (1 + ‖v‖) ^ (-2 : ℝ) *
          (1 + ‖v‖) ^ slack) := by ring
      _ = _ := by
          rw [← Real.rpow_add h3, ← Real.rpow_add h3, ← Real.rpow_add h3]
          congr 2
          ring

/-- **A photon for small momenta.** -/
theorem integrable_photFac_small {s θ : ℝ} (hs : 0 ≤ s) (h : 1 / 2 < θ) :
    Integrable fun v => photFac true s v ^ θ⁻¹ := by
  have hθ : 0 < θ := by linarith
  have hm := measurable_photFac true s
  have hb : {v : Fin 4 → ℝ | ‖v‖ < 1} = Metric.ball 0 1 := by
    ext v
    simp
  refine integrable_split ?_ ?_
  · rw [hb]
    refine integrableOn_ball_of_norm_le_rpow (C := ((2 : ℝ) ^ s) ^ θ⁻¹) (α := 2 * θ⁻¹) (by simp)
      ?_ ?_ (hm.pow_const _).aestronglyMeasurable
    · rw [Module.finrank_fin_fun, ← div_eq_mul_inv, div_lt_iff₀ hθ]
      push_cast
      linarith
    · refine .of_forall fun v => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (photFac_nonneg _ _ v) _)]
      have h2 : photFac true s v ≤ (2 : ℝ) ^ s * ‖v‖ ^ (-2 : ℝ) := by
        unfold photFac
        split_ifs with h3
        · have h4 : ‖v‖ < 1 := by simpa using h3
          have h5 : ‖v‖ ^ (-2 : ℤ) = ‖v‖ ^ (-2 : ℝ) := by
            rw [← Real.rpow_intCast]
            norm_num
          rw [h5, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by linarith) hs) (by positivity)
        · positivity
      refine (Real.rpow_le_rpow (photFac_nonneg _ _ v) h2 (by positivity)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg v), neg_mul]
  · refine (integrableOn_zero).congr_fun (fun v hv => ?_)
      (measurableSet_lt measurable_norm measurable_const).compl
    have hv1 : ¬ ‖v‖ < 1 := hv
    simp [photFac, hv1, Real.zero_rpow (inv_ne_zero hθ.ne')]

/-- **A photon for large momenta.** -/
theorem integrable_photFac_large {s θ : ℝ} (hθ : 0 < θ) (h : θ < (2 - s) / 4) :
    Integrable fun v => photFac false s v ^ θ⁻¹ := by
  refine integrable_split ?_ ?_
  · refine (integrableOn_zero).congr_fun (fun v hv => ?_)
      (measurableSet_lt measurable_norm measurable_const)
    have hv1 : ‖v‖ < 1 := hv
    simp [photFac, hv1, Real.zero_rpow (inv_ne_zero hθ.ne')]
  · refine integrableOn_large (C := 4) (measurable_photFac _ _) hθ h (photFac_nonneg _ _)
      fun v hv => ?_
    have h3 : 0 < 1 + ‖v‖ := by positivity
    have h5 := zpow_neg_two_le hv
    simp only [photFac, not_lt.2 hv, decide_false, ite_true]
    calc _ ≤ 4 * (1 + ‖v‖) ^ (-2 : ℝ) * (1 + ‖v‖) ^ s := by gcongr
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add h3]
          congr 2
          ring

/-- **A line of the closed loop.** -/
theorem integrable_loopFac {u : ℕ} (hu : u ≠ 0) {θ : ℝ} (hθ : 0 < θ) (h : θ < (u - slack) / 4) :
    Integrable fun v => loopFac u v ^ θ⁻¹ := by
  have h4 : (Module.finrank ℝ (Fin 4 → ℝ) : ℝ) < (u - slack) * θ⁻¹ := by
    rw [Module.finrank_fin_fun, ← div_eq_mul_inv, lt_div_iff₀ hθ]
    push_cast
    linarith
  refine (integrable_one_add_norm (μ := volume) h4).congr (.of_forall fun v => ?_)
  simp only [loopFac, hu, ite_false]
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-! ### The factors with the exponent zero -/

theorem loopFac_le_one (u : ℕ) (v : Fin 4 → ℝ) : loopFac u v ≤ 1 := by
  unfold loopFac
  split_ifs with h
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg v])
      (by norm_num [slack]; linarith)

theorem photFac_large_le_one (v : Fin 4 → ℝ) : photFac false 0 v ≤ 1 := by
  unfold photFac
  split_ifs with h
  · have h1 : 1 ≤ ‖v‖ := by simpa using h
    rw [Real.rpow_zero, mul_one, zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ h1 (by norm_num))
  · exact zero_le_one

end QED.FourLoop.LoopB.Link

end
