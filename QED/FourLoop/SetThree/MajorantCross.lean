/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.MajorantCDom
public import QED.FourLoop.SetThree.MajorantJDom
public import QED.ChainProof.SetEOpen
public import QED.ChainProof.SetERegContBare
import QED.ThreeLoopE.SetECtDensCont
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The three-loop vertex density with logarithms of the photon parameters

`crossB ctDens d a` is the density of the three-loop vertex without electron loops in the parameters
`a = (a₀, a₁, a₂)` of the three photons, with its counterterms, in dimension `d`.

* `crossB_photonLog_dominated`: `∏ i, (1 + |log aᵢ|)` times the norm of the density has one
  integrable majorant for all irrational `d` in an interval `(4, 4 + r)`.
* `crossB_four_photonLog_integrable`: the same product is integrable at `d = 4`.
* `tendsto_integral_mul_crossB`: weights that are bounded by a constant times
  `∏ i, (1 + |log aᵢ|)` and converge at almost every point can be taken to the limit in the integral
  against the density at `d = 4`.
-/

public section

open MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.ThreeLoopE
open QED.ChainProof.SetECrossDom QED.ChainProof.SetECrossMaj
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree

/-- **The densities of the finite sum are dominated with the logarithms.** -/
theorem crossSum_photonLog_dom : (sumLogW (crossSum termB termG)).Dom :=
  crossSum_logW_dom (cSharp_logW_dom continuousAt_const) (jSharp_logW_dom continuousAt_const)

/-- **One integrable majorant of the three-loop vertex density times the logarithms** of the three
photon parameters, for all irrational `d ∈ (4, 4 + r)`. -/
theorem crossB_photonLog_dominated :
    ∃ r > 0, ∃ Q : (Fin 3 → ℝ) → ℝ, IntegrableOn Q (orth (Fin 3)) ∧
      ∀ᵐ a ∂volume.restrict (orth (Fin 3)), ∀ d : ℝ, Irr (d : ℂ) → 4 < d → d < 4 + r →
        photonLog a * ‖crossB ctDens d a‖ ≤ Q a := by
  obtain ⟨r, hr, Q, hQ, b⟩ := crossSum_photonLog_dom.phDom
  obtain ⟨s, hs, e⟩ := crossEq_of_letters letterIds_closed
  refine ⟨min r s, lt_min hr hs, Q, hQ, ?_⟩
  filter_upwards [b, e] with a b e d hd h1 h2
  have h3 := min_le_left r s
  have h4 := min_le_right r s
  have h5 := b d h1 (by linarith)
  rwa [sumLogW_val, norm_mul, Complex.norm_real, Real.norm_of_nonneg (photonLog_pos a).le,
    ← e d hd h1 (by linarith)] at h5

/-- The majorant also bounds the density at `d = 4`. -/
theorem crossB_four_photonLog_le : ∃ Q : (Fin 3 → ℝ) → ℝ, IntegrableOn Q (orth (Fin 3)) ∧
    ∀ᵐ a ∂volume.restrict (orth (Fin 3)), photonLog a * ‖crossB ctDens 4 a‖ ≤ Q a := by
  obtain ⟨r, hr, Q, hQ, b⟩ := crossB_photonLog_dominated
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [b, ae_restrict_mem measurableSet_orth] with a b ha
  have t := (tendsto_crossB tendsto_ctDens_irrNearNeg a ha).norm.const_mul (photonLog a)
  refine le_of_tendsto t ((eventually_dim hr).mono ?_)
  rintro ε ⟨d, e, hd, h1, h2⟩
  rw [e]
  exact b d hd h1 h2

theorem measurable_crossB_four : Measurable (crossB ctDens 4) := by
  have h := measurable_crossB (d := ((4 : ℝ) : ℂ)) (measurable_ctDens ((4 : ℝ) : ℂ))
  simpa using h

/-- **The three-loop vertex density at `d = 4` is integrable with the logarithms** of the three
photon parameters. -/
theorem crossB_four_photonLog_integrable :
    IntegrableOn (fun a => photonLog a * ‖crossB ctDens 4 a‖) (orth (Fin 3)) := by
  obtain ⟨Q, hQ, b⟩ := crossB_four_photonLog_le
  refine Integrable.mono' hQ
    (measurable_photonLog.mul measurable_crossB_four.norm).aestronglyMeasurable ?_
  filter_upwards [b] with a b
  rwa [Real.norm_of_nonneg (mul_nonneg (photonLog_pos a).le (norm_nonneg _))]

/-- One logarithm is at most the product. -/
theorem one_add_log_le_photonLog {p : ℕ} (a : Fin p → ℝ) (i : Fin p) :
    1 + |Real.log (a i)| ≤ photonLog a := by
  rw [photonLog, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  refine le_mul_of_one_le_right (by positivity) ?_
  induction Finset.univ.erase i using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _)) ih

/-- **The density at `d = 4` against a weight with logarithmic growth** in one photon parameter is
integrable. -/
theorem crossB_four_log_integrable (i : Fin 3) :
    IntegrableOn (fun a => (1 + |Real.log (a i)|) * ‖crossB ctDens 4 a‖) (orth (Fin 3)) := by
  have m : Measurable fun a : Fin 3 → ℝ => 1 + |Real.log (a i)| := measurable_const.add
    (by simpa only [Real.norm_eq_abs, Function.comp_apply] using
      (Real.measurable_log.comp (measurable_pi_apply i)).norm)
  refine Integrable.mono' crossB_four_photonLog_integrable
    (m.mul measurable_crossB_four.norm).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (one_add_log_le_photonLog a i) (norm_nonneg _)

/-- **The limit of the weights under the integral.** The weights `w j` are bounded by a constant
times the product of the logarithms, uniformly in `j`, and converge at almost every point. -/
theorem tendsto_integral_mul_crossB {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → (Fin 3 → ℝ) → ℝ} {W : (Fin 3 → ℝ) → ℝ} {C : ℝ}
    (hm : ∀ᶠ j in l, AEStronglyMeasurable (w j) (volume.restrict (orth (Fin 3))))
    (hb : ∀ᶠ j in l, ∀ᵐ a ∂volume.restrict (orth (Fin 3)), |w j a| ≤ C * photonLog a)
    (hl : ∀ᵐ a ∂volume.restrict (orth (Fin 3)), Tendsto (fun j => w j a) l (𝓝 (W a))) :
    Tendsto (fun j => ∫ a in orth (Fin 3), (w j a : ℂ) * crossB ctDens 4 a) l
      (𝓝 (∫ a in orth (Fin 3), (W a : ℂ) * crossB ctDens 4 a)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => C * (photonLog a * ‖crossB ctDens 4 a‖)) (hm.mono fun j h => ?_)
    (hb.mono fun j h => h.mono fun a h => ?_) (crossB_four_photonLog_integrable.const_mul C)
    (hl.mono fun a h => ?_)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h).mul
      measurable_crossB_four.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · exact ((Complex.continuous_ofReal.tendsto _).comp h).mul_const _

end QED.FourLoop.SetThree
