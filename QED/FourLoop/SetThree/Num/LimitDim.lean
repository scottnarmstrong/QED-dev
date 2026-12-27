/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Statement
import QED.FourLoop.SetThree.GroupNorm
import QED.FourLoop.SetThree.Num.LimitMass
import QED.ThreeLoopE.SetECtDensCont
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The function of the photon mass in dimension `d` and its limit at `d = 4`

* `integrableOn_massSum_dim`: for `d` in `Dims` near `4` the integral in `massiveAt d T` converges
  absolutely, for all `T ≥ 0`.
* `tendstoUniformlyOn_massive_complex`: the complex number of which `massiveAt d T` is the real part
  tends to `massive T`, uniformly for `T ≥ 0`. In particular its imaginary part tends to `0`.
* `dimLimit`: `massiveAt d` tends to `massive`, uniformly on `[0, ∞)`.
-/

public section

open MeasureTheory Filter Topology Set
open QED.ThreeLoopE QED.DimReg QED.DimReg.DilVal
open QED.ThreeLoopE.SetEShp (setEConst continuousAt_setEConst)
open QED.ChainProof.SetECrossDom

namespace QED.FourLoop.SetThree.Num

theorem massSum_nonneg (T : ℝ) (a : Fin 3 → ℝ) : 0 ≤ massSum T a :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem massSum_le {T : ℝ} (hT : 0 ≤ T) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    massSum T a ≤ 3 := by
  have h : massSum T a ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hT (mem_orth.1 ha i).le))
  simpa using h

theorem measurable_massSum (T : ℝ) : Measurable (massSum T) := by
  unfold massSum; fun_prop

/-- The formula of `massiveAt` at `d = 4`, before the real part is taken. -/
theorem massive_eq_complex (T : ℝ) : (massive T : ℂ) =
    setEConst 4 * ∫ a in orth (Fin 3), (massSum T a : ℂ) * crossB ctDens 4 a := by
  rw [massive, Complex.ofReal_mul, constantIII_eq, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_orth fun a ha => ?_
  simp only [Complex.ofReal_mul, ofReal_densityIII ha]

private theorem measurable_dens (d : ℂ) : Measurable (crossB ctDens d) :=
  measurable_crossB (measurable_ctDens d)

private theorem integrable_weight {f : (Fin 3 → ℝ) → ℂ} (hf : IntegrableOn f (orth (Fin 3))) {T : ℝ}
    (hT : 0 ≤ T) : IntegrableOn (fun a => (massSum T a : ℂ) * f a) (orth (Fin 3)) := by
  refine (hf.norm.const_mul 3).mono' ((Complex.measurable_ofReal.comp
    (measurable_massSum T)).aestronglyMeasurable.mul hf.1)
    ((ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (massSum_nonneg T a)]
  exact mul_le_mul_of_nonneg_right (massSum_le hT ha) (norm_nonneg _)

/-- What holds for all irrational `d` in an interval `(4, 4 + r)` holds along `toFour`. -/
private theorem eventually_dim {r : ℝ} (hr : 0 < r) {p : ℝ → Prop}
    (h : ∀ d : ℝ, TwoLoopSESector.Irr (d : ℂ) → 4 < d → d < 4 + r → p d) :
    ∀ᶠ d : ℝ in toFour, p d := by
  have h1 : ∀ᶠ d : ℝ in 𝓝 4, d < 4 + r := gt_mem_nhds (by linarith)
  filter_upwards [nhdsWithin_le_nhds h1, toFour_dims] with d h1 h2
  exact h _ (fun q hq => h2.2.2 ⟨q, by exact_mod_cast hq.symm⟩) h2.1 h1

/-- The variable `ε = (4 - d) / 2` of the three-loop part. -/
private theorem tendsto_eps :
    Tendsto (fun d : ℝ => (((4 - d) / 2 : ℝ) : ℂ)) toFour irrNearNeg := by
  refine tendsto_map.comp (tendsto_nhdsWithin_iff.2 ⟨?_, toFour_dims.mono fun d h => ⟨?_, ?_⟩⟩)
  · have h : Tendsto (fun d : ℝ => (4 - d) / 2) (𝓝 4) (𝓝 ((4 - 4) / 2)) :=
      (by fun_prop : Continuous fun d : ℝ => (4 - d) / 2).tendsto 4
    rw [sub_self, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  · linarith [h.1]
  · rw [show 4 - 2 * ((4 - d) / 2) = d by ring]
    exact h.2.2

/-- For `d` near `4` the integral of the density in dimension `d` converges absolutely. -/
theorem integrableOn_crossB_dim :
    ∀ᶠ d : ℝ in toFour, IntegrableOn (crossB ctDens d) (orth (Fin 3)) := by
  obtain ⟨r, hr, Q, hQ, h⟩ := crossDominated_ctDens.dom
  exact eventually_dim (p := fun d : ℝ => IntegrableOn (crossB ctDens d) (orth (Fin 3)) volume) hr
    fun d h1 h2 h3 => hQ.mono' (measurable_dens d).aestronglyMeasurable
      (h.mono fun a ha => ha d h1 h2 h3)

/-- For `d` near `4` the integral in `massiveAt d T` converges absolutely, for all `T ≥ 0`. -/
theorem integrableOn_massSum_dim : ∀ᶠ d : ℝ in toFour, ∀ T : ℝ, 0 ≤ T → IntegrableOn
    (fun a => (massSum T a : ℂ) * crossB ctDens d a) (orth (Fin 3)) :=
  integrableOn_crossB_dim.mono fun _ h _ hT => integrable_weight h hT

/-- With the constants, the density in dimension `d` tends to the density at `d = 4` in the mean. -/
private theorem tendsto_mean : Tendsto (fun d : ℝ => ∫ a in orth (Fin 3),
    ‖setEConst 4 * crossB ctDens 4 a - setEConst d * crossB ctDens d a‖)
    toFour (𝓝 0) := by
  obtain ⟨r, hr, Q, hQ, h⟩ := crossDominated_ctDens.dom
  have hd : Tendsto (fun d : ℝ => (d : ℂ)) toFour (𝓝 4) := by
    exact_mod_cast (Complex.continuous_ofReal.tendsto 4).mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun d : ℝ => setEConst d) toFour (𝓝 (setEConst 4)) :=
    continuousAt_setEConst.tendsto.comp hd
  have h4 : IntegrableOn (crossB ctDens 4) (orth (Fin 3)) :=
    integrableOn_densityIII.ofReal.congr
      ((ae_restrict_mem measurableSet_orth).mono fun a ha => ofReal_densityIII ha)
  have hb : ∀ᶠ d : ℝ in toFour, ‖setEConst d‖ ≤ ‖setEConst 4‖ + 1 :=
    (hk.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hq : ∀ᶠ d : ℝ in toFour, ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
      ‖crossB ctDens d a‖ ≤ Q a :=
    eventually_dim (p := fun d : ℝ => ∀ᵐ a ∂volume.restrict (orth (Fin 3)),
      ‖crossB ctDens d a‖ ≤ Q a) hr fun d h1 h2 h3 => h.mono fun a ha => ha d h1 h2 h3
  have k := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (orth (Fin 3))) (l := toFour)
    (F := fun (d : ℝ) a =>
      ‖setEConst 4 * crossB ctDens 4 a - setEConst d * crossB ctDens d a‖)
    (f := fun _ => 0)
    (fun a => ‖setEConst 4‖ * ‖crossB ctDens 4 a‖ + (‖setEConst 4‖ + 1) * Q a)
    (.of_forall fun d => (((measurable_dens 4).const_mul _).sub
      ((measurable_dens _).const_mul _)).norm.aestronglyMeasurable) ?_
    ((h4.norm.const_mul _).add (hQ.const_mul _)) ?_
  · simpa using k
  · filter_upwards [hb, hq] with d h1 h2
    filter_upwards [h2] with a h2
    rw [norm_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) _
  · filter_upwards [crossDominated_ctDens.cont] with a ha
    have ha : Tendsto (fun d : ℝ => crossB ctDens d a) toFour (𝓝 (crossB ctDens 4 a)) :=
      (ha.comp tendsto_eps).congr fun d => by
        rw [Function.comp_apply]
        congr 1
        push_cast
        ring
    have := ((tendsto_const_nhds (x := setEConst 4 * crossB ctDens 4 a)).sub (hk.mul ha)).norm
    simpa using this

/-- **The limit `d → 4` before the real part is taken**, uniformly for `T ≥ 0`. -/
theorem tendstoUniformlyOn_massive_complex :
    TendstoUniformlyOn (fun (d T : ℝ) =>
        setEConst d * ∫ a in orth (Fin 3), (massSum T a : ℂ) * crossB ctDens d a)
      (fun T => (massive T : ℂ)) toFour (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have h4 : IntegrableOn (crossB ctDens 4) (orth (Fin 3)) :=
    integrableOn_densityIII.ofReal.congr
      ((ae_restrict_mem measurableSet_orth).mono fun a ha => ofReal_densityIII ha)
  have h := tendsto_mean.const_mul 3
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hη, integrableOn_crossB_dim] with d h1 h2 T hT
  refine lt_of_le_of_lt ?_ h1
  have hT : 0 ≤ T := hT
  have k4 := (h4.const_mul (setEConst 4)).sub (h2.const_mul (setEConst d))
  rw [massive_eq_complex, dist_eq_norm, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_weight h4 hT).const_mul _)
      ((integrable_weight h2 hT).const_mul _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (k4.norm.const_mul 3)
    ((ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
  rw [mul_left_comm, mul_left_comm (setEConst d), ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (massSum_nonneg T a)]
  exact mul_le_mul_of_nonneg_right (massSum_le hT ha) (norm_nonneg _)

/-- **Step I2, the limit `d → 4`**, uniformly for `T ≥ 0`. -/
theorem dimLimit : DimLimit := by
  have h := tendstoUniformlyOn_massive_complex
  rw [Metric.tendstoUniformlyOn_iff] at h
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => (h η hη).mono fun d h T hT => ?_
  refine lt_of_le_of_lt ?_ (h T hT)
  rw [Real.dist_eq, dist_eq_norm, massiveAt]
  refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.ofReal_re]

end QED.FourLoop.SetThree.Num

end
