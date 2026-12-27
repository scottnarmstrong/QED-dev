/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Statement
import QED.FourLoop.SetThree.GroupNorm
import QED.FourLoop.SetThree.Num.LimitLaplace
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Group III as an integral over the squared mass of a photon: proofs

* `dispersion`: the coefficient of group III is the integral of `rho v * massive (4 / (1 - v²))`
  over `v` in `(0, 1)`, and this integral converges absolutely.
* `massive_holo`: `massive` is the restriction of a function that is holomorphic for `Re T > 0`.
* `massiveRegular`: `massive` is continuous on `[0, ∞)`, real-analytic on `(0, ∞)`, tends to `0` at
  infinity, and has the value `3 * a1SixSetE` at `0`.
-/

public section

open MeasureTheory Filter Topology Set
open QED.ThreeLoopE QED.DimReg.DilVal
open QED.TwoLoop.VPUnit (rho)

namespace QED.FourLoop.SetThree.Num

theorem integrableOn_densityIII : IntegrableOn densityIII (orth (Fin 3)) := by
  have h := integrableOn_mul_densityIII (w := fun _ => 1) (C := 1) aestronglyMeasurable_const
    fun a _ => by simpa using one_le_photonLog a
  simpa using h

private theorem ae_pos (i : Fin 3) : ∀ᵐ a ∂volume.restrict (orth (Fin 3)), 0 < a i :=
  (ae_restrict_mem measurableSet_orth).mono fun _ ha => mem_orth.1 ha i

theorem integrableOn_massSum {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun a => massSum T a * densityIII a) (orth (Fin 3)) := by
  simp only [massSum, Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ =>
    integrable_laplace (measurable_pi_apply i) (ae_pos i) integrableOn_densityIII hT

private theorem massive_eq {T : ℝ} (hT : 0 ≤ T) : massive T =
    constantIII * ∑ i, ∫ a in orth (Fin 3), Real.exp (-(T * a i)) * densityIII a := by
  simp only [massive, massSum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ =>
    integrable_laplace (measurable_pi_apply i) (ae_pos i) integrableOn_densityIII hT]

/-! ### The properties of the function -/

theorem continuousOn_massive : ContinuousOn massive (Ici 0) :=
  (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_laplace
    (measurable_pi_apply i) (ae_pos i) integrableOn_densityIII)).congr fun _ h => massive_eq h

theorem tendsto_massive : Tendsto massive atTop (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ fun i _ => tendsto_laplace
    (measurable_pi_apply i) (ae_pos i) integrableOn_densityIII).const_mul constantIII
  rw [Finset.sum_const_zero, mul_zero] at h
  exact h.congr' ((eventually_ge_atTop 0).mono fun _ h => (massive_eq h).symm)

theorem analyticOnNhd_massive : AnalyticOnNhd ℝ massive (Ioi 0) := by
  have h : AnalyticOnNhd ℝ (fun T => constantIII * ∑ i : Fin 3,
      ∫ a in orth (Fin 3), Real.exp (-(T * a i)) * densityIII a) (Ioi 0) :=
    analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_laplace
      (measurable_pi_apply i) (ae_pos i) integrableOn_densityIII)
  exact h.congr isOpen_Ioi fun _ h => (massive_eq (le_of_lt h)).symm

/-- **The function is holomorphic for `Re T > 0`**: it is the restriction of a function which is
differentiable at all complex numbers with positive real part. -/
theorem massive_holo : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧
    ∀ T : ℝ, 0 < T → G T = massive T := by
  refine ⟨fun z => constantIII * ∑ i : Fin 3,
      ∫ a in orth (Fin 3), Complex.exp (-(z * a i)) * densityIII a,
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ => differentiableOn_laplace
      (measurable_pi_apply i) (ae_pos i) integrableOn_densityIII), fun T hT => ?_⟩
  rw [massive_eq hT.le]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_complex_ofReal]
  push_cast
  rfl

/-- **The value at mass zero** is three times the coefficient of the three-loop vertex. -/
theorem massive_zero : massive 0 = 3 * QED.ThreeLoop.a1SixSetE := by
  have e (a : Fin 3 → ℝ) : massSum 0 a = 3 := by simp [massSum]
  simp only [massive, e]
  rw [integral_const_mul, ← constantIII_mul_integral]
  ring

/-! ### The dressed photon -/

private theorem integrable_pair (i : Fin 3) :
    Integrable (fun p : (Fin 3 → ℝ) × ℝ =>
      rho p.2 * Real.exp (-(4 / (1 - p.2 ^ 2) * p.1 i)) * densityIII p.1)
      ((volume.restrict (orth (Fin 3))).prod (volume.restrict (Ioc 0 1))) := by
  have hm : Measurable fun p : (Fin 3 → ℝ) × ℝ =>
      rho p.2 * Real.exp (-(4 / (1 - p.2 ^ 2) * p.1 i)) * densityIII p.1 :=
    (measurable_vpWeight_integrand.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_densityIII.comp measurable_fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_pos i] with a ha
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_vpWeight ha)).mul_const _
  · refine (integrableOn_vpWeight_mul i).norm.congr ?_
    filter_upwards [ae_pos i] with a ha
    rw [norm_mul, Real.norm_of_nonneg (vpWeight_nonneg ha), vpWeight,
      intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    rw [norm_mul, Real.norm_of_nonneg (vpWeight_integrand ha (Ioc_subset_Icc_self hv)).1]

private theorem mass_nonneg {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) : 0 ≤ 4 / (1 - v ^ 2) :=
  div_nonneg (by norm_num) (sub_nonneg.2 (pow_le_one₀ hv.1.le hv.2))

private theorem rho_massive {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) :
    rho v * massive (4 / (1 - v ^ 2)) = constantIII * ∑ i, ∫ a in orth (Fin 3),
      rho v * Real.exp (-(4 / (1 - v ^ 2) * a i)) * densityIII a := by
  simp only [mul_assoc (rho v), integral_const_mul]
  rw [massive_eq (mass_nonneg hv), ← Finset.mul_sum]
  ring

/-- The integral in `coefficientIII_eq_integral` converges absolutely. -/
theorem integrableOn_rho_massive : IntegrableOn (fun v : ℝ =>
    rho v * massive (4 / (1 - v ^ 2))) (Ioo 0 1) := by
  refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
  refine ((integrable_finsetSum Finset.univ fun i _ =>
    (integrable_pair i).integral_prod_right).const_mul constantIII).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [rho_massive hv]

/-- **Group III as an integral over the mass of the photon.** The variable `v` is the velocity of
the pair of electrons in the vacuum polarization, and `4 / (1 - v ^ 2)` is its squared mass. -/
theorem coefficientIII_eq_integral : coefficientIII = ∫ v in Ioo (0 : ℝ) 1,
    rho v * massive (4 / (1 - v ^ 2)) := by
  have h (i : Fin 3) : ∫ a in orth (Fin 3), vpWeight (a i) * densityIII a =
      ∫ v in Ioc (0 : ℝ) 1, ∫ a in orth (Fin 3),
        rho v * Real.exp (-(4 / (1 - v ^ 2) * a i)) * densityIII a := by
    rw [← integral_integral_swap (integrable_pair i)]
    refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [vpWeight]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const]
  rw [← integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioc fun v hv =>
    rho_massive hv, integral_const_mul,
    integral_finsetSum _ fun i _ => (integrable_pair i).integral_prod_right,
    coefficientIII_eq_sum]
  simp only [h]

/-- **Step I1, the integral over the squared mass.** -/
theorem dispersion : Dispersion := ⟨integrableOn_rho_massive, coefficientIII_eq_integral⟩

/-- **Step I1, the properties of the function.** -/
theorem massiveRegular : MassiveRegular where
  continuousOn := continuousOn_massive
  analytic := analyticOnNhd_massive
  tendsto := tendsto_massive
  zero := massive_zero

end QED.FourLoop.SetThree.Num

end
