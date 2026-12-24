/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7D1Linear
import all QED.ThreeLoopE.SetEMastersI7D1Linear

/-!
# Absolute integrability of the logarithmic chart of the I7 fiber

At almost every `b` the density `i7d1LinDensity` is absolutely integrable in its three variables.
The iterated integral therefore converges absolutely at each of its three stages.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace QED.ThreeLoopE

/-- A measurable function whose two signs have finite integrals is integrable. -/
private theorem i7Fib_integrable_of_signs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hF : Measurable F) (hp : (∫⁻ x, ENNReal.ofReal (1 * F x) ∂μ) ≠ ∞)
    (hn : (∫⁻ x, ENNReal.ofReal (-1 * F x) ∂μ) ≠ ∞) : Integrable F μ := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  refine (lintegral_mono (g := fun p => ENNReal.ofReal (1 * F p) + ENNReal.ofReal (-1 * F p))
    fun p => ?_).trans_lt ?_
  · dsimp only
    rw [Real.enorm_eq_ofReal_abs, one_mul, neg_one_mul]
    rcases le_total 0 (F p) with h | h
    · rw [abs_of_nonneg h]
      exact le_self_add
    · rw [abs_of_nonpos h]
      exact le_add_self
  · rw [lintegral_add_left (by fun_prop)]
    exact ENNReal.add_lt_top.2 ⟨hp.lt_top, hn.lt_top⟩

/-- The density of the chart, extended by zero outside its region. -/
private noncomputable def i7FibExt (b : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  (i7d1Region b).indicator (fun x => i7d1Jac b x.1 x.2.1 x.2.2 *
    i7FirstFiber b x.2.2⁻¹ ((b + x.2.2⁻¹) * x.2.1)
      (i7d1W b x.2.2⁻¹ ((b + x.2.2⁻¹) * x.2.1) x.1)) x

private theorem i7Fib_ext_measurable (b : ℝ) : Measurable (i7FibExt b) := by
  refine Measurable.indicator ?_ (i7d1_region_measurable b)
  unfold i7d1Jac i7d1W
  exact (by fun_prop : Measurable _).mul (i7d1_measurable_fiber (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop))

private theorem i7Fib_ext_lintegral {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫⁻ x, ENNReal.ofReal (c * i7FibExt b x) ∂(volume.restrict (Ioi (0 : ℝ))).prod
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioo 0 s,
        ENNReal.ofReal (c * i7FirstFiber b s u w) := by
  have hm : Measurable fun x => ENNReal.ofReal (c * i7FibExt b x) :=
    ((i7Fib_ext_measurable b).const_mul c).ennreal_ofReal
  have hf : Measurable fun x : ℝ × ℝ × ℝ => i7FirstFiber b x.1 x.2.1 x.2.2 :=
    i7d1_measurable_fiber measurable_const (by fun_prop) (by fun_prop) (by fun_prop)
  rw [i7d1_lintegral_chart hb (g := fun x => ENNReal.ofReal
    (c * i7FirstFiber b x.1 x.2.1 x.2.2)) (hf.const_mul c).ennreal_ofReal,
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [lintegral_prod (fun q : ℝ × ℝ => ENNReal.ofReal (c * i7FibExt b (a, q)))
    (hm.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (a, q))).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun V hV => ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  have hV0 : 0 < V := hV
  have hσ0 : 0 < σ := hσ
  dsimp only [i7FibExt, i7d1Pull]
  by_cases hx : (a, V, σ) ∈ i7d1Region b
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (by
      unfold i7d1Jac; positivity)]
    congr 1
    ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    simp

private theorem i7Fib_ext_eq {b a V : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) (hV : 0 < V)
    (h : V < a / b) {σ : ℝ} (hσ : σ ∈ Ioi (0 : ℝ)) :
    i7FibExt b (a, V, σ) = (Iio ((1 + V) / (a - b * V))).indicator (i7d1LinDensity b a V) σ := by
  have hd : 0 < a - b * V := by linarith [(lt_div_iff₀ hb.1).1 h]
  unfold i7FibExt
  by_cases hx : σ < (1 + V) / (a - b * V)
  · rw [indicator_of_mem (show σ ∈ Iio _ from hx), indicator_of_mem
      (show (a, V, σ) ∈ i7d1Region b from ⟨by linarith, (lt_div_iff₀ hd).1 hx⟩)]
    exact i7d1_lin_density_eq hb ha hV hσ
  · rw [indicator_of_notMem (show σ ∉ Iio _ from hx), indicator_of_notMem
      (show (a, V, σ) ∉ i7d1Region b from fun hh => hx ((lt_div_iff₀ hd).2 hh.2))]

/-- The innermost integral of the logarithmic chart. -/
@[expose] noncomputable def i7FibLin₁ (b a V : ℝ) : ℝ :=
  ∫ σ in Ioo 0 ((1 + V) / (a - b * V)), i7d1LinDensity b a V σ

/-- The two inner integrals of the logarithmic chart. -/
@[expose] noncomputable def i7FibLin₂ (b a : ℝ) : ℝ := ∫ V in Ioo 0 (a / b), i7FibLin₁ b a V

private theorem i7Fib_ext_inner {b a V : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hV : V ∈ Ioi (0 : ℝ)) : (∫ σ in Ioi (0 : ℝ), i7FibExt b (a, V, σ)) =
      (Iio (a / b)).indicator (i7FibLin₁ b a) V := by
  by_cases h : V < a / b
  · rw [indicator_of_mem (show V ∈ Iio (a / b) from h), i7FibLin₁,
      show Ioo 0 ((1 + V) / (a - b * V)) = Ioi (0 : ℝ) ∩ Iio ((1 + V) / (a - b * V)) from rfl,
      ← setIntegral_indicator measurableSet_Iio]
    exact setIntegral_congr_fun measurableSet_Ioi fun σ hσ => i7Fib_ext_eq hb ha hV h hσ
  · rw [indicator_of_notMem (show V ∉ Iio (a / b) from h)]
    refine (setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_).trans (integral_zero _ _)
    exact indicator_of_notMem (fun hh : (a, V, σ) ∈ i7d1Region b =>
      h ((lt_div_iff₀ hb.1).2 (by linarith [hh.1]))) _

/-- **Absolute convergence of the chart.** At almost every `b` the outer integrand is integrable,
at almost every `a` the middle one is, and at almost every `V` the inner one is. -/
theorem i7Fib_linear_integrable : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1),
    IntegrableOn (i7FibLin₂ b) (Ioi 0) ∧ ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      IntegrableOn (i7FibLin₁ b a) (Ioo 0 (a / b)) ∧
      ∀ᵐ V ∂volume.restrict (Ioo (0 : ℝ) (a / b)),
        IntegrableOn (i7d1LinDensity b a V) (Ioo 0 ((1 + V) / (a - b * V))) := by
  filter_upwards [i7d1_fiber_finite 1, i7d1_fiber_finite (-1),
    ae_restrict_mem measurableSet_Ioo] with b h1 h2 hb
  have hi := i7Fib_integrable_of_signs (i7Fib_ext_measurable b)
    (by rwa [i7Fib_ext_lintegral hb.1]) (by rwa [i7Fib_ext_lintegral hb.1])
  have hsplit (a : ℝ) : Ioo 0 (a / b) = Ioi (0 : ℝ) ∩ Iio (a / b) := rfl
  have hmid {a : ℝ} (ha : 0 < a)
      (hx : Integrable (fun q : ℝ × ℝ => i7FibExt b (a, q))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) :
      (∫ q, i7FibExt b (a, q) ∂(volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))) = i7FibLin₂ b a := by
    rw [integral_prod _ hx, i7FibLin₂, hsplit, ← setIntegral_indicator measurableSet_Iio]
    exact setIntegral_congr_fun measurableSet_Ioi fun V hV => i7Fib_ext_inner hb ha hV
  constructor
  · refine hi.integral_prod_left.congr ?_
    filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with a hx ha
    exact hmid ha hx
  · filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with a hx ha
    constructor
    · rw [hsplit, inter_comm, IntegrableOn, ← Measure.restrict_restrict measurableSet_Iio,
        ← IntegrableOn, ← integrable_indicator_iff measurableSet_Iio]
      refine hx.integral_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with V hV
      exact i7Fib_ext_inner hb ha hV
    · rw [hsplit, inter_comm, ← Measure.restrict_restrict measurableSet_Iio]
      filter_upwards [ae_restrict_of_ae hx.prod_right_ae, ae_restrict_mem measurableSet_Iio,
        ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with V hy h hV
      rw [show Ioo 0 ((1 + V) / (a - b * V)) = Ioi (0 : ℝ) ∩ Iio ((1 + V) / (a - b * V)) from rfl,
        inter_comm, IntegrableOn, ← Measure.restrict_restrict measurableSet_Iio,
        ← IntegrableOn, ← integrable_indicator_iff measurableSet_Iio]
      refine hy.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
      exact i7Fib_ext_eq hb ha hV h hσ

end QED.ThreeLoopE
