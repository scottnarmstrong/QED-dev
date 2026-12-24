/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QED.ThreeLoopD.SetDMastersI3FValCoV
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Separated bounds for subtracted parametric densities

Family-independent estimates for the route K majorants.

* `sepBlock p q r a b` is the separated density `Z ^ p z ^ q (1 - z) ^ r exp (-Z z ^ 2)` of one
  loop block, with `Z = a + b` and `z = b / Z` (`a` the photon, `b` the electron parameter). It is
  integrable over the quadrant when `-2 < p`, `-1 < r`, `2 p + 3 < q` (`sepBlock_lintegral_lt_top`).
* `sep_lintegral_shift`: a shift `b ↦ b + τ`, `0 ≤ τ`, does not increase the integral.
* `sep_gate`: the inequality `lo ≤ hi` traded for a power, `1 ≤ (hi / lo) ^ θ`.
* `sep_norm_sub_le`: a finite difference is bounded by the integral of its derivative.
* `SepDom`: domination by one integrable function, uniformly in the dimension; closed under
  sums and under coefficients bounded in the dimension.
* `sep_integrable_unitSquare`: an integral over two interpolation parameters is integrable.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace QED.ThreeLoopE.SetESep

/-- The separated density of one block. -/
@[expose] noncomputable def sepBlock (p q r a b : ℝ) : ℝ :=
  (a + b) ^ p * (b / (a + b)) ^ q * (a / (a + b)) ^ r * Real.exp (-((a + b) * (b / (a + b)) ^ 2))

theorem sepBlock_nonneg (p q r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ sepBlock p q r a b := by unfold sepBlock; positivity

theorem measurable_sepBlock (p q r : ℝ) : Measurable fun x : ℝ × ℝ => sepBlock p q r x.1 x.2 := by
  unfold sepBlock; fun_prop

private theorem radial {p q r s : ℝ} (hp : -2 < p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l * ENNReal.ofReal (sepBlock p q r (l * s) (l * (1 - s))) =
      ENNReal.ofReal (Real.Gamma (p + 2) * ((1 - s) ^ (q - 2 * (p + 2)) * s ^ r)) := by
  have h1 : 0 < 1 - s := sub_pos.2 hs.2
  have hs0 := hs.1
  have hc : 0 < (1 - s) ^ 2 := by positivity
  have e : ∀ l ∈ Ioi (0 : ℝ),
      ENNReal.ofReal l * ENNReal.ofReal (sepBlock p q r (l * s) (l * (1 - s))) =
        ENNReal.ofReal ((1 - s) ^ q * s ^ r *
          (l ^ (p + 2 - 1) * Real.exp (-((1 - s) ^ 2 * l)))) := by
    intro l hl
    have hl0 : 0 < l := hl
    rw [← ENNReal.ofReal_mul hl0.le]
    congr 1
    have hz : l * s + l * (1 - s) = l := by ring
    rw [sepBlock, hz, mul_div_cancel_left₀ _ hl0.ne', mul_div_cancel_left₀ _ hl0.ne',
      show p + 2 - 1 = p + 1 by ring, Real.rpow_add_one hl0.ne', mul_comm l ((1 - s) ^ 2)]
    ring
  have hint := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p + 2 - 1)
    (b := (1 - s) ^ 2) (by linarith) one_pos hc).const_mul ((1 - s) ^ q * s ^ r)
  rw [setLIntegral_congr_fun measurableSet_Ioi e, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hc]
    have : (1 / (1 - s) ^ 2 : ℝ) ^ (p + 2) = (1 - s) ^ (-(2 * (p + 2))) := by
      rw [one_div, ← Real.rpow_natCast (1 - s) 2, ← Real.rpow_neg h1.le, ← Real.rpow_mul h1.le]
      congr 1; push_cast; ring
    rw [this, sub_eq_add_neg q, Real.rpow_add h1]
    ring
  · simpa only [Real.rpow_one, neg_mul] using hint
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun l hl => ?_
    have : 0 < l := hl
    positivity

private theorem beta_integrableOn {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    IntegrableOn (fun s : ℝ => (1 - s) ^ v * s ^ u) (Ioo 0 1) := by
  have hc := Complex.betaIntegral_convergent (u := ((u + 1 : ℝ) : ℂ)) (v := ((v + 1 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
  refine hc.norm.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  have h1 : 0 < 1 - s := sub_pos.2 hs.2
  have e1 : (s : ℂ) ^ (((u + 1 : ℝ) : ℂ) - 1) = ((s ^ u : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hs.1.le]; congr 1; push_cast; ring
  have e2 : (1 - (s : ℂ)) ^ (((v + 1 : ℝ) : ℂ) - 1) = (((1 - s) ^ v : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h1.le]; congr 1 <;> push_cast <;> ring
  change ‖(s : ℂ) ^ (((u + 1 : ℝ) : ℂ) - 1) * (1 - (s : ℂ)) ^ (((v + 1 : ℝ) : ℂ) - 1)‖ = _
  rw [e1, e2, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h1.le _)), mul_comm]

private theorem measurable_polar (p q r : ℝ) : Measurable fun x : ℝ × ℝ => ENNReal.ofReal x.1 *
    ENNReal.ofReal (sepBlock p q r (x.1 * x.2) (x.1 * (1 - x.2))) := by
  unfold sepBlock; fun_prop

private theorem polar_swap (p q r : ℝ) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (sepBlock p q r a b) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l *
        ENNReal.ofReal (sepBlock p q r (l * s) (l * (1 - s))) :=
  (QED.ThreeLoopD.i3V_lintegral_polar (measurable_sepBlock p q r).ennreal_ofReal).trans
    (QED.ThreeLoopD.i3V_swap (measurable_polar p q r))

/-- **The block integral is finite.** -/
theorem sepBlock_lintegral_lt_top {p q r : ℝ} (hp : -2 < p) (hr : -1 < r) (hq : 2 * p + 3 < q) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ENNReal.ofReal (sepBlock p q r a b) < ∞ := by
  have hb : IntegrableOn (fun s : ℝ => Real.Gamma (p + 2) *
      ((1 - s) ^ (q - 2 * (p + 2)) * s ^ r)) (Ioo 0 1) :=
    Integrable.const_mul (beta_integrableOn hr (by linarith)) _
  rw [polar_swap, setLIntegral_congr_fun measurableSet_Ioo fun s hs => radial hp hs]
  exact hb.setLIntegral_lt_top

/-- A power is integrable on the unit interval when its exponent exceeds `-1`. -/
theorem sep_lintegral_rpow_lt_top {e : ℝ} (he : -1 < e) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ e) < ∞ :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 he).setLIntegral_lt_top

/-- A nonnegative shift does not increase an integral over the half line. -/
theorem sep_lintegral_shift {τ : ℝ} (hτ : 0 ≤ τ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ b in Ioi (0 : ℝ), f (b + τ) ≤ ∫⁻ b in Ioi (0 : ℝ), f b := by
  have h := QED.ThreeLoopD.i3V_lintegral_shift (-τ) fun b => (Ioi (0 : ℝ)).indicator f b
  rw [setLIntegral_indicator measurableSet_Ioi, inter_self] at h
  calc ∫⁻ b in Ioi (0 : ℝ), f (b + τ)
      ≤ ∫⁻ b in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator f (b - -τ) := by
        refine setLIntegral_mono' measurableSet_Ioi fun b hb => ?_
        have : (0 : ℝ) < b + τ := add_pos_of_pos_of_nonneg hb hτ
        rw [sub_neg_eq_add, indicator_of_mem (mem_Ioi.2 this)]
    _ ≤ ∫⁻ b in Ioi (-τ), (Ioi (0 : ℝ)).indicator f (b - -τ) :=
        lintegral_mono_set (Ioi_subset_Ioi (by linarith))
    _ = _ := h.symm

/-- An inequality between positive quantities, traded for a power. -/
theorem sep_gate {lo hi θ : ℝ} (hlo : 0 < lo) (h : lo ≤ hi) (hθ : 0 ≤ θ) :
    1 ≤ (hi / lo) ^ θ := Real.one_le_rpow ((one_le_div hlo).2 h) hθ

/-- A finite difference is bounded by the integral of the norm of its derivative. -/
theorem sep_norm_sub_le {F F' : ℝ → ℂ} (hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' s) s)
    (hc : ContinuousOn F' (Icc 0 1)) : ‖F 1 - F 0‖ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖F' s‖ := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [hu])
    (ContinuousOn.intervalIntegrable (by rwa [hu]))]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- `J d` is dominated on `S`, uniformly for `d ∈ N`, by one function integrable on `S`. -/
@[expose] def SepDom {E : Type*} [MeasurableSpace E] (μ : Measure E) (S : Set E) (N : Set ℂ)
    (J : ℂ → E → ℂ) : Prop :=
  ∃ g : E → ℝ, IntegrableOn g S μ ∧ ∀ d ∈ N, ∀ α ∈ S, ‖J d α‖ ≤ g α

section Dom

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {S : Set E} {N : Set ℂ}
  {J J' : ℂ → E → ℂ}

theorem SepDom.zero : SepDom μ S N fun _ _ => 0 :=
  ⟨fun _ => 0, integrableOn_zero, fun _ _ _ _ => by simp⟩

theorem SepDom.add (h : SepDom μ S N J) (h' : SepDom μ S N J') :
    SepDom μ S N fun d α => J d α + J' d α := by
  obtain ⟨g, hg, b⟩ := h
  obtain ⟨g', hg', b'⟩ := h'
  exact ⟨fun α => g α + g' α, hg.add hg', fun d hd α hα =>
    (norm_add_le _ _).trans (add_le_add (b d hd α hα) (b' d hd α hα))⟩

theorem SepDom.coeff (h : SepDom μ S N J) {c : ℂ → ℂ} {C : ℝ} (hc : ∀ d ∈ N, ‖c d‖ ≤ C) :
    SepDom μ S N fun d α => c d * J d α := by
  obtain ⟨g, hg, b⟩ := h
  refine ⟨fun α => |C| * g α, hg.const_mul _, fun d hd α hα => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hc d hd).trans (le_abs_self C)) (b d hd α hα) (norm_nonneg _) (abs_nonneg C)

theorem SepDom.mono (h : SepDom μ S N J) (e : ∀ d ∈ N, ∀ α ∈ S, ‖J' d α‖ ≤ ‖J d α‖) :
    SepDom μ S N J' := by
  obtain ⟨g, hg, b⟩ := h
  exact ⟨g, hg, fun d hd α hα => (e d hd α hα).trans (b d hd α hα)⟩

theorem SepDom.list {ι : Type*} (L : List ι) (f : ι → ℂ → E → ℂ)
    (h : ∀ i ∈ L, SepDom μ S N (f i)) : SepDom μ S N fun d α => (L.map fun i => f i d α).sum := by
  induction L with
  | nil => simpa using SepDom.zero
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end Dom

/-- The open unit square of the two interpolation parameters. -/
@[expose] def sepSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- The integral over the interpolation parameters of a nonnegative majorant is integrable as soon
as the iterated integral, parameters inside, is finite. -/
theorem sep_integrable_unitSquare {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {S : Set E} {R : ℝ × ℝ → E → ℝ} (hS : MeasurableSet S)
    (hm : Measurable fun x : E × ℝ × ℝ => R x.2 x.1) (h0 : ∀ p ∈ sepSquare, ∀ α ∈ S, 0 ≤ R p α)
    (hf : ∫⁻ p in sepSquare, ∫⁻ α in S, ENNReal.ofReal (R p α) ∂μ < ∞) :
    IntegrableOn (fun α => ∫ p in sepSquare, R p α) S μ := by
  have hsq : MeasurableSet sepSquare := measurableSet_Ioo.prod measurableSet_Ioo
  have hi : Integrable (fun x : E × ℝ × ℝ => R x.2 x.1)
      ((μ.restrict S).prod (volume.restrict sepSquare)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm.aemeasurable]
    refine lt_of_le_of_lt (setLIntegral_mono' hsq fun p hp => ?_) hf
    refine setLIntegral_mono' hS fun α hα => ?_
    rw [Real.enorm_of_nonneg (h0 p hp α hα)]
  exact hi.integral_prod_left

end QED.ThreeLoopE.SetESep
