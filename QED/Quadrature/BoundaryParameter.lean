/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The derivative of an integral with a parameter, off an exceptional value of the parameter

For almost every value of the variable of integration the integrand is a continuous function of the
parameter near `x₀`, and differentiable except at one value of the parameter, which depends on the
variable of integration and is almost never `x₀`. The derivative is bounded by an integrable
function. Then the integral can be differentiated under the integral sign at `x₀`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace QED.Quadrature.Boundary

/-- The mean value inequality for a continuous function which is differentiable off one point. -/
theorem abs_sub_le_off_point {f f' : ℝ → ℝ} {I : Set ℝ} {p C : ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hd : ∀ x ∈ I, x ≠ p → HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ I, x ≠ p → |f' x| ≤ C) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |f y - f x| ≤ C * |y - x| := by
  -- an interval without the exceptional point inside
  have free {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) (h : p ∉ Ioo u v) :
      |f v - f u| ≤ C * (v - u) := by
    have hs : Icc u v ⊆ I := hI.out hu hv
    have hn {z : ℝ} (hz : z ∈ Ioo u v) : z ≠ p := fun e => h (e ▸ hz)
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' huv (hf.mono hs)
      fun z hz => hd z (hs (Ioo_subset_Icc_self hz)) (hn hz)
    have h₁ := hC c (hs (Ioo_subset_Icc_self hc)) (hn hc)
    have h₂ : 0 < v - u := sub_pos.2 huv
    rwa [e, abs_div, abs_of_pos h₂, div_le_iff₀ h₂] at h₁
  have main {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) : |f v - f u| ≤ C * (v - u) := by
    by_cases h : p ∈ Ioo u v
    · have hp : p ∈ I := hI.out hu hv (Ioo_subset_Icc_self h)
      have h₁ := free hu hp h.1 fun h => lt_irrefl _ h.2
      have h₂ := free hp hv h.2 fun h => lt_irrefl _ h.1
      have h₃ := abs_add_le (f v - f p) (f p - f u)
      rw [sub_add_sub_cancel] at h₃
      linarith
    · exact free hu hv huv h
  rcases lt_trichotomy x y with h | rfl | h
  · rw [abs_of_pos (sub_pos.2 h)]
    exact main hx hy h
  · simp
  · rw [abs_sub_comm, abs_sub_comm y, abs_of_pos (sub_pos.2 h)]
    exact main hy hx h

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F F' : ℝ → α → ℝ} {bound p : α → ℝ}
  {x₀ ε : ℝ}

/-- The derivative at one parameter is measurable as a limit of difference quotients. -/
theorem derivative_measurable {G : α → ℝ}
    (hF : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ)
    (hd : ∀ᵐ a ∂μ, HasDerivAt (F · a) (G a) x₀) : AEStronglyMeasurable G μ := by
  have ht : Tendsto (fun n : ℕ => x₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x₀
    · have : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact (lt_add_of_pos_right x₀ this).ne'
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((ht.mono_right nhdsWithin_le_nhds).eventually hF)
  have h₀ := hF.self_of_nhds
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) a => slope (F · a) x₀ (x₀ + 1 / (((n + m : ℕ) : ℝ) + 1))) (fun n => ?_) ?_
  · refine (((hm (n + m) (Nat.le_add_left _ _)).sub h₀).const_mul
      (x₀ + 1 / (((n + m : ℕ) : ℝ) + 1) - x₀)⁻¹).congr (.of_forall fun a => ?_)
    simp only [slope_def_field, Pi.sub_apply]
    exact (div_eq_inv_mul _ _).symm
  · filter_upwards [hd] with a ha
    exact (hasDerivAt_iff_tendsto_slope.1 ha).comp (ht.comp (tendsto_add_atTop_nat m))

/-- **Derivative under the integral sign**, off an exceptional parameter `p a`. -/
theorem hasDerivAt_integral_off_point (hε : 0 < ε) (hp : ∀ᵐ a ∂μ, p a ≠ x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ) (hi : Integrable (F x₀) μ)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (F · a) (Metric.ball x₀ ε))
    (hd : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball x₀ ε, x ≠ p a → HasDerivAt (F · a) (F' x a) x)
    (hb : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball x₀ ε, x ≠ p a → |F' x a| ≤ bound a)
    (hb' : Integrable bound μ) :
    Integrable (F' x₀) μ ∧ HasDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) x₀ := by
  have h₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self hε
  have h₁ : ∀ᵐ a ∂μ, HasDerivAt (F · a) (F' x₀ a) x₀ := by
    filter_upwards [hp, hd] with a ha h using h x₀ h₀ ha.symm
  refine hasDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds x₀ hε) hF hi
    (derivative_measurable hF h₁) ?_ hb' h₁
  filter_upwards [hc, hd, hb] with a h₂ h₃ h₄
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs]
  refine (abs_sub_le_off_point (convex_ball x₀ ε).ordConnected h₂ h₃ h₄ hy hx).trans ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

/-- **Derivative under the integral sign**, off the diagonal: the integral over `L ∈ S` of
`h K L`, where the derivative in `K` exists for `K ≠ L`. -/
theorem hasDerivAt_integral_off_diagonal {h h' : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hε : 0 < ε)
    (hF : ∀ᶠ K in 𝓝 x₀, AEStronglyMeasurable (h K) (volume.restrict S))
    (hi : IntegrableOn (h x₀) S)
    (hc : ∀ L ∈ S, ContinuousOn (h · L) (Metric.ball x₀ ε))
    (hd : ∀ L ∈ S, ∀ K ∈ Metric.ball x₀ ε, K ≠ L → HasDerivAt (h · L) (h' K L) K)
    (hb : ∀ L ∈ S, ∀ K ∈ Metric.ball x₀ ε, K ≠ L → |h' K L| ≤ c L) (hb' : IntegrableOn c S) :
    IntegrableOn (h' x₀) S ∧
      HasDerivAt (fun K => ∫ L in S, h K L) (∫ L in S, h' x₀ L) x₀ := by
  have hm := ae_restrict_mem (μ := volume) hS
  exact hasDerivAt_integral_off_point (p := fun L => L) hε
    (ae_restrict_of_ae (Measure.ae_ne volume x₀)) hF hi (hm.mono hc) (hm.mono hd) (hm.mono hb) hb'

end QED.Quadrature.Boundary
end
