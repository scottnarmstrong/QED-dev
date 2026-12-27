/-
Released under Apache 2.0.
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The integral of a derivative over a half line, with exceptional points

The function is continuous on the open half line and has limits at both ends. It is differentiable
outside a countable set, and the derivative is integrable. Then the integral of the derivative is
the difference of the two limits.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace QED.Quadrature.Boundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {B b : ℝ → E} {β₀ β₁ : E} {a p : ℝ} {s : Set ℝ}

/-- **Integral of a derivative over a half line**, off a countable set of points. -/
theorem integral_deriv_off_countable (hs : s.Countable) (hB : ContinuousOn B (Ioi a))
    (hd : ∀ x ∈ Ioi a \ s, HasDerivAt B (b x) x) (hb : IntegrableOn b (Ioi a))
    (h₀ : Tendsto B (𝓝[>] a) (𝓝 β₀)) (h₁ : Tendsto B atTop (𝓝 β₁)) :
    ∫ x in Ioi a, b x = β₁ - β₀ := by
  classical
  have hc : ContinuousOn (Function.update B a β₀) (Ici a) := by
    have e : Ici a \ {a} = Ioi a := by
      ext x
      simp [lt_iff_le_and_ne]
    rw [continuousOn_update_iff, e]
    exact ⟨hB, fun _ => h₀⟩
  have key : ∀ y ∈ Ioi a, ∫ x in a..y, b x = B y - β₀ := fun y hy => by
    have hy : a < y := hy
    have h := integral_eq_of_hasDerivAt_off_countable_of_le (Function.update B a β₀) b hy.le hs
      (hc.mono Icc_subset_Ici_self) (fun x hx => ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).2 (hb.mono_set Ioc_subset_Ioi_self))
    · rwa [Function.update_self, Function.update_of_ne hy.ne'] at h
    · refine (hd x ⟨hx.1.1, hx.2⟩).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx.1.1] with z hz using Function.update_of_ne hz.ne' _ _
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a hb tendsto_id) ?_
  refine (h₁.sub_const β₀).congr' ?_
  filter_upwards [Ioi_mem_atTop a] with y hy using (key y hy).symm

/-- **Integral of a derivative over a half line**, off one point `p`. -/
theorem integral_deriv_off_point (hB : ContinuousOn B (Ioi a))
    (hd : ∀ x ∈ Ioi a, x ≠ p → HasDerivAt B (b x) x) (hb : IntegrableOn b (Ioi a))
    (h₀ : Tendsto B (𝓝[>] a) (𝓝 β₀)) (h₁ : Tendsto B atTop (𝓝 β₁)) :
    ∫ x in Ioi a, b x = β₁ - β₀ :=
  integral_deriv_off_countable (countable_singleton p) hB (fun x hx => hd x hx.1 hx.2) hb h₀ h₁

end QED.Quadrature.Boundary
end
