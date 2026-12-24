/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shared lemmas for the set (e) family limits (route K)

Two lemmas used by every family of set (e); the assignment is in
`docs/campaign/SETE-FAMILY-LIMITS.md`.

* `tendsto_sum_of_family_limits`: the limit of the sum of the family values on the model side, from
  the model-side and dimensional-regularization limits of each family, the two limits of the summed
  remainders and the limit of the summed dimensionally regularized values.
* `interior_limits`: one integrable majorant gives the interior limit in the photon regulators and
  the interior limit in the dimension, with the same value.

Both are statements about abstract data. Nothing here is proved about the actual families.
-/

public section

open Filter Topology MeasureTheory

namespace QED.ChainProof.SetEFam

/-- **The model-side limit of a sum of families.** `a f` is the model-side value and `rm f` the
remainder of family `f` along `p`; `dr f` and `rd f` are their counterparts along `l`. If
`a f - rm f` and `dr f - rd f` tend to the same `fin f`, the sums of `rm f` and of `rd f` tend to
one common value `c`, and the sum of `dr f` tends to `v`, then the sum of `a f` tends to `v`. -/
theorem tendsto_sum_of_family_limits {ι α β : Type*} [Fintype ι] {p : Filter α} {l : Filter β}
    [l.NeBot] {a rm : ι → α → ℂ} {dr rd : ι → β → ℂ} {fin : ι → ℂ} {c v : ℂ}
    (hmodel : ∀ f, Tendsto (fun r => a f r - rm f r) p (𝓝 (fin f)))
    (hDR : ∀ f, Tendsto (fun ε => dr f ε - rd f ε) l (𝓝 (fin f)))
    (hresM : Tendsto (fun r => ∑ f, rm f r) p (𝓝 c))
    (hresD : Tendsto (fun ε => ∑ f, rd f ε) l (𝓝 c))
    (hv : Tendsto (fun ε => ∑ f, dr f ε) l (𝓝 v)) :
    Tendsto (fun r => ∑ f, a f r) p (𝓝 v) := by
  have h1 := (tendsto_finsetSum Finset.univ fun f _ => hmodel f).add hresM
  have h2 := (tendsto_finsetSum Finset.univ fun f _ => hDR f).add hresD
  simp only [Finset.sum_sub_distrib, sub_add_cancel] at h1 h2
  rwa [tendsto_nhds_unique h2 hv] at h1

/-- **One majorant gives both interior limits, with the same value.** `J d` is a subtracted
integrand in dimension `d` and `R r` a regulator factor along `p`. If `J d` is measurable and
bounded by the integrable `g` for `d` near `4` and continuous in `d` at `4`, and `R r` is
measurable, bounded by `1` and tends to `1`, then the integral of `R r * J 4` along `p` and the
integral of `J d` as `d → 4` both tend to the integral of `J 4`. -/
theorem interior_limits {X α : Type*} [MeasurableSpace X] {μ : Measure X} {p : Filter α}
    [p.IsCountablyGenerated] {J : ℂ → X → ℂ} {R : α → X → ℝ} {g : X → ℝ} (hg : Integrable g μ)
    (hJm : ∀ᶠ d in 𝓝 (4 : ℂ), AEStronglyMeasurable (J d) μ)
    (hdom : ∀ᶠ d in 𝓝 (4 : ℂ), ∀ᵐ x ∂μ, ‖J d x‖ ≤ g x)
    (hcont : ∀ᵐ x ∂μ, ContinuousAt (fun d => J d x) 4)
    (hRm : ∀ᶠ r in p, AEStronglyMeasurable (R r) μ)
    (hR : ∀ᶠ r in p, ∀ᵐ x ∂μ, ‖R r x‖ ≤ 1)
    (hR1 : ∀ᵐ x ∂μ, Tendsto (fun r => R r x) p (𝓝 1)) :
    Tendsto (fun r => ∫ x, (R r x : ℂ) * J 4 x ∂μ) p (𝓝 (∫ x, J 4 x ∂μ)) ∧
      Tendsto (fun d => ∫ x, J d x ∂μ) (𝓝 4) (𝓝 (∫ x, J 4 x ∂μ)) := by
  refine ⟨?_, tendsto_integral_filter_of_dominated_convergence g hJm hdom hg hcont⟩
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · filter_upwards [hRm] with r hr
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hr).mul hJm.self_of_nhds
  · filter_upwards [hR] with r hr
    filter_upwards [hr, hdom.self_of_nhds] with x h1 h2
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  · filter_upwards [hR1] with x hx
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hx).mul_const (J 4 x)

end QED.ChainProof.SetEFam

end
