/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.HolExt
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Pointwise limits exclude a pole

* `Ext.of_tendsto`: a function with a pole of finite order at `d = 4` that has a limit for
  `d → 4` at each real `t` has a holomorphic extension.
-/

@[expose] public section

open Filter Topology

namespace QED.DimReg

/-- **Pointwise limits are enough**: if `(d - 4) ^ m f` has a holomorphic extension near `(4, t₀)`,
and for each real `t` near `t₀` the function `f` has a limit for `d → 4`, then `f` itself has a
holomorphic extension. The limits need not be uniform in `t`. -/
theorem Ext.of_tendsto {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4) {t₀ : ℝ}
    {m : ℕ} {f : ℝ × ℝ → ℂ} (h : Ext l t₀ m f)
    (hf : ∀ᶠ t in 𝓝 t₀, ∃ v, Tendsto (fun d => f (d, t)) l (𝓝 v)) : Ext l t₀ 0 f := by
  induction m with
  | zero => exact h
  | succ m ih =>
    refine ih ?_
    obtain ⟨G, hG, h1⟩ := h
    -- the extension vanishes at `d = 4` for real `t`
    have h2 : ∀ᶠ t : ℝ in 𝓝 t₀, G (4, (t : ℂ)) = 0 := by
      have h3 : ∀ᶠ t : ℝ in 𝓝 t₀, ∀ᶠ x in l ×ˢ 𝓝 t,
          ((x.1 : ℂ) - 4) ^ (m + 1) * f x = G (HolNear.cpt x) := by
        obtain ⟨u, hu, v, hv, h5⟩ := Filter.eventually_prod_iff.1 h1
        filter_upwards [hv.eventually_nhds] with t ht
        exact Filter.eventually_prod_iff.2 ⟨u, hu, v, ht, h5⟩
      have h4' : ∀ᶠ t : ℝ in 𝓝 t₀, HolNear G t :=
        (Complex.continuous_ofReal.tendsto t₀).eventually hG.eventually
      filter_upwards [h3, h4', hf] with t h5 h6 ⟨v, h7⟩
      have h8 : Tendsto (fun d : ℝ => (d, t)) l (l ×ˢ 𝓝 t) := tendsto_id.prodMk tendsto_const_nhds
      have h9 : Tendsto (fun d : ℝ => G (HolNear.cpt (d, t))) l (𝓝 (G (4, (t : ℂ)))) :=
        (h6.cont.tendsto.comp (HolNear.tendsto_cpt hl t)).comp h8
      have h10 : Tendsto (fun d : ℝ => ((d : ℂ) - 4) ^ (m + 1) * f (d, t)) l (𝓝 0) := by
        have h11 : Tendsto (fun d : ℝ => ((d : ℂ) - 4) ^ (m + 1)) l (𝓝 0) :=
          (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto _ (𝓝 (4 : ℝ)) _).mono_left hl
        simpa using h11.mul h7
      exact tendsto_nhds_unique h9 (h10.congr' (h8.eventually h5))
    -- hence for complex `t`
    have h3 : ∀ᶠ t : ℂ in 𝓝 (t₀ : ℂ), G (4, t) = 0 := by
      refine hG.analyticAt.frequently_zero_iff_eventually_zero.1 ?_
      have h5 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto t₀).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht => by
            simpa using ht⟩
      exact h5.frequently (h2.filter_mono nhdsWithin_le_nhds).frequently
    obtain ⟨G', hG', h5⟩ := hG.exists_div h3
    refine ⟨G', hG', ?_⟩
    filter_upwards [h1, (HolNear.tendsto_cpt hl t₀).eventually h5, tendsto_fst.eventually h4]
      with x h6 h7 h8
    have h0 : (x.1 : ℂ) - 4 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h8)
    refine mul_left_cancel₀ h0 ?_
    rw [← mul_assoc, ← pow_succ', h6, h7]
    rfl

end QED.DimReg

end
