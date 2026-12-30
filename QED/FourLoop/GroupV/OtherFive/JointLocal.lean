/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointJump
import Mathlib.Topology.Instances.Rat

/-!
# How often to check a directional identity or bound

An exact analytic identity can be obtained at an accumulation point.
For inequalities, a dense set of test points is sufficient provided the
two derivatives are continuous. The witnesses used to prove a bound
at the test points may have singularities elsewhere.
-/

open Set Filter Topology

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

variable {n : ℕ} {G w b : ℝ → Fin n → ℝ} {I : Set ℝ} {p : ℝ}

/-- An analytic direction and comparison vector require just one sequence of
exact identities on the whole connected interval. -/
theorem action_on {a : ℝ} (hI : IsPreconnected I) (ha : a ∈ I)
    (hG : AnalyticOnNhd ℝ G I) (hw : AnalyticOnNhd ℝ w I) (hb : AnalyticOnNhd ℝ b I)
    (h : ∃ᶠ x in 𝓝[≠] a, Action G x (w x) (b x) 0) :
    ∀ t ∈ I, Action G t (w t) (b t) 0 := by
  have H : AnalyticOnNhd ℝ (Cut.defect G w b) I :=
    fun t ht => Cut.analytic_defect (hG t ht) (hw t ht) (hb t ht)
  have he : ∃ᶠ x in 𝓝[≠] a, Cut.defect G w b x = 0 := h.mono fun _ hx => by
    rw [Cut.defect, sub_eq_zero]
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 hx)).symm
  intro t ht
  have ht' : Cut.defect G w b t = 0 := H.eqOn_zero_of_preconnected_of_frequently_eq_zero hI ha he ht
  rw [Cut.defect, sub_eq_zero] at ht'
  rw [Action, ht', sub_self, abs_zero]

/-- A pointwise derivative test where the derivative bounds are obtained by a limit. -/
theorem test_of_frequent {f B : ℝ → ℝ} (hf : AnalyticAt ℝ f p) (hB : AnalyticAt ℝ B p)
    (h : ∃ᶠ t in 𝓝 p, ∃ v u, HasDerivAt f v t ∧ HasDerivAt B u t ∧ |v| ≤ u) :
    ∃ v u, HasDerivAt f v p ∧ HasDerivAt B u p ∧ |v| ≤ u := by
  refine ⟨_, _, hf.differentiableAt.hasDerivAt, hB.differentiableAt.hasDerivAt, ?_⟩
  refine le_of_tendsto_of_tendsto_of_frequently hf.deriv.continuousAt.tendsto.abs
    hB.deriv.continuousAt.tendsto (h.mono fun t ht => ?_)
  obtain ⟨v, u, hv, hu, hle⟩ := ht
  simpa only [hv.deriv, hu.deriv] using hle

/-- For analytic legs, the tests can be supplied only at rational arguments
in the open interval. This does not require analyticity of any multipliers. -/
theorem test_of_rat {B : ℝ → ℝ} (hI : IsOpen I) (hG : AnalyticOnNhd ℝ G I)
    (hw : AnalyticOnNhd ℝ w I) (hB : AnalyticOnNhd ℝ B I)
    (h : ∀ q : ℚ, (q : ℝ) ∈ I → ∃ v u, HasDerivAt (pairing w G) v (q : ℝ) ∧
      HasDerivAt B u (q : ℝ) ∧ |v| ≤ u) :
    ∀ t ∈ I, ∃ v u, HasDerivAt (pairing w G) v t ∧ HasDerivAt B u t ∧ |v| ≤ u := by
  intro t ht
  have hs : ∃ᶠ x in 𝓝 t, x ∈ Set.range (fun q : ℚ => (q : ℝ)) :=
    mem_closure_iff_frequently.1 (Rat.denseRange_cast t)
  have hh : ∀ᶠ x in 𝓝 t, x ∈ I := hI.mem_nhds ht
  refine test_of_frequent (QED.FourLoop.Passage.analyticAt_dot (hw t ht) (hG t ht))
    (hB t ht) ((hs.and_eventually hh).mono ?_)
  rintro _ ⟨⟨q, rfl⟩, hq⟩
  exact h q hq

end QED.FourLoop.GroupV.OtherFive
