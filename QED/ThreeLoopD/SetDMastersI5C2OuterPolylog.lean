/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterWords
public import QED.ThreeLoopD.SetDMastersI5C2TriLog
import QED.ThreeLoopD.SetDMastersI5C2AngClosed
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Polylogarithms as weighted outer words

A logarithmic derivative with a finite pole expansion turns integration
of a polylogarithm into the operation of prepending weighted letters.
The endpoint constant comes from the value of the polylogarithm at
the limiting argument.
-/

public section

open Set Real Filter Topology QED.Polylog
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

private theorem outer_eventually_of_forall_Ioo {P : ℝ → Prop} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (h : ∀ t ∈ Ioo (0 : ℝ) 1, P t) :
    ∀ᶠ t in 𝓝 x, P t :=
  Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) h

private theorem hasDerivAt_outerLog {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (f : ℝ → ℝ) (c : ℂ) (K : List (ℂ × I5C2Pole))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1,
      (log (f t) : ℂ) = evalDeletions s ((c, []) :: K.map fun k => (k.1, [k.2])) t) :
    HasDerivAt (fun t => (log (f t) : ℂ)) (evalKernelWeights s K x) x := by
  apply (hasDerivAt_evalDeletions_log hs hx c K).congr_of_eventuallyEq
  exact outer_eventually_of_forall_Ioo hx hf

private theorem hasDerivAt_outerArg {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (f : ℝ → ℝ) (c : ℂ) (K : List (ℂ × I5C2Pole))
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1,
      (log (f t) : ℂ) = evalDeletions s ((c, []) :: K.map fun k => (k.1, [k.2])) t) :
    HasDerivAt f (f x * (evalKernelWeights s K x).re) x ∧
      ((evalKernelWeights s K x).re : ℂ) = evalKernelWeights s K x := by
  have hc := hasDerivAt_outerLog hs hx f c K hf
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc)
  change HasDerivAt (fun t => log (f t)) (evalKernelWeights s K x).re x at h
  refine ⟨?_, h.ofReal_comp.unique hc⟩
  have he := h.exp
  rw [exp_log (hp x hx)] at he
  apply he.congr_of_eventuallyEq
  exact outer_eventually_of_forall_Ioo hx fun t ht => (exp_log (hp t ht)).symm

/-- Turn the logarithmic derivative rule into a finite expansion of the primitive. -/
theorem outerPrimitive_eq_weightedWords {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    {f F G : ℝ → ℝ} {a c : ℂ} {K : List (ℂ × I5C2Pole)}
    {L : List (ℂ × List I5C2Pole)}
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1,
      (log (f t) : ℂ) = evalDeletions s ((c, []) :: K.map fun k => (k.1, [k.2])) t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G (f t) / f t) (f t))
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1, (G (f t) : ℂ) = evalDeletions s L t)
    (hbase : Tendsto (fun t => (F (f t) : ℂ)) (𝓝[>] 0) (𝓝 a))
    (hwords : ∀ p ∈ prependWeights K L, ¬ AllZero (p.2.map shadow)) :
    (F (f x) : ℂ) = evalDeletions s ((a, []) :: prependWeights K L) x := by
  have hlimit := tendsto_evalDeletions_base hs ((a, []) :: prependWeights K L) (by
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr (hwords p hm))
  have hz : wordConstant (prependWeights K L) = 0 := by
    unfold wordConstant
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hb
    exact ite_eq_right_iff.mpr fun he => False.elim (hwords p hp' (by simp [he, allZero_nil]))
  have hconstant : wordConstant ((a, []) :: prependWeights K L) = a := by
    change a + wordConstant (prependWeights K L) = a
    rw [hz, add_zero]
  rw [hconstant] at hlimit
  apply i5C2_eq_of_deriv_eq_of_tendsto_zero _ hbase hlimit hx
  intro t ht
  obtain ⟨harg, hre⟩ := hasDerivAt_outerArg hs ht f c K hp hf
  have hF := ((hd t ht).comp t harg).ofReal_comp
  have hP := (hasDerivAt_evalDeletions_prepend hs ht K L).const_add a
  refine ⟨evalKernelWeights s K t * evalDeletions s L t, hF.congr_deriv ?_, ?_⟩
  · rw [← mul_assoc, div_mul_cancel₀ _ (hp t ht).ne']
    push_cast
    rw [hre, hG t ht, mul_comm]
  · apply hP.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun v => by
      simp only [evalDeletions, List.map_cons, List.sum_cons, iterated_nil, mul_one]

end QED.ThreeLoopD.I5C2Pole
