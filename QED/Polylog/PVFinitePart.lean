/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartEval
public import QED.Polylog.PVWord
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Principal values that are finite parts at the end points

`HasPVFP φ a v`: remove `|log (u / a)| ≤ ε` from `(0, ∞)`, take the finite part of `φ` against
`du / u`, and let `ε → 0`. The cut is symmetric in `log u`.

`hasPVFP_of_prims` computes it from primitives, for `φ u = u (f₁ u + f₂ u)`. The pole of `f₁` is
`a`. The function `f₂` has a removable singularity, residue `0`, at a point `b`. No relation
between `a` and `b` is assumed, and `a = b` is allowed.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology
open QED.ThreeLoopE

namespace QED.Polylog

open Classical in
/-- The function `φ` outside the symmetric neighbourhood `|log (u / a)| ≤ ε` of `a`. -/
noncomputable def pvCut (a ε : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if |log (u / a)| ≤ ε then 0 else φ u

/-- `v` is the principal value at `a` of the finite part of `∫ φ du / u` over `(0, ∞)`. -/
def HasPVFP (φ : ℝ → ℝ) (a v : ℝ) : Prop :=
  ∃ c : ℝ → ℝ, (∀ ε > 0, HasFP (pvCut a ε φ) (c ε)) ∧ Tendsto c (𝓝[>] 0) (𝓝 v)

private theorem fp_half_off {Φ φ T : ℝ → ℝ} {q : ℝ[X]} {X : ℝ} {S : Set ℝ} (hS : S.Countable)
    (hc : Continuous Φ) (hΦ : ∀ s ∉ S, HasDerivAt Φ (φ s) s)
    (hi : Integrable fun s => φ s - T s)
    (hT : ∀ᵐ s : ℝ, s ∈ uIoc 0 X → T s = (derivative q).eval s) :
    ∫ s in (0)..X, (φ s - T s) = (Φ X - q.eval X) - (Φ 0 - q.eval 0) := by
  have e : ∀ᵐ s : ℝ, s ∈ uIoc 0 X → φ s - T s = φ s - (derivative q).eval s :=
    hT.mono fun s h hs => by rw [h hs]
  rw [intervalIntegral.integral_congr_ae e]
  refine integral_eq_of_hasDerivAt_off_countable (fun s => Φ s - q.eval s) _ hS
    (hc.sub q.continuous).continuousOn (fun s hs => (hΦ s hs.2).sub (q.hasDerivAt s)) ?_
  exact (hi.intervalIntegrable (a := 0) (b := X)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 e)

/-- Finite part from a continuous primitive with a countable exceptional set. -/
theorem hasFP_of_primitive_off {F f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} (hS : S.Countable)
    (hc : ContinuousOn F (Ioi 0)) (hF : ∀ x, 0 < x → x ∉ S → HasDerivAt F (f x / x) x)
    (hf : FPable f) (h0 : MwordReg (𝓝[>] 0) F a) (h1 : MwordReg atTop F b) :
    HasFP f (b - a) := by
  obtain ⟨c, hc'⟩ := hf
  obtain ⟨P, Q, hi, hv⟩ := hasFP_iff.1 hc'
  have hS' : (exp ⁻¹' S).Countable := hS.preimage exp_injective
  have hcΦ : Continuous fun s => F (exp s) := hc.comp_continuous continuous_exp fun s => exp_pos s
  have hΦ (s : ℝ) (hs : s ∉ exp ⁻¹' S) : HasDerivAt (fun s => F (exp s)) (f (exp s)) s := by
    have h := (hF _ (exp_pos s) hs).comp s (Real.hasDerivAt_exp s)
    rwa [div_mul_cancel₀ _ (exp_pos s).ne'] at h
  have hq (q : ℝ[X]) : (mwordPrim q).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, mwordPrim_coeff_zero]
  have e1 : F 1 + ∫ s in Ioi 0, (f (exp s) - logTailR P Q s) = b := by
    refine (h1.sub (mwordReg_poly_log atTop (mwordPrim Q))).eq_of_tendsto_atTop ?_ |>.trans
      (by simp)
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
      tendsto_log_atTop).const_add (F 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have h := fp_half_off (q := mwordPrim Q) (X := log x) hS' hcΦ hΦ hi
      (.of_forall fun s hs => by
        rw [uIoc_of_le (log_nonneg hx)] at hs
        rw [mwordPrim_derivative, logTailR, ite_eq_right (not_lt.2 hs.1.le)])
    rw [h, exp_log (one_pos.trans_le hx), exp_zero, hq]
    ring
  have e0 : F 1 - ∫ s in Iic 0, (f (exp s) - logTailR P Q s) = a := by
    refine (h0.sub (mwordReg_poly_log _ (mwordPrim P))).eq_of_tendsto_zero ?_ |>.trans
      (by simp)
    refine ((intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn
      tendsto_log_nhdsGT_zero).const_sub (F 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have h := fp_half_off (q := mwordPrim P) (X := log x) hS' hcΦ hΦ hi <|
      (Measure.ae_ne volume (0 : ℝ)).mono fun s hs0 hs => by
        rw [uIoc_of_ge (log_neg hx.1 hx.2).le] at hs
        rw [mwordPrim_derivative, logTailR, ite_eq_left (lt_of_le_of_ne hs.2 hs0)]
    rw [intervalIntegral.integral_symm, h, exp_log hx.1, exp_zero, hq]
    ring
  have h := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi
  rw [compl_Iic] at h
  have : b - a = c := by rw [← hv, ← h, ← e0, ← e1]; ring
  rwa [this]

/-- **The principal value from primitives.** -/
theorem hasPVFP_of_prims {a b κ v₁ v₂ : ℝ} (ha : 0 < a) (hb : 0 < b) {f₁ f₂ φ : ℝ → ℝ}
    (h₁ : PVPrim a f₁ κ v₁) (h₂ : PVPrim b f₂ 0 v₂)
    (hφ : ∀ u > 0, u ≠ a → u ≠ b → φ u = u * (f₁ u + f₂ u))
    (hE : ∀ ε > 0, FPable (pvCut a ε φ)) : HasPVFP φ a (v₁ + v₂) := by
  obtain ⟨G₁, ℓ₁, hd₁, hz₁, ht₁, hl₁⟩ := h₁
  obtain ⟨G₂, ℓ₂, hd₂, hz₂, ht₂, hl₂⟩ := h₂
  simp only [zero_mul, sub_zero] at hl₂
  set H₂ := Function.update G₂ b ℓ₂ with hH₂
  have hH (u : ℝ) (hu : u ≠ b) : H₂ =ᶠ[𝓝 u] G₂ := by
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx using Function.update_of_ne hx _ _
  have hc₂ (u : ℝ) (hu : 0 < u) : ContinuousAt H₂ u := by
    by_cases h : u = b
    · subst h; exact continuousAt_update_same.2 hl₂
    · exact ((hd₂ u hu h).continuousAt).congr (hH u h).symm
  set G := fun u => G₁ u + H₂ u with hG
  have hcG (u : ℝ) (hu : 0 < u) (hua : u ≠ a) : ContinuousAt G u :=
    (hd₁ u hu hua).continuousAt.add (hc₂ u hu)
  have hdG (u : ℝ) (hu : 0 < u) (hua : u ≠ a) (hub : u ≠ b) : HasDerivAt G (φ u / u) u := by
    refine ((hd₁ u hu hua).add ((hd₂ u hu hub).congr_of_eventuallyEq (hH u hub))).congr_deriv ?_
    rw [hφ u hu hua hub]; field_simp
  have hzG : MwordReg (𝓝[>] 0) G 0 := by
    have := hz₁.add (hz₂.congr (g := H₂) ?_)
    · simpa using this
    · filter_upwards [Ioo_mem_nhdsGT hb] with x hx
      exact (Function.update_of_ne hx.2.ne _ _).symm
  have htG : MwordReg atTop G (v₁ + v₂) := by
    refine ht₁.add (ht₂.congr ?_)
    filter_upwards [eventually_gt_atTop b] with x hx
    exact (Function.update_of_ne hx.ne' _ _).symm
  refine ⟨fun ε => v₁ + v₂ - (G (a * exp ε) - G (a * exp (-ε))), fun ε hε => ?_, ?_⟩
  · set α := a * exp (-ε) with hα
    set β := a * exp ε with hβ
    have hα0 : 0 < α := by positivity
    have hαa : α < a := by
      have : exp (-ε) < 1 := exp_lt_one_iff.2 (by linarith)
      rw [hα]; nlinarith
    have haβ : a < β := by
      have : 1 < exp ε := one_lt_exp_iff.2 hε
      rw [hβ]; nlinarith
    have hlog (u : ℝ) (hu : 0 < u) : |log (u / a)| ≤ ε ↔ α ≤ u ∧ u ≤ β := by
      rw [abs_le, le_log_iff_exp_le (by positivity), log_le_iff_le_exp (by positivity),
        le_div_iff₀ ha, div_le_iff₀ ha, mul_comm (exp (-ε)), mul_comm (exp ε)]
    have hcl : ContinuousOn (fun u => G (min u α) + G (max u β) - G β) (Ioi 0) := by
      intro u hu
      have h1 : ContinuousAt G (min u α) :=
        hcG _ (lt_min hu hα0) ((min_le_right _ _).trans_lt hαa).ne
      have h2 : ContinuousAt G (max u β) :=
        hcG _ (lt_max_of_lt_left hu) (haβ.trans_le (le_max_right _ _)).ne'
      have h3 : ContinuousAt (fun u => min u α) u := by fun_prop
      have h4 : ContinuousAt (fun u => max u β) u := by fun_prop
      exact (((ContinuousAt.comp (f := fun u => min u α) (g := G) h1 h3).add
        (ContinuousAt.comp (f := fun u => max u β) (g := G) h2 h4)).sub
          continuousAt_const).continuousWithinAt
    have hr0 : MwordReg (𝓝[>] 0) (fun u => G (min u α) + G (max u β) - G β) 0 := by
      refine hzG.congr ?_
      filter_upwards [Ioo_mem_nhdsGT hα0] with u hu
      rw [min_eq_left hu.2.le, max_eq_right (by linarith [hu.2])]; ring
    have hr1 : MwordReg atTop (fun u => G (min u α) + G (max u β) - G β)
        (v₁ + v₂ - (G β - G α)) := by
      refine (htG.sub (mwordReg_const _ (G β - G α))).congr ?_
      filter_upwards [eventually_ge_atTop β] with u hu
      rw [min_eq_right (by linarith), max_eq_left hu]; ring
    have h := hasFP_of_primitive_off (f := pvCut a ε φ) (S := {α, β, b})
      (Set.Finite.countable (by simp)) hcl (fun u hu hS => ?_) (hE ε hε) hr0 hr1
    · simpa using h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hS
    obtain ⟨h1, h2, h3⟩ := hS
    rcases lt_or_gt_of_ne h1 with h | h
    · have hu' : pvCut a ε φ u = φ u := ite_eq_right fun h' =>
        absurd ((hlog u hu).1 h').1 (not_le.2 h)
      rw [hu']
      refine (hdG u hu (by linarith) h3).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [min_eq_left (le_of_lt hx), max_eq_right (by linarith [mem_Iio.1 hx])]; ring
    rcases lt_or_gt_of_ne h2 with h' | h'
    · have hu' : pvCut a ε φ u = 0 := ite_eq_left ((hlog u hu).2 ⟨h.le, h'.le⟩)
      rw [hu', zero_div]
      refine (hasDerivAt_const u (G α)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      rw [min_eq_right hx.1.le, max_eq_right hx.2.le]; ring
    · have hu' : pvCut a ε φ u = φ u := ite_eq_right fun h'' =>
        absurd ((hlog u hu).1 h'').2 (not_le.2 h')
      rw [hu']
      refine ((hdG u hu (by linarith) h3).const_add (G α - G β)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h'] with x hx
      rw [min_eq_right (by linarith [mem_Ioi.1 hx]), max_eq_left (le_of_lt hx)]; ring
  · -- the jump tends to zero because the logarithm is even
    have hexp {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 0)) (h0 : ∀ ε > 0, s ε ≠ 0) :
        Tendsto (fun ε => a * exp (s ε)) (𝓝[>] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_exp.tendsto 0).comp hs).const_mul a
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        have h1 : exp (s ε) = 1 := by
          have h2 : a * exp (s ε) = a * 1 := by simpa using h
          exact mul_left_cancel₀ ha.ne' h2
        exact h0 ε hε (exp_eq_one_iff _ |>.1 h1)
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by simpa using hid.neg
    have hp := hexp hid fun ε hε => (ne_of_gt hε)
    have hm := hexp hneg fun ε hε => (neg_ne_zero.2 (ne_of_gt hε))
    have hH₂ := (hc₂ a ha).tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    have h := (((hl₁.comp hp).sub (hl₁.comp hm)).add ((hH₂.comp hp).sub (hH₂.comp hm))).add
      (hid.const_mul κ)
    simp only [sub_self, mul_zero, add_zero] at h
    have h' := h.const_sub (v₁ + v₂)
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have e1 : 0 < exp ε - 1 := sub_pos.2 (one_lt_exp_iff.2 hε)
    have e2 : a * exp ε - a = a * exp ε * (1 - exp (-ε)) := by
      rw [mul_sub, mul_assoc a (exp ε) (exp (-ε)), ← exp_add, add_neg_cancel, exp_zero]; ring
    have e3 : 0 < 1 - exp (-ε) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
    have e4 : log |a * exp ε - a| = ε + log |a * exp (-ε) - a| := by
      rw [e2, show a * exp (-ε) - a = -(a * (1 - exp (-ε))) by ring, abs_neg,
        abs_of_pos (by positivity), abs_of_pos (by positivity), mul_right_comm,
        log_mul (by positivity) (exp_ne_zero _), log_exp, add_comm]
    simp only [Function.comp_apply, hG]
    rw [e4]
    ring

end QED.Polylog
