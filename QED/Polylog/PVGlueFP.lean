/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVClass
public import QED.Polylog.PVGlue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial

/-!
# Principal values of words with a vanishing letter

`hasPVFP_two`: for `0 < b < a` and a word `w` with nonnegative letters and letters `-b`, the
principal value at `a` of the finite part of `∫ W u du / (u - a)` over `(0, ∞)`, where `W` is the
word `w` continued through `b`. The function `W` may have a logarithm at `b`. The value is
`mwordGlueInf b (mwordGlueInf (a - b) mwordInf) (-a :: w)`, in nonnegative letters.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology Asymptotics

namespace QED.Polylog

variable {a b : ℝ} {f g : ℝ → ℝ}

/-! ### Existence of the finite part -/

/-- At most a logarithm at `s`. -/
def LogBdd (f : ℝ → ℝ) (s : ℝ) : Prop := ∃ C, ∀ᶠ u in 𝓝[≠] s, |f u| ≤ C * (1 + |log (u - s)|)

theorem LogBdd.of_tendsto {s κ ℓ : ℝ}
    (h : Tendsto (fun u => f u - κ * log |u - s|) (𝓝[≠] s) (𝓝 ℓ)) : LogBdd f s := by
  simp only [log_abs] at h
  refine ⟨|ℓ| + 1 + |κ|, ?_⟩
  filter_upwards [h.abs.eventually (eventually_le_nhds (show |ℓ| < |ℓ| + 1 by linarith))] with u hu
  have h1 : |f u| ≤ |f u - κ * log (u - s)| + |κ| * |log (u - s)| := by
    rw [← abs_mul]; simpa using abs_add_le (f u - κ * log (u - s)) (κ * log (u - s))
  nlinarith [abs_nonneg κ, abs_nonneg ℓ, abs_nonneg (log (u - s))]

theorem LogBdd.of_continuousAt {s : ℝ} (h : ContinuousAt f s) : LogBdd f s :=
  .of_tendsto (κ := 0) (by simpa using h.tendsto.mono_left nhdsWithin_le_nhds)

theorem LogBdd.mul {s : ℝ} (h : LogBdd f s) (hg : ContinuousAt g s) :
    LogBdd (fun u => g u * f u) s := by
  obtain ⟨C, hC⟩ := h
  refine ⟨(|g s| + 1) * C, ?_⟩
  filter_upwards [hC, nhdsWithin_le_nhds (hg.abs.eventually
    (eventually_le_nhds (show |g s| < |g s| + 1 by linarith)))] with u h1 h2
  rw [abs_mul, mul_assoc]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

/-- A logarithm in `exp s` is a logarithm in `s`. -/
theorem LogBdd.comp_exp {s : ℝ} (h : LogBdd f (exp s)) : LogBdd (fun x => f (exp x)) s := by
  obtain ⟨C, hC⟩ := h
  have ht : Tendsto exp (𝓝[≠] s) (𝓝[≠] (exp s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_exp.tendsto s).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x hx h using hx (exp_injective h)⟩
  set k := |s - 1| + 1 with hk
  have hk1 : 1 ≤ k := by linarith [abs_nonneg (s - 1)]
  refine ⟨|C| * k, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 s, |exp x - exp s| < 1 := by
    have : Tendsto (fun x => |exp x - exp s|) (𝓝 s) (𝓝 0) :=
      ((continuous_exp.sub continuous_const).abs).tendsto' _ _ (by simp)
    exact this.eventually_lt_const one_pos
  filter_upwards [ht.eventually hC, nhdsWithin_le_nhds h1, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (show s - 1 < s by linarith))] with x h2 h3 hne h4
  have hne : 0 < |x - s| := abs_pos.2 (sub_ne_zero.2 hne)
  have h5 : exp (s - 1) * |x - s| ≤ |exp x - exp s| := by
    rcases le_total s x with h | h
    · have e : exp x = exp s * exp (x - s) := by rw [← exp_add]; ring_nf
      have h6 := add_one_le_exp (x - s)
      have h7 : exp (s - 1) ≤ exp s := exp_le_exp.2 (by linarith)
      have h8 := exp_pos s
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [exp_le_exp.2 h]), e]
      nlinarith
    · have e : exp s = exp x * exp (s - x) := by rw [← exp_add]; ring_nf
      have h6 := add_one_le_exp (s - x)
      have h7 : exp (s - 1) ≤ exp x := exp_le_exp.2 (le_of_lt h4)
      have h8 := exp_pos x
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [exp_le_exp.2 h]), e]
      nlinarith
  have h6 : s - 1 + log |x - s| ≤ log |exp x - exp s| := by
    rw [← log_exp (s - 1), ← log_mul (exp_ne_zero _) hne.ne']
    exact log_le_log (by positivity) h5
  have h7 : log |exp x - exp s| ≤ 0 := log_nonpos (abs_nonneg _) h3.le
  rw [log_abs] at h6 h7
  rw [log_abs] at h6
  have h8 : 1 + |log (exp x - exp s)| ≤ k * (1 + |log (x - s)|) := by
    rw [abs_of_nonpos h7]
    nlinarith [neg_abs_le (s - 1), neg_abs_le (log (x - s)), abs_nonneg (log (x - s))]
  calc |f (exp x)| ≤ C * (1 + |log (exp x - exp s)|) := h2
    _ ≤ |C| * (1 + |log (exp x - exp s)|) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (k * (1 + |log (x - s)|)) := by gcongr
    _ = _ := by ring

theorem LogBdd.integrableAt {s : ℝ} (h : LogBdd f s) (hm : AEStronglyMeasurable f volume) :
    IntegrableAtFilter f (𝓝 s) := by
  obtain ⟨C, hC⟩ := h
  rw [eventually_nhdsWithin_iff] at hC
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 hC
  refine ⟨Metric.ball s δ, Metric.ball_mem_nhds s hδ, ?_⟩
  have hg : IntegrableOn (fun u => C * (1 + |log (u - s)|)) (Metric.ball s δ) := by
    have h1 : IntervalIntegrable (fun u => log (u - s)) volume (s - δ) (s + δ) := by
      have h := (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := δ)).comp_sub_right s
      rwa [neg_add_eq_sub, add_comm δ s] at h
    have h2 := ((intervalIntegrable_const (c := (1 : ℝ))).add h1.abs).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at h2
    rw [Real.ball_eq_Ioo]
    refine h2.congr_fun (fun u _ => by simp) measurableSet_Ioo
  refine Integrable.mono' hg hm.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (Measure.ae_ne volume s)] with u hu hne using h u hu hne

/-- Expansions in `log` at both ends and logarithmic singularities give a finite part. -/
theorem fpable_of_reg {c₀ c₁ : ℝ} {S : Set ℝ} (hS : S.Finite)
    (hc : ∀ u > 0, u ∉ S → ContinuousAt f u) (hl : ∀ u > 0, LogBdd f u)
    (h0 : MwordReg (𝓝[>] 0) f c₀) (h1 : MwordReg atTop f c₁) : FPable f := by
  obtain ⟨P, -, hP⟩ := h0
  obtain ⟨Q, -, hQ⟩ := h1
  refine (hasFP_iff.2 ⟨P, Q, ?_, rfl⟩).fpable
  have hS' : (exp ⁻¹' S).Finite := hS.preimage exp_injective.injOn
  have hm : AEStronglyMeasurable (fun s => f (exp s)) volume := by
    have hco : ContinuousOn (fun s => f (exp s)) (exp ⁻¹' S)ᶜ := fun s hs =>
      (ContinuousAt.comp (g := f) (hc _ (exp_pos s) hs)
        continuous_exp.continuousAt).continuousWithinAt
    have := hco.aestronglyMeasurable (μ := volume) hS'.measurableSet.compl
    have hr : volume.restrict (exp ⁻¹' S)ᶜ = volume :=
      Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (hS'.measure_zero _))
    rwa [hr] at this
  have hT : AEStronglyMeasurable (logTailR P Q) volume :=
    (measurable_logTailR P Q).aestronglyMeasurable
  have key {l : Filter ℝ} {F : ℝ → ℝ} (h : Tendsto (fun s => F s * s ^ 2) l (𝓝 0))
      (h' : ∀ᶠ s in l, 1 ≤ s ^ 2) : F =O[l] fun s => (1 + s ^ 2)⁻¹ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [h.abs.eventually_le_const (show |(0 : ℝ)| < 1 by simp), h'] with s h1 h2
    have h3 : 0 < 1 + s ^ 2 := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 h3.le), ← div_eq_mul_inv, le_div_iff₀ h3]
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at h1
    nlinarith [abs_nonneg (F s)]
  have hg (l : Filter ℝ) : IntegrableAtFilter (fun s : ℝ => (1 + s ^ 2)⁻¹) l :=
    integrable_inv_one_add_sq.integrableAtFilter l
  refine LocallyIntegrable.integrable_of_isBigO_atBot_atTop (fun s => ?_)
    (key ?_ ?_) (hg _) (key ?_ ?_) (hg _)
  · refine ((hl _ (exp_pos s)).comp_exp.integrableAt hm).sub ?_
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := s - 1) (b := s + 1)).exists_bound_of_continuousOn
      (f := fun s => |P.eval s| + |Q.eval s|)
      (P.continuous.abs.add Q.continuous.abs).continuousOn
    refine ⟨Icc (s - 1) (s + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    refine Integrable.mono' (g := fun _ => B) (integrable_const B) hT.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    refine le_trans ?_ ((le_abs_self _).trans (hB x hx))
    rw [logTailR, Real.norm_eq_abs]
    split_ifs
    · linarith [abs_nonneg (Q.eval x)]
    · linarith [abs_nonneg (P.eval x)]
  · refine ((hP 2).comp tendsto_exp_atBot_nhdsGT).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with s hs
    simp [logTailR, hs]
  · filter_upwards [eventually_le_atBot (-1)] with s hs
    nlinarith
  · refine ((hQ 2).comp tendsto_exp_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp [logTailR, not_lt.2 hs]
  · filter_upwards [eventually_ge_atTop 1] with s hs
    nlinarith

theorem fpable_pvCut {c₀ c₁ ε : ℝ} {S : Set ℝ} (ha : 0 < a) (hε : 0 < ε) (hS : S.Finite)
    (hc : ∀ u > 0, u ≠ a → u ∉ S → ContinuousAt f u) (hl : ∀ u > 0, u ≠ a → LogBdd f u)
    (h0 : MwordReg (𝓝[>] 0) f c₀) (h1 : MwordReg atTop f c₁) : FPable (pvCut a ε f) := by
  have hcL (u : ℝ) (hu : 0 < u) : ContinuousAt (fun u => |log (u / a)|) u :=
    ((continuousAt_id.div_const a).log (div_pos hu ha).ne').abs
  have hin (u : ℝ) (hu : 0 < u) (h : |log (u / a)| < ε) : pvCut a ε f =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [(hcL u hu).eventually_lt_const h] with x hx using ite_eq_left hx.le
  have ha0 : |log (a / a)| < ε := by simpa [div_self ha.ne'] using hε
  refine fpable_of_reg (S := S ∪ {a * exp ε, a * exp (-ε)}) (hS.union (by simp))
    (fun u hu hS => ?_) (fun u hu => ?_) (h0.congr (pvCut_zero ha ε f).symm)
    (h1.congr (pvCut_atTop ha ε f).symm)
  · simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hS
    rcases lt_trichotomy |log (u / a)| ε with h | h | h
    · exact continuousAt_const.congr (hin u hu h).symm
    · exfalso
      have e {t : ℝ} (ht : log (u / a) = t) : u = a * exp t := by
        rw [← ht, exp_log (div_pos hu ha)]; field_simp
      rcases abs_eq hε.le |>.1 h with h | h
      · exact hS.2.1 (e h)
      · exact hS.2.2 (e h)
    · have hua : u ≠ a := fun e => by rw [e] at h; linarith
      refine (hc u hu hua hS.1).congr ?_
      filter_upwards [(hcL u hu).eventually_const_lt h] with x hx
      exact (ite_eq_right (not_le.2 hx)).symm
  · by_cases hua : u = a
    · subst hua
      exact .of_continuousAt (continuousAt_const.congr (hin u hu ha0).symm)
    · obtain ⟨C, hC⟩ := hl u hu hua
      refine ⟨C, hC.mono fun x hx => ?_⟩
      unfold pvCut
      split_ifs
      · rw [abs_zero]; exact (abs_nonneg _).trans hx
      · exact hx

/-! ### The principal value from one primitive -/

/-- The principal value at `a` from a primitive with a logarithm at `a` and a limit at `b`. -/
theorem hasPVFP_of_primitive {G φ : ℝ → ℝ} {κ ℓ ℓ' v : ℝ} (ha : 0 < a) (hba : b ≠ a)
    (hd : ∀ u > 0, u ≠ a → u ≠ b → HasDerivAt G (φ u / u) u)
    (h0 : MwordReg (𝓝[>] 0) G 0) (h1 : MwordReg atTop G v)
    (hl : Tendsto (fun u => G u - κ * log |u - a|) (𝓝[≠] a) (𝓝 ℓ))
    (hb : Tendsto G (𝓝[≠] b) (𝓝 ℓ')) (hb0 : 0 < b)
    (hE : ∀ ε > 0, FPable (pvCut a ε φ)) : HasPVFP φ a v := by
  set H := Function.update G b ℓ' with hH
  have hHG (u : ℝ) (hu : u ≠ b) : H =ᶠ[𝓝 u] G := by
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx using Function.update_of_ne hx _ _
  have hcH (u : ℝ) (hu : 0 < u) (hua : u ≠ a) : ContinuousAt H u := by
    by_cases h : u = b
    · subst h; exact continuousAt_update_same.2 hb
    · exact ((hd u hu hua h).continuousAt).congr (hHG u h).symm
  have hdH (u : ℝ) (hu : 0 < u) (hua : u ≠ a) (hub : u ≠ b) : HasDerivAt H (φ u / u) u :=
    (hd u hu hua hub).congr_of_eventuallyEq (hHG u hub)
  have hz : MwordReg (𝓝[>] 0) H 0 := by
    refine h0.congr ?_
    filter_upwards [Ioo_mem_nhdsGT hb0] with x hx using (Function.update_of_ne hx.2.ne _ _).symm
  have ht : MwordReg atTop H v := by
    refine h1.congr ?_
    filter_upwards [eventually_gt_atTop b] with x hx using
      (Function.update_of_ne hx.ne' _ _).symm
  have hlH : Tendsto (fun u => H u - κ * log |u - a|) (𝓝[≠] a) (𝓝 ℓ) := by
    refine hl.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hHG a hba.symm)] with u hu
    rw [hu]
  refine ⟨fun ε => v - (H (a * exp ε) - H (a * exp (-ε))), fun ε hε => ?_, ?_⟩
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
    have hcl : ContinuousOn (fun u => H (min u α) + H (max u β) - H β) (Ioi 0) := by
      intro u hu
      have h1 : ContinuousAt H (min u α) :=
        hcH _ (lt_min hu hα0) ((min_le_right _ _).trans_lt hαa).ne
      have h2 : ContinuousAt H (max u β) :=
        hcH _ (lt_max_of_lt_left hu) (haβ.trans_le (le_max_right _ _)).ne'
      have h3 : ContinuousAt (fun u => min u α) u := by fun_prop
      have h4 : ContinuousAt (fun u => max u β) u := by fun_prop
      exact (((ContinuousAt.comp (f := fun u => min u α) (g := H) h1 h3).add
        (ContinuousAt.comp (f := fun u => max u β) (g := H) h2 h4)).sub
          continuousAt_const).continuousWithinAt
    have hr0 : MwordReg (𝓝[>] 0) (fun u => H (min u α) + H (max u β) - H β) 0 := by
      refine hz.congr ?_
      filter_upwards [Ioo_mem_nhdsGT hα0] with u hu
      rw [min_eq_left hu.2.le, max_eq_right (by linarith [hu.2])]; ring
    have hr1 : MwordReg atTop (fun u => H (min u α) + H (max u β) - H β) (v - (H β - H α)) := by
      refine (ht.sub (mwordReg_const _ (H β - H α))).congr ?_
      filter_upwards [eventually_ge_atTop β] with u hu
      rw [min_eq_right (by linarith), max_eq_left hu]; ring
    have h := hasFP_of_primitive_off (f := pvCut a ε φ) (S := {α, β, b})
      (Set.Finite.countable (by simp)) hcl (fun u hu hS => ?_) (hE ε hε) hr0 hr1
    · simpa using h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hS
    obtain ⟨h1, h2, h3⟩ := hS
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [show pvCut a ε φ u = φ u from ite_eq_right fun h' =>
        absurd ((hlog u hu).1 h').1 (not_le.2 h)]
      refine (hdH u hu (by linarith) h3).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [min_eq_left (le_of_lt hx), max_eq_right (by linarith [mem_Iio.1 hx])]; ring
    rcases lt_or_gt_of_ne h2 with h' | h'
    · rw [show pvCut a ε φ u = 0 from ite_eq_left ((hlog u hu).2 ⟨h.le, h'.le⟩), zero_div]
      refine (hasDerivAt_const u (H α)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h h'] with x hx
      rw [min_eq_right hx.1.le, max_eq_right hx.2.le]; ring
    · rw [show pvCut a ε φ u = φ u from ite_eq_right fun h'' =>
        absurd ((hlog u hu).1 h'').2 (not_le.2 h')]
      refine ((hdH u hu (by linarith) h3).const_add (H α - H β)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h'] with x hx
      rw [min_eq_right (by linarith [mem_Ioi.1 hx]), max_eq_left (le_of_lt hx)]; ring
  · -- the jump tends to zero because the logarithm is even
    have hexp {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 0)) (h0 : ∀ ε > 0, s ε ≠ 0) :
        Tendsto (fun ε => a * exp (s ε)) (𝓝[>] 0) (𝓝[≠] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_exp.tendsto 0).comp hs).const_mul a
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        have h2 : a * exp (s ε) = a * 1 := by simpa using h
        exact h0 ε hε (exp_eq_one_iff _ |>.1 (mul_left_cancel₀ ha.ne' h2))
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by simpa using hid.neg
    have hp := hexp hid fun ε hε => (ne_of_gt hε)
    have hm := hexp hneg fun ε hε => (neg_ne_zero.2 (ne_of_gt hε))
    have h := ((hlH.comp hp).sub (hlH.comp hm)).add (hid.const_mul κ)
    simp only [sub_self, mul_zero, add_zero] at h
    have h' := h.const_sub v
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
    simp only [Function.comp_apply]
    rw [e4]
    ring

theorem HasPVFP.add {φ ψ : ℝ → ℝ} {v v' : ℝ} (h : HasPVFP φ a v) (h' : HasPVFP ψ a v') :
    HasPVFP (fun u => φ u + ψ u) a (v + v') := by
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨c', hc', ht'⟩ := h'
  exact ⟨fun ε => c ε + c' ε, fun ε hε => ((hc ε hε).add (hc' ε hε)).congr fun u _ =>
    (pvCut_add a ε φ ψ u).symm, ht.add ht'⟩

theorem HasPVFP.const_mul {φ : ℝ → ℝ} {v : ℝ} (h : HasPVFP φ a v) (k : ℝ) :
    HasPVFP (fun u => k * φ u) a (k * v) := by
  obtain ⟨c, hc, ht⟩ := h
  refine ⟨fun ε => k * c ε, fun ε hε => ((hc ε hε).const_mul k).congr fun u _ => ?_, ht.const_mul k⟩
  unfold pvCut; split_ifs <;> simp

/-- Values at `b` and at the pole `a` do not matter. -/
theorem HasPVFP.congr {φ ψ : ℝ → ℝ} {v : ℝ} (h : HasPVFP φ a v) (ha : 0 < a)
    (e : ∀ u > 0, u ≠ a → u ≠ b → ψ u = φ u) : HasPVFP ψ a v := by
  obtain ⟨c, hc, ht⟩ := h
  refine ⟨c, fun ε hε => (hc ε hε).congr_ae ?_, ht⟩
  have h1 : ∀ᵐ x ∂dlogMeasure, x ≠ b := by
    refine ae_dlog_iff.2 ?_
    filter_upwards [Measure.ae_ne volume (log b)] with s hs h'
    exact hs (by rw [← h', log_exp])
  filter_upwards [h1, ae_dlog_pos] with x hx hx0
  unfold pvCut
  split_ifs with h'
  · rfl
  · refine (e x hx0 (fun e' => h' ?_) hx).symm
    rw [e', div_self ha.ne', log_one, abs_zero]; exact hε.le

/-! ### Words with a second vanishing letter -/

/-- **Two vanishing letters.** Let `0 < b < a`. The word `w` has nonnegative letters and letters
`-b` in any position, not two of them in front. -/
theorem hasPVFP_two {w : List ℝ} (hb : 0 < b) (hab : b < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r = -b)
    (hd : w.head? ≠ some (-b) ∨ w.tail.head? ≠ some (-b)) :
    HasPVFP (fun u => u * (u - a)⁻¹ * mwordGlue b mword w u) a
      (mwordGlueInf b (mwordGlueInf (a - b) mwordInf) (-a :: w)) := by
  have ha : 0 < a := hb.trans hab
  have hα : 0 < a - b := sub_pos.2 hab
  have c1 := mwordCont_mword.glue hb
  have c2 := (mwordCont_mword.glue hα).glue hb
  -- letters
  have l1 : ∀ r ∈ w, (0 ≤ r ∨ r ≤ -b) ∧ 0 ≤ r + b := fun r hr => by
    rcases hw r hr with h | rfl
    · exact ⟨Or.inl h, by positivity⟩
    · exact ⟨Or.inr le_rfl, by simp⟩
  have l2 : ∀ r ∈ -a :: w, (0 ≤ r ∨ r ≤ -b) ∧ (0 ≤ r + b ∨ r + b ≤ -(a - b)) ∧
      0 ≤ r + b + (a - b) := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨Or.inr (by linarith), Or.inr (by linarith), by linarith⟩
    · exact ⟨(l1 r hr).1, Or.inl (l1 r hr).2, by linarith [(l1 r hr).2]⟩
  -- the inner function is the same in both continuations
  have e (u : ℝ) (hu : u ≠ a) :
      mwordGlue b (mwordGlue (a - b) mword) w u = mwordGlue b mword w u := by
    rw [mwordGlue.eq_1 b (mwordGlue (a - b) mword), mwordGlue.eq_1 b mword]
    split_ifs with h
    · rfl
    · refine mwordConv_congr fun x y hxy => ?_
      have := mwordGlue_of_nonneg hα (map_letters (P := (0 ≤ ·)) hxy fun r hr => (l1 r hr).2)
        (u := u - b) (fun h => hu (by linarith))
      rw [← this]
  set W := mwordGlue b mword w with hW
  have hcW (u : ℝ) (hu : 0 < u) (hub : u ≠ b) : ContinuousAt W u := by
    rcases w with - | ⟨c, w⟩
    · exact continuousAt_const.congr (Eventually.of_forall fun u => (c1.nil u).symm)
    · exact (c1.deriv c w l1 u hu (by simpa using hub)).continuousAt
  have hlW : LogBdd W b := by
    rcases hd with hd | hd
    · exact .of_tendsto (κ := 0) (by simpa using mwordCont_mword.glue_tendsto hb l1 hd)
    · by_cases h : w.head? = some (-b)
      · obtain ⟨v, rfl⟩ : ∃ v, w = -b :: v := by
          cases w with
          | nil => simp at h
          | cons c v => exact ⟨v, by simpa using h⟩
        exact .of_tendsto (mwordCont_mword.glue_pole hb l1 hd)
      · exact .of_tendsto (κ := 0) (by simpa using mwordCont_mword.glue_tendsto hb l1 h)
  have hr : ∀ u, u ≠ a → ContinuousAt (fun u => u * (u - a)⁻¹) u := fun u hu =>
    continuousAt_id.mul ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hu))
  -- the residue at `a`
  have hpole : ∃ κ ℓ, Tendsto (fun u => mwordGlue b (mwordGlue (a - b) mword) (-a :: w) u -
      κ * log |u - a|) (𝓝[≠] a) (𝓝 ℓ) := by
    have hx (x : List ℝ) (hxy : ∃ y, x ++ y = -a :: w) : ∃ κ ℓ, Tendsto (fun t =>
        mwordGlue (a - b) mword (x.map (· + b)) t - κ * log |t - (a - b)|) (𝓝[≠] (a - b))
          (𝓝 ℓ) := by
      obtain ⟨y, hxy⟩ := hxy
      cases x with
      | nil =>
        refine ⟨0, 1, tendsto_const_nhds.congr fun u => ?_⟩
        rw [List.map_nil, (mwordCont_mword.glue hα).nil]; ring
      | cons c x =>
        obtain ⟨rfl, hxy'⟩ : c = -a ∧ x ++ y = w := by simpa using hxy
        have hl : ∀ r ∈ x.map (· + b), 0 ≤ r :=
          map_letters (P := (0 ≤ ·)) hxy' fun r hr => (l1 r hr).2
        have h := mwordCont_mword.glue_pole hα (w := x.map (· + b)) (fun r hr => ?_) fun h => ?_
        · rw [show -(a - b) = -a + b by ring] at h
          exact ⟨_, _, h⟩
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact ⟨Or.inr le_rfl, by simp⟩
          · exact ⟨Or.inl (hl r hr), by linarith [hl r hr]⟩
        · linarith [hl _ (List.mem_of_mem_head? h)]
    choose! κ ℓ h using hx
    have h := mwordGlue_pole_right (a := b) (w := -a :: w) (R := mwordGlue (a - b) mword) hα
      fun x y hxy => h x ⟨y, hxy⟩
    rw [sub_add_cancel] at h
    exact ⟨_, _, h⟩
  obtain ⟨κ, ℓ, hκ⟩ := hpole
  refine hasPVFP_of_primitive ha hab.ne (fun u hu hua hub => ?_) ?_ (c2.atTop _ l2) hκ
    ((mwordCont_mword.glue hα).glue_tendsto hb l2 (by simpa using hab.ne')) hb fun ε hε => ?_
  · refine (c2.deriv (-a) w l2 u hu ?_).congr_deriv ?_
    · simpa [hub] using fun h => hua (by linarith)
    · rw [e u hua, ← sub_eq_add_neg]; field_simp
  · have h := (mword_reg_zero_any hb (w := -a :: w) fun r hr => (l2 r hr).1)
    simpa using h.congr (c2.near _ l2).symm
  · have h0 : HasDerivAt (fun u => u * (u - a)⁻¹) (-a)⁻¹ 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).mul (((hasDerivAt_id (0 : ℝ)).sub_const a).inv
        (by simpa using ha.ne'))).congr_deriv ?_
      simp
    have h1 : MwordReg atTop (fun u => u * (u - a)⁻¹) 1 := by
      have h2 : MwordReg atTop (fun u => u * (u - a)⁻¹ - 1) 0 := by
        refine ⟨0, coeff_zero 0, fun n => ?_⟩
        simp only [eval_zero, sub_zero]
        refine mword_remainder_atTop (A := 2 * a) (δ := 1) one_pos ?_ n
        filter_upwards [eventually_ge_atTop (2 * a)] with u hu
        have h3 : 0 < u - a := by linarith
        have h4 : 0 < u := by linarith
        rw [show u * (u - a)⁻¹ - 1 = a / (u - a) by field_simp; ring, rpow_neg_one,
          abs_of_pos (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ h3 h4]
        nlinarith
      simpa using h2.add (mwordReg_const atTop 1)
    exact fpable_pvCut (S := {b}) ha hε (finite_singleton b)
      (fun u hu hua hub => (hr u hua).mul (hcW u hu hub))
      (fun u hu hua => by
        by_cases hub : u = b
        · exact hub ▸ hlW.mul (hr b hab.ne)
        · exact .of_continuousAt ((hr u hua).mul (hcW u hu hub)))
      ((mwordReg_of_hasDerivAt h0).mul ((mword_reg_zero_any hb fun r hr => (l1 r hr).1).congr
        (c1.near _ fun r hr => l1 r hr).symm))
      (h1.mul (c1.atTop _ l1))

end QED.Polylog
