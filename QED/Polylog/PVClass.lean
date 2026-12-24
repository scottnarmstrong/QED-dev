/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVFinitePart
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial

/-!
# Class E outside a neighbourhood of the pole

`pvCut a ε f` is in class E for `f` a function of a ratio `(α u + β) / (u + c)` which is continuous
outside `a` and differentiable at the values of the ratio at `0` and at `∞`, and for products of
such functions with `log (1 + u / c)`. This gives `FPable` for the cut functions in `HasPVFP`.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology

namespace QED.Polylog

variable {a ε : ℝ} {f g : ℝ → ℝ}

theorem pvCut_add (a ε : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    pvCut a ε (fun u => f u + g u) u = pvCut a ε f u + pvCut a ε g u := by
  unfold pvCut; split_ifs <;> simp

theorem pvCut_mul (a ε : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    pvCut a ε (fun u => f u * g u) u = pvCut a ε f u * pvCut a ε g u := by
  unfold pvCut; split_ifs <;> simp

theorem pvCut_measurable (a ε : ℝ) (hf : Measurable f) : Measurable (pvCut a ε f) := by
  unfold pvCut
  refine Measurable.ite ?_ measurable_const hf
  exact measurableSet_le (by fun_prop) measurable_const

theorem pvCut_zero (ha : 0 < a) (ε : ℝ) (f : ℝ → ℝ) : pvCut a ε f =ᶠ[𝓝[>] 0] f := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < a * exp (-|ε| - 1) by positivity)] with u hu
  refine ite_eq_right fun h => ?_
  have h1 : log (u / a) < -|ε| - 1 := by
    rw [log_lt_iff_lt_exp (div_pos hu.1 ha), div_lt_iff₀ ha, mul_comm]; exact hu.2
  linarith [(abs_le.1 h).1, le_abs_self ε]

theorem pvCut_atTop (ha : 0 < a) (ε : ℝ) (f : ℝ → ℝ) : pvCut a ε f =ᶠ[atTop] f := by
  filter_upwards [eventually_gt_atTop (a * exp |ε|)] with u hu
  have hu0 : 0 < u := lt_trans (by positivity) hu
  refine ite_eq_right fun h => ?_
  have h1 : |ε| < log (u / a) := by
    rw [lt_log_iff_exp_lt (div_pos hu0 ha), lt_div_iff₀ ha, mul_comm]; exact hu
  linarith [(abs_le.1 h).2, le_abs_self ε]

/-- Bounded on compact subsets of `(0, ∞)`. -/
def BddLoc (f : ℝ → ℝ) : Prop := ∀ m M : ℝ, 0 < m → ∃ C, ∀ u ∈ Icc m M, |f u| ≤ C

/-- Local bounds from bounds near every point. -/
theorem bddLoc_of_nhds {f : ℝ → ℝ} (h : ∀ u > 0, ∃ C, ∀ᶠ x in 𝓝 u, |f x| ≤ C) : BddLoc f := by
  intro m M hm
  refine isCompact_Icc.induction_on (p := fun s => ∃ C, ∀ u ∈ s, |f u| ≤ C) ⟨0, by simp⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun u hu => hC u (hst hu)⟩)
    (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun u hu => hu.elim
      (fun h => (hC u h).trans (le_max_left _ _)) fun h => (hD u h).trans (le_max_right _ _)⟩)
    fun u hu => ?_
  obtain ⟨C, hC⟩ := h u (hm.trans_le hu.1)
  exact ⟨_, nhdsWithin_le_nhds hC, C, fun x hx => hx⟩

/-- Class E from the two ends. -/
theorem classE_of_ends (hm : Measurable f) (hb : BddLoc f) {η C : ℝ} (hη : 0 < η) {P Q : ℝ[X]}
    (h0 : ∀ᶠ u in 𝓝[>] 0, |f u - P.eval (log u)| ≤ C * u ^ η)
    (h1 : ∀ᶠ u in atTop, |f u - Q.eval (log u)| ≤ C * u ^ (-η)) : ClassE f := by
  obtain ⟨m, hm0, h0⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h0
  obtain ⟨M, h1⟩ := eventually_atTop.1 h1
  have hm0 : 0 < m := hm0
  have bd (R : ℝ[X]) {m M : ℝ} (hm : 0 < m) : ∃ D, ∀ u ∈ Icc m M, |f u - R.eval (log u)| ≤ D := by
    obtain ⟨D, hD⟩ := hb m M hm
    have hc : ContinuousOn (fun u => R.eval (log u)) (Icc m M) :=
      R.continuous.comp_continuousOn (continuousOn_log.mono fun u hu =>
        (hm.trans_le hu.1).ne')
    obtain ⟨D', hD'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨D + D', fun u hu => (abs_sub _ _).trans (add_le_add (hD u hu) (hD' u hu))⟩
  obtain ⟨D, hD⟩ := bd P (m := m) (M := 1) hm0
  obtain ⟨D', hD'⟩ := bd Q (m := 1) (M := M) one_pos
  refine ⟨hm.aestronglyMeasurable, η, hη, max |C| (max (|D| / m ^ η) (|D'| / M ^ (-η))), P, Q,
    fun u hu hu1 => ?_, fun u hu => ?_⟩
  · have hu' : 0 < u ^ η := rpow_pos_of_pos hu η
    rcases lt_or_ge u m with h | h
    · refine (h0 ⟨hu, h⟩).trans (mul_le_mul_of_nonneg_right ?_ hu'.le)
      exact (le_abs_self C).trans (le_max_left _ _)
    · have hm' : 0 < m ^ η := rpow_pos_of_pos hm0 η
      calc |f u - P.eval (log u)| ≤ |D| := (hD u ⟨h, hu1⟩).trans (le_abs_self D)
        _ = |D| / m ^ η * m ^ η := by field_simp
        _ ≤ _ := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
          (rpow_le_rpow hm0.le h hη.le) hm'.le ((abs_nonneg C).trans (le_max_left _ _))
  · have hu0 : 0 < u := one_pos.trans_le hu
    have hu' : 0 < u ^ (-η) := rpow_pos_of_pos hu0 _
    rcases le_total M u with h | h
    · refine (h1 u h).trans (mul_le_mul_of_nonneg_right ?_ hu'.le)
      exact (le_abs_self C).trans (le_max_left _ _)
    · have hM' : 0 < M ^ (-η) := rpow_pos_of_pos (hu0.trans_le h) _
      calc |f u - Q.eval (log u)| ≤ |D'| := (hD' u ⟨hu, h⟩).trans (le_abs_self D')
        _ = |D'| / M ^ (-η) * M ^ (-η) := by field_simp
        _ ≤ _ := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
          (rpow_le_rpow_of_nonpos hu0 h (by linarith)) hM'.le
            ((abs_nonneg C).trans (le_max_left _ _))

/-- Changing a class E function on a compact set. -/
theorem ClassE.of_eventuallyEq (hg : ClassE g) (hm : Measurable f) (hb : BddLoc f)
    (h0 : f =ᶠ[𝓝[>] 0] g) (h1 : f =ᶠ[atTop] g) : ClassE f := by
  obtain ⟨-, η, hη, C, P, Q, hP, hQ⟩ := hg
  refine classE_of_ends hm hb hη (P := P) (Q := Q) (C := C) ?_ ?_
  · filter_upwards [h0, Ioo_mem_nhdsGT one_pos] with u hu hu1
    rw [hu]; exact hP u hu1.1 hu1.2.le
  · filter_upwards [h1, eventually_ge_atTop 1] with u hu hu1
    rw [hu]; exact hQ u hu1

theorem bddLoc_pvCut (ha : 0 < a) (hε : 0 < ε) (hf : ∀ u > 0, u ≠ a → ContinuousAt f u) :
    BddLoc (pvCut a ε f) := by
  intro m M hm
  have hc : ContinuousOn (fun u => |log (u / a)|) (Icc m M) := by
    refine (ContinuousOn.log (by fun_prop) fun u hu => ?_).abs
    exact (div_pos (hm.trans_le hu.1) ha).ne'
  have hK : IsCompact (Icc m M ∩ (fun u => |log (u / a)|) ⁻¹' Ici ε) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := f) fun u hu =>
    (hf u (hm.trans_le hu.1.1) fun h => by
      have h2 : ε ≤ |log (u / a)| := hu.2
      rw [h, div_self ha.ne', log_one, abs_zero] at h2
      linarith).continuousWithinAt
  refine ⟨max C 0, fun u hu => ?_⟩
  unfold pvCut
  split_ifs with h
  · simp
  · exact (hC u ⟨hu, (not_le.1 h).le⟩).trans (le_max_left _ _)

/-- **A function of a ratio.** -/
theorem classE_pvCut_ratio (ha : 0 < a) (hε : 0 < ε) (hg : Measurable g) {α β c g₀ g₁ : ℝ}
    (hc : 0 < c) (hcont : ∀ u > 0, u ≠ a → ContinuousAt g ((α * u + β) / (u + c)))
    (h0 : HasDerivAt g g₀ (β / c)) (h1 : HasDerivAt g g₁ α) :
    ClassE (pvCut a ε fun u => g ((α * u + β) / (u + c))) := by
  have near {φ : ℝ → ℝ} {φ' : ℝ} (h : HasDerivAt φ φ' 0) :
      ∃ C, ∀ᶠ u in 𝓝[>] 0, |φ u - φ 0| ≤ C * u ^ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := h.isBigO_sub.bound
    refine ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with y hy hy0
    simpa [abs_of_pos (mem_Ioi.1 hy0)] using hy
  have r0 : HasDerivAt (fun u : ℝ => (α * u + β) / (u + c)) ((α * c - β) / c ^ 2) 0 := by
    have h : (0 : ℝ) + c ≠ 0 := by linarith
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul α).add_const β).div
      ((hasDerivAt_id (0 : ℝ)).add_const c) h).congr_deriv ?_
    simp
  have r1 : HasDerivAt (fun s : ℝ => (α + β * s) / (1 + c * s)) (β - α * c) 0 := by
    have h : (1 : ℝ) + c * 0 ≠ 0 := by simp
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul β).const_add α).div
      (((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1) h).congr_deriv ?_
    simp
  obtain ⟨C, hC⟩ := near (φ := fun u => g ((α * u + β) / (u + c)))
    (HasDerivAt.comp (h₂ := g) 0 (by simpa using h0) r0)
  obtain ⟨C', hC'⟩ := near (φ := fun s => g ((α + β * s) / (1 + c * s)))
    (HasDerivAt.comp (h₂ := g) 0 (by simpa using h1) r1)
  simp only [mul_zero, zero_add, add_zero, div_one] at hC hC'
  refine classE_of_ends (η := 1) (C := max C C') (P := Polynomial.C (g (β / c)))
    (Q := Polynomial.C (g α)) (pvCut_measurable _ _ (hg.comp (by fun_prop)))
    (bddLoc_pvCut ha hε fun u hu hne => ?_) one_pos ?_ ?_
  · refine ContinuousAt.comp (g := g) (hcont u hu hne) ?_
    fun_prop (disch := linarith)
  · filter_upwards [hC, pvCut_zero ha ε (fun u => g ((α * u + β) / (u + c))),
      self_mem_nhdsWithin] with u h2 h3 hu
    rw [h3, eval_C]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (le_of_lt hu) _))
  · filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually hC',
      pvCut_atTop ha ε (fun u => g ((α * u + β) / (u + c))), eventually_gt_atTop 0] with u h2 h3 hu
    rw [h3, eval_C, rpow_neg hu.le, rpow_one]
    rw [rpow_one] at h2
    have e : (α + β * u⁻¹) / (1 + c * u⁻¹) = (α * u + β) / (u + c) := by
      have h4 : u + c ≠ 0 := by linarith
      have h5 : 1 + c * u⁻¹ ≠ 0 := by positivity
      field_simp
    rw [e] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 hu.le))

/-- `log (u + c)`, cut at `a`. -/
theorem classE_pvCut_log (ha : 0 < a) (hε : 0 < ε) {c : ℝ} (hc : 0 < c) :
    ClassE (pvCut a ε fun u => log (u + c)) := by
  have h1 := classE_pvCut_ratio (g := log) ha hε measurable_log (α := 1) (β := c) (c := 1) one_pos
    (fun u hu _ => continuousAt_log (by positivity)) (by simpa using hasDerivAt_log hc.ne')
    (by simpa using hasDerivAt_log one_ne_zero)
  have h2 : ClassE fun u => log (u + 1) := by
    refine ((classE_logTail 0 X).add (classE_of_ends (f := fun u => log (u + 1) - logTail 0 X u)
      (P := 0) (Q := 0) (η := 1) (C := 1) ?_ (fun m M hm => ?_) one_pos ?_ ?_)).congr
        fun u _ => by ring
    · refine (measurable_log.comp (by fun_prop)).sub ?_
      unfold logTail
      exact Measurable.ite measurableSet_Iio (by simp) (by simpa using measurable_log)
    · refine ⟨log (|M| + 1) + (|log m| + |log M|), fun u hu => ?_⟩
      have hu0 := hm.trans_le hu.1
      have hM : u ≤ |M| := hu.2.trans (le_abs_self M)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (log_nonneg (by linarith))]
        exact log_le_log (by linarith) (by linarith)
      · have h3 : |log u| ≤ |log m| + |log M| := by
          have h4 := log_le_log hm hu.1
          have h5 := log_le_log hu0 hu.2
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (log m), abs_nonneg (log M)]
          · linarith [le_abs_self (log M), abs_nonneg (log m)]
        unfold logTail
        split_ifs
        · simpa using add_nonneg (abs_nonneg (log m)) (abs_nonneg (log M))
        · simpa using h3
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
      have h3 := log_le_sub_one_of_pos (show 0 < u + 1 by linarith [hu.1])
      have h4 := log_nonneg (show 1 ≤ u + 1 by linarith [hu.1])
      simp only [logTail, ite_eq_left hu.2, eval_zero, sub_zero, rpow_one, one_mul]
      rw [abs_of_nonneg h4]; linarith
    · filter_upwards [eventually_ge_atTop 1] with u hu
      have hu0 : 0 < u := by linarith
      simp only [logTail, ite_eq_right (not_lt.2 hu), eval_zero, sub_zero, eval_X, one_mul]
      rw [rpow_neg_one, ← log_div (by linarith) hu0.ne', abs_of_nonneg]
      · refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        field_simp; ring
      · refine log_nonneg ?_
        rw [le_div_iff₀ hu0]; linarith
  have h3 : ClassE (pvCut a ε fun _ => 1) := by
    simpa using classE_pvCut_ratio (g := fun _ => 1) ha hε measurable_const (α := 1) (β := 1)
      one_pos (fun u _ _ => continuousAt_const) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
  refine (h1.add (h3.mul h2)).congr fun u hu => ?_
  unfold pvCut
  split_ifs
  · simp
  · change log ((1 * u + c) / (u + 1)) + 1 * log (u + 1) = log (u + c)
    rw [one_mul, one_mul, log_div (by linarith) (by linarith)]; ring

end QED.Polylog
