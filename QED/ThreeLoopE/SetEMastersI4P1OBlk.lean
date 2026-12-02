/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1STau
public import QED.ThreeLoopD.SetDMastersI3FValE3
public import QED.TwoLoop.UnitXXiDilog

/-!
# Set (e), master I₄: dilogarithmic primitives for the `τ`-integral

The bracket `QED.ThreeLoopE.i4TBr a c τ` of `QED.ThreeLoopE.SetEMastersI4P1STau` is, on each
of its `τ`-intervals, a rational function of `τ` times at most one logarithm of a linear form.
After partial fractions every term is one of the following, with a primitive built from the
dilogarithm `dilogI` on `(-∞, 1)` (`QED.TwoLoop.UnitXClose.dilogI`) or `Li₂` on `[-1, 1]`:

* `log (t + u)/(t + v)`: `i4OM v u t = log² (t + v)/2 + dilogI ((v - u)/(t + v))`, for
  `t + u, t + v > 0`;
* `log (w - t)/(t + v)`: `i4OR v w t = log (w + v) log (t + v) - Li₂ ((t + v)/(w + v))`, for
  `-v < t < w`; it is continuous up to `t = w`;
* `log (t + u)/(t + v)²`: `i4OQ v u t = -log (t + u)/(t + v) + (log (t + u) - log (t + v))/(v - u)`;
* `log (t + v)/(t + v)`: `log² (t + v)/2`; `1/(t + v)`: `log (t + v)`; `1/(t + v)²`: `-1/(t + v)`.

The integral over `(x₀, ∞)` of a function that is, off two points `x₁, x₂`, the difference of
an upper part with primitives on `(x₀, x₁)`, `(x₁, ∞)` and a lower part with primitives on
`(x₀, x₂)`, `(x₂, ∞)` is the sum of the endpoint values (`QED.ThreeLoopE.i4O_split`).

## Main definitions

* `QED.ThreeLoopE.i4OM`, `QED.ThreeLoopE.i4OR`, `QED.ThreeLoopE.i4OQ`.

## Main results

* `QED.ThreeLoopE.hasDerivAt_i4OM`, `QED.ThreeLoopE.hasDerivAt_i4OR`,
  `QED.ThreeLoopE.hasDerivAt_i4OQ`, `QED.ThreeLoopE.continuousOn_i4OR`.
* `QED.ThreeLoopE.i4O_tendsto_log_sq_sub`, `QED.ThreeLoopE.i4O_tendsto_log_sub`.
* `QED.ThreeLoopE.i4O_split`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open QED.TwoLoop.UnitXClose QED.Polylog

namespace QED.ThreeLoopE

/-- A primitive of `log (t + u)/(t + v)`. -/
noncomputable def i4OM (v u t : ℝ) : ℝ := log (t + v) ^ 2 / 2 + dilogI ((v - u) / (t + v))

/-- A primitive of `log (w - t)/(t + v)` on `(-v, w)`. -/
noncomputable def i4OR (v w t : ℝ) : ℝ := log (w + v) * log (t + v) - Li₂ ((t + v) / (w + v))

/-- A primitive of `log (t + u)/(t + v)²` (`u ≠ v`). -/
noncomputable def i4OQ (v u t : ℝ) : ℝ :=
  -(log (t + u) / (t + v)) + (log (t + u) - log (t + v)) / (v - u)

theorem hasDerivAt_log_add {v t : ℝ} (hv : 0 < t + v) :
    HasDerivAt (fun s => log (s + v)) (1 / (t + v)) t := by
  have := ((hasDerivAt_id t).add_const v).log hv.ne'
  simpa using this

theorem hasDerivAt_log_add_sq {v t : ℝ} (hv : 0 < t + v) :
    HasDerivAt (fun s => log (s + v) ^ 2 / 2) (log (t + v) / (t + v)) t := by
  have := ((hasDerivAt_log_add hv).pow 2).div_const 2
  refine this.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_neg_inv_add {v t : ℝ} (hv : 0 < t + v) :
    HasDerivAt (fun s => -(1 / (s + v))) (1 / (t + v) ^ 2) t := by
  have := (((hasDerivAt_id t).add_const v).inv hv.ne').neg
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp only [id]; field_simp
  · simp

/-- **`∂ₜ i4OM v u t = log (t + u)/(t + v)`.** -/
theorem hasDerivAt_i4OM {v u t : ℝ} (hv : 0 < t + v) (hu : 0 < t + u) :
    HasDerivAt (i4OM v u) (log (t + u) / (t + v)) t := by
  have hx : HasDerivAt (fun s => (v - u) / (s + v)) (-(v - u) / (t + v) ^ 2) t := by
    have := ((hasDerivAt_id t).add_const v).inv hv.ne'
    have := this.const_mul (v - u)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp; ring
    · simp [div_eq_mul_inv]
  have h1 : (v - u) / (t + v) < 1 := by rw [div_lt_one hv]; linarith
  have hD := (hasDerivAt_dilogI h1).comp t hx
  have := (hasDerivAt_log_add_sq hv).add hD
  refine this.congr_deriv ?_
  by_cases hvu : v = u
  · subst hvu; simp
  have hx0 : (v - u) / (t + v) ≠ 0 := div_ne_zero (sub_ne_zero.2 hvu) hv.ne'
  rw [dilogKer, ite_eq_right_iff.2 (fun h => absurd h hx0)]
  have e : 1 - (v - u) / (t + v) = (t + u) / (t + v) := by field_simp; ring
  rw [e, log_div hu.ne' hv.ne']
  have hvu' : v - u ≠ 0 := sub_ne_zero.2 hvu
  field_simp
  ring

/-- **`∂ₜ i4OR v w t = log (w - t)/(t + v)`** for `-v < t < w`. -/
theorem hasDerivAt_i4OR {v w t : ℝ} (hv : 0 < t + v) (hw : t < w) :
    HasDerivAt (i4OR v w) (log (w - t) / (t + v)) t := by
  have hwv : 0 < w + v := by linarith
  have hx : HasDerivAt (fun s => (s + v) / (w + v)) (1 / (w + v)) t := by
    have := ((hasDerivAt_id t).add_const v).div_const (w + v)
    simpa using this
  have hx0 : 0 < (t + v) / (w + v) := div_pos hv hwv
  have hx1 : (t + v) / (w + v) < 1 := by rw [div_lt_one hwv]; linarith
  have hL := (hasDerivAt_Li₂ (by rw [abs_of_pos hx0]; exact hx1) hx0.ne').comp t hx
  have := ((hasDerivAt_log_add hv).const_mul (log (w + v))).sub hL
  refine this.congr_deriv ?_
  have e : 1 - (t + v) / (w + v) = (w - t) / (w + v) := by field_simp; ring
  rw [e, log_div (by linarith) hwv.ne']
  field_simp
  ring

/-- **`∂ₜ i4OQ v u t = log (t + u)/(t + v)²`** (`u ≠ v`). -/
theorem hasDerivAt_i4OQ {v u t : ℝ} (hv : 0 < t + v) (hu : 0 < t + u) (hvu : v ≠ u) :
    HasDerivAt (i4OQ v u) (log (t + u) / (t + v) ^ 2) t := by
  have h1 := (hasDerivAt_log_add hu).div ((hasDerivAt_id t).add_const v) hv.ne'
  have h2 := ((hasDerivAt_log_add hu).sub (hasDerivAt_log_add hv)).div_const (v - u)
  have := h1.neg.add h2
  refine this.congr_deriv ?_
  have hvu' : v - u ≠ 0 := sub_ne_zero.2 hvu
  simp only [id]
  field_simp
  ring

theorem continuousOn_i4OR {v w x₀ : ℝ} (hv : 0 < x₀ + v) (hw : x₀ < w) :
    ContinuousOn (i4OR v w) (Icc x₀ w) := by
  have hwv : 0 < w + v := by linarith
  have hlog : ContinuousOn (fun s => log (s + v)) (Icc x₀ w) :=
    ContinuousOn.log (by fun_prop) fun s hs => by linarith [hs.1]
  have hLi : ContinuousOn (fun s => Li₂ ((s + v) / (w + v))) (Icc x₀ w) := by
    refine continuousOn_Li₂.comp (by fun_prop) fun s hs => ?_
    constructor
    · have : 0 ≤ (s + v) / (w + v) := div_nonneg (by linarith [hs.1]) hwv.le
      linarith
    · rw [div_le_one hwv]; linarith [hs.2]
  exact (hlog.const_smul (log (w + v))).sub hLi

/-- `(log² (t + v) - log² (t + w))/2 → 0`. -/
theorem i4O_tendsto_log_sq_sub {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun t => log (t + v) ^ 2 / 2 - log (t + w) ^ 2 / 2) atTop (𝓝 0) := by
  have h := (QED.ThreeLoopD.i3E_tendsto_log_sq_sub hw).sub
    (QED.ThreeLoopD.i3E_tendsto_log_sq_sub hv)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  ring

/-- `log (t + v) - log (t + w) → 0`. -/
theorem i4O_tendsto_log_sub {v w : ℝ} :
    Tendsto (fun t => log (t + v) - log (t + w)) atTop (𝓝 0) := by
  have h := QED.ThreeLoopD.i3E_tendsto_log_sub (p := -v) (q := w)
  simpa only [sub_neg_eq_add] using h

/-- `dilogI ((v - u)/(t + v)) → 0`. -/
theorem i4O_tendsto_dilogI {v u : ℝ} :
    Tendsto (fun t => dilogI ((v - u) / (t + v))) atTop (𝓝 0) :=
  QED.ThreeLoopD.i3E_tendsto_dilogI QED.ThreeLoopD.i3E_tendsto_div_add

/-- `i4OQ v u t → 0`. -/
theorem i4O_tendsto_i4OQ {v u : ℝ} : Tendsto (i4OQ v u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => log (t + u) / (t + v)) atTop (𝓝 0) := by
    have h := QED.ThreeLoopD.i3V_tendsto_log_div (α := 1) (β := u) (γ := 1) (δ := v) one_pos
      one_pos
    simpa only [one_mul] using h
  have h2 := (i4O_tendsto_log_sub (v := u) (w := v)).div_const (v - u)
  have := h1.neg.add h2
  rw [neg_zero, zero_div, add_zero] at this
  exact this

/-- `-(1/(t + v)) → 0`. -/
theorem i4O_tendsto_neg_inv {v : ℝ} : Tendsto (fun t => -(1 / (t + v))) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t + v) atTop atTop := tendsto_atTop_add_const_right _ v tendsto_id
  have := (tendsto_inv_atTop_zero.comp h).neg
  simpa [one_div] using this

theorem continuousOn_Ici_of_hasDerivAt {G g : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousWithinAt G (Ici x) x) (hd : ∀ t ∈ Ioi x, HasDerivAt G (g t) t) :
    ContinuousOn G (Ici x) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | h
  · exact hc
  · exact (hd t h).continuousAt.continuousWithinAt


/-- The case `x₁ ≤ x₂` of `QED.ThreeLoopE.i4O_split`. -/
theorem i4O_split_of_le {f u l G₁ G₂ H₁ H₂ : ℝ → ℝ} {x₀ x₁ x₂ gI hI : ℝ} (h₁ : x₀ < x₁)
    (h₁₂ : x₁ ≤ x₂) (hf : IntegrableOn f (Ioi x₀))
    (hfe : ∀ t, x₀ < t → t ≠ x₁ → t ≠ x₂ → f t = u t - l t)
    (hG₁ : ∀ t ∈ Ioo x₀ x₁, HasDerivAt G₁ (u t) t) (cG₁ : ContinuousOn G₁ (Icc x₀ x₁))
    (hG₂ : ∀ t ∈ Ioi x₁, HasDerivAt G₂ (u t) t) (cG₂ : ContinuousWithinAt G₂ (Ici x₁) x₁)
    (lG₂ : Tendsto G₂ atTop (𝓝 gI))
    (hH₁ : ∀ t ∈ Ioo x₀ x₂, HasDerivAt H₁ (l t) t) (cH₁ : ContinuousOn H₁ (Icc x₀ x₂))
    (hH₂ : ∀ t ∈ Ioi x₂, HasDerivAt H₂ (l t) t) (cH₂ : ContinuousWithinAt H₂ (Ici x₂) x₂)
    (lH₂ : Tendsto H₂ atTop (𝓝 hI)) :
    ∫ t in Ioi x₀, f t = (G₁ x₁ - G₁ x₀) + (gI - G₂ x₁) - ((H₁ x₂ - H₁ x₀) + (hI - H₂ x₂)) := by
  have h₂ : x₀ < x₂ := h₁.trans_le h₁₂
  have cG₂' := continuousOn_Ici_of_hasDerivAt cG₂ hG₂
  have cH₂' := continuousOn_Ici_of_hasDerivAt cH₂ hH₂
  have hii : ∀ {p q : ℝ}, x₀ ≤ p → p ≤ q → IntervalIntegrable f volume p q := by
    intro p q hp hpq
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    exact hf.mono_set fun s hs => lt_of_le_of_lt hp hs.1
  have e1 : ∫ t in x₀..x₁, f t = (G₁ x₁ - H₁ x₁) - (G₁ x₀ - H₁ x₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₁.le
      (cG₁.sub (cH₁.mono (Icc_subset_Icc_right h₁₂))) (fun t ht => ?_) (hii le_rfl h₁.le)
    rw [hfe t ht.1 ht.2.ne (ht.2.trans_le h₁₂).ne]
    exact (hG₁ t ht).sub (hH₁ t ⟨ht.1, ht.2.trans_le h₁₂⟩)
  have e2 : ∫ t in x₁..x₂, f t = (G₂ x₂ - H₁ x₂) - (G₂ x₁ - H₁ x₁) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₁₂
      ((cG₂'.mono Icc_subset_Ici_self).sub (cH₁.mono (Icc_subset_Icc_left h₁.le)))
      (fun t ht => ?_) (hii h₁.le h₁₂)
    rw [hfe t (h₁.trans ht.1) ht.1.ne' ht.2.ne]
    exact (hG₂ t ht.1).sub (hH₁ t ⟨h₁.trans ht.1, ht.2⟩)
  have e3 : ∫ t in Ioi x₂, f t = (gI - hI) - (G₂ x₂ - H₂ x₂) := by
    refine integral_Ioi_of_hasDerivAt_of_tendsto
      (((cG₂' x₂ (mem_Ici.2 h₁₂)).mono (Ici_subset_Ici.2 h₁₂)).sub cH₂) (fun t ht => ?_)
      (hf.mono_set (Ioi_subset_Ioi h₂.le)) (lG₂.sub lH₂)
    rw [hfe t (h₂.trans ht) (h₁₂.trans_lt ht).ne' ht.ne']
    exact (hG₂ t (h₁₂.trans_lt ht)).sub (hH₂ t ht)
  rw [← Ioc_union_Ioi_eq_Ioi h₂.le, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi h₂.le)),
    ← intervalIntegral.integral_of_le h₂.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hii le_rfl h₁.le) (hii h₁.le h₁₂), e1, e2,
    e3]
  ring

/-- **Splitting the `τ`-integral at the breakpoints.** If `f = u - l` on `(x₀, ∞)` off `x₁, x₂`,
`u` has primitives `G₁` on `(x₀, x₁)` and `G₂` on `(x₁, ∞)`, and `l` has primitives `H₁` on
`(x₀, x₂)` and `H₂` on `(x₂, ∞)`, continuous up to the finite ends, then `∫_{(x₀, ∞)} f` is the
sum of the endpoint values. -/
theorem i4O_split {f u l G₁ G₂ H₁ H₂ : ℝ → ℝ} {x₀ x₁ x₂ gI hI : ℝ} (h₁ : x₀ < x₁)
    (h₂ : x₀ < x₂) (hf : IntegrableOn f (Ioi x₀))
    (hfe : ∀ t, x₀ < t → t ≠ x₁ → t ≠ x₂ → f t = u t - l t)
    (hG₁ : ∀ t ∈ Ioo x₀ x₁, HasDerivAt G₁ (u t) t) (cG₁ : ContinuousOn G₁ (Icc x₀ x₁))
    (hG₂ : ∀ t ∈ Ioi x₁, HasDerivAt G₂ (u t) t) (cG₂ : ContinuousWithinAt G₂ (Ici x₁) x₁)
    (lG₂ : Tendsto G₂ atTop (𝓝 gI))
    (hH₁ : ∀ t ∈ Ioo x₀ x₂, HasDerivAt H₁ (l t) t) (cH₁ : ContinuousOn H₁ (Icc x₀ x₂))
    (hH₂ : ∀ t ∈ Ioi x₂, HasDerivAt H₂ (l t) t) (cH₂ : ContinuousWithinAt H₂ (Ici x₂) x₂)
    (lH₂ : Tendsto H₂ atTop (𝓝 hI)) :
    ∫ t in Ioi x₀, f t = (G₁ x₁ - G₁ x₀) + (gI - G₂ x₁) - ((H₁ x₂ - H₁ x₀) + (hI - H₂ x₂)) := by
  rcases le_total x₁ x₂ with h | h
  · exact i4O_split_of_le h₁ h hf hfe hG₁ cG₁ hG₂ cG₂ lG₂ hH₁ cH₁ hH₂ cH₂ lH₂
  · have := i4O_split_of_le (f := fun t => -f t) (u := l) (l := u) h₂ h hf.neg
      (fun t h0 h1 h2 => by rw [hfe t h0 h2 h1]; ring) hH₁ cH₁ hH₂ cH₂ lH₂ hG₁ cG₁ hG₂ cG₂ lG₂
    rw [integral_neg] at this
    linarith

end QED.ThreeLoopE

end
