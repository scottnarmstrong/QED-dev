/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartReparMaps
public import QED.Polylog.WordExpansionRays
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Polynomial

/-!
# Iterated finite parts under a change of the cut

Two charts of the quadrant and the change of the iterated finite part from the chart variables to
the variables `(p, q)`, with `p` as the inner variable.

* `CutLt.hasIterFP`: the region `p < q`, `q = s + w`, `p = s / (1 + w)`;
* `CutGt.hasIterFP`: the region `p > q`, `q = s`, `p = s + (1 + s) w`.

The function `D` is the density in the chart, for `ds dw / (s w)`. The corrections are finite parts
of the coefficients of its expansions at the faces and at the corners.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

/-! ### Polynomials in the logarithm -/

/-- The polynomial with coefficients `a k`, `k < K`. -/
noncomputable def cutPoly (K : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range K, .C (a k) * .X ^ k

theorem cutPoly_eval (K : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (cutPoly K a).eval x = ∑ k ∈ Finset.range K, a k * x ^ k := by
  simp [cutPoly, Polynomial.eval_finsetSum]

/-- The integral of `cutPoly` from `0`. -/
noncomputable def cutInt (K : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, a k * x ^ (k + 1) / (k + 1)

theorem cutPoly_integral (K : ℕ) (a : ℕ → ℝ) (x y : ℝ) :
    ∫ u in x..y, (cutPoly K a).eval u = cutInt K a y - cutInt K a x := by
  simp only [cutPoly_eval]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun u : ℝ => a k * u ^ k).intervalIntegrable _ _, cutInt, cutInt,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

theorem cutInt_zero (K : ℕ) (a : ℕ → ℝ) : cutInt K a 0 = 0 := by simp [cutInt]

theorem cut_fp_congr {φ ψ : ℝ → ℝ} (e : ∀ x, 0 < x → φ x = ψ x) : FP φ = FP ψ := by
  by_cases h : FPable φ
  · exact (h.hasFP.congr e).fp_eq.symm
  · have h' : ¬FPable ψ := fun ⟨b, hb⟩ => h ⟨b, hb.congr fun x hx => (e x hx).symm⟩
    simp only [FP, h, h', dite_false]

theorem cut_fp_neg (φ : ℝ → ℝ) : (FP fun x => -φ x) = -FP φ := by
  by_cases h : FPable φ
  · simpa using (h.hasFP.const_mul (-1)).fp_eq
  · have h' : ¬FPable fun x => -φ x := fun ⟨b, hb⟩ => h ⟨-1 * b, by simpa using hb.const_mul (-1)⟩
    simp only [FP, h, h', dite_false, neg_zero]

/-! ### Tails -/

/-- Exponential rates at both ends and limits that name the polynomials give the tails. -/
theorem integrable_cut_tails {φ : ℝ → ℝ} (hφ : FPable φ)
    (h0 : ∃ p, ReparNear (fun Y => φ (exp (-Y))) p) (h1 : ∃ q, ReparNear (fun Y => φ (exp Y)) q)
    {P Q : Polynomial ℝ} (l0 : Tendsto (fun x => φ x - P.eval (log x)) (𝓝[>] 0) (𝓝 0))
    (l1 : Tendsto (fun x => φ x - Q.eval (log x)) atTop (𝓝 0)) :
    Integrable (fun x => φ x - logTail P Q x) dlogMeasure := by
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  have e1 : q = Q := hq.eq_of_tendsto (by
    simpa [Function.comp_def] using l1.comp tendsto_exp_atTop)
  have e0 : p = P.comp (-.X) := hp.eq_of_tendsto (by
    have : Tendsto (fun Y => exp (-Y)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero, .of_forall fun Y => exp_pos _⟩
    simpa [Function.comp_def] using l0.comp this)
  subst e0 e1
  have hm : AEStronglyMeasurable (fun s => φ (exp s)) volume := by
    obtain ⟨c, P', Q', hi, _⟩ := hφ
    rw [integrable_dlog_iff] at hi
    simp only [logTail_exp] at hi
    refine (hi.aestronglyMeasurable.add (measurable_logTailR P' Q').aestronglyMeasurable).congr
      (.of_forall fun s => by simp)
  have hm' : AEStronglyMeasurable (fun s => φ (exp (-s))) volume :=
    hm.comp_measurePreserving (Measure.measurePreserving_neg volume)
  rw [integrable_dlog_iff]
  simp only [logTail_exp]
  refine repar_glue ?_ ?_
  · refine (hp.integrableOn hm'.restrict).congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp [logTailR, mem_Ioi.1 hs]
  · refine (hq.integrableOn hm.restrict).congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp [logTailR, not_lt.2 (le_of_lt (mem_Ioi.1 hs))]

/-- Rates at both ends for a function of the one-variable class. -/
theorem WexpE.near_ends {φ : ℝ → ℝ} {h : ℝ → ℝ} (hh : WexpE h) (t : ℝ)
    (e : ∀ x, 0 < x → φ x = h (log x + t)) :
    (∃ p, ReparNear (fun Y => φ (exp (-Y))) p) ∧ ∃ q, ReparNear (fun Y => φ (exp Y)) q := by
  obtain ⟨p, hp⟩ := hh.near t (-1)
  obtain ⟨q, hq⟩ := hh.near t 1
  exact ⟨⟨p, hp.congr' fun Y _ => by rw [e _ (exp_pos _), log_exp]; ring_nf⟩,
    ⟨q, hq.congr' fun Y _ => by rw [e _ (exp_pos _), log_exp]; ring_nf⟩⟩

/-- Scaling of the variable, with named tails. -/
theorem hasFP_cut_scale {φ : ℝ → ℝ} {g : ℝ} (hφ : HasFP φ g) {K : ℕ} {a b : ℕ → ℝ}
    (hi : Integrable (fun x => φ x - logTail (cutPoly K a) (cutPoly K b) x) dlogMeasure)
    {c : ℝ} (hc : 0 < c) :
    HasFP (fun x => φ (c * x)) (g + (cutInt K b (log c) - cutInt K a (log c))) := by
  have h := hasFP_comp_mul hi hc
  rw [hφ.fp_eq] at h
  have e : ∫ u in (0)..log c, (cutPoly K b - cutPoly K a).eval u =
      cutInt K b (log c) - cutInt K a (log c) := by
    simp only [Polynomial.eval_sub]
    rw [intervalIntegral.integral_sub ((cutPoly K b).continuous.intervalIntegrable _ _)
      ((cutPoly K a).continuous.intervalIntegrable _ _), cutPoly_integral, cutPoly_integral,
      cutInt_zero, cutInt_zero, sub_zero, sub_zero]
  rwa [e] at h

/-! ### The region `p < q` -/

/-- The data of the change of the cut for the chart `q = s + w`, `p = s / (1 + w)`. With `V = s / w`
the density `D` is of class `WexpMem` in `(V, w)` and in `(V, q)`. The coefficients: `h` at `s = 0`,
`c` at `s = ∞`, `κ` at `w = ∞`, `H` at the origin and `Φ` at `(∞, ∞)`. The limits of `h`, `c`, `κ`
are asked for in both systems of coordinates. -/
structure CutLt (D : ℝ → ℝ → ℝ) (K : ℕ) (h c κ H Φ : ℕ → ℝ → ℝ) : Prop where
  w_zero : WexpMem {0} fun X Y => D (exp (X - Y)) (exp (-Y))
  w_top : WexpMem {0, 1} fun X Y => D (exp (X + Y)) (exp Y)
  q_zero : WexpMem {0} fun X Y => D (exp (X - Y) / (1 + exp X)) (exp (-Y) / (1 + exp X))
  q_top : WexpMem {-1, 0, 1} fun X Y => D (exp (X + Y) / (1 + exp X)) (exp Y / (1 + exp X))
  vanish : ∀ q, 0 < q → Tendsto (fun V => D (q * V / (1 + V)) (q / (1 + V))) atTop (𝓝 0)
  lim_H : ∀ V, 0 < V → Tendsto (fun w => D (V * w) w -
    (cutPoly K fun k => H k V).eval (log w)) (𝓝[>] 0) (𝓝 0)
  lim_Φ : ∀ V, 0 < V → Tendsto (fun w => D (V * w) w -
    (cutPoly K fun k => Φ k V).eval (log w)) atTop (𝓝 0)
  lim_h : ∀ w, 0 < w → Tendsto (fun s => D s w -
    (cutPoly K fun k => h k w).eval (log s)) (𝓝[>] 0) (𝓝 0)
  lim_h' : ∀ q, 0 < q → Tendsto (fun V => D (q * V / (1 + V)) (q / (1 + V)) -
    (cutPoly K fun k => h k q).eval (log (q * V))) (𝓝[>] 0) (𝓝 0)
  lim_c : ∀ w, 0 < w → Tendsto (fun s => D s w -
    (cutPoly K fun k => c k w).eval (log s)) atTop (𝓝 0)
  lim_c' : ∀ w, 0 < w → Tendsto (fun q => D (q ^ 2 / (q + w)) (q * w / (q + w)) -
    (cutPoly K fun k => c k w).eval (log q)) atTop (𝓝 0)
  lim_κ : ∀ s, 0 < s → Tendsto (fun w => D s w -
    (cutPoly K fun k => κ k s).eval (log w)) atTop (𝓝 0)
  lim_κ' : ∀ s, 0 < s → Tendsto (fun q => D (q * s / (q + s)) (q ^ 2 / (q + s)) -
    (cutPoly K fun k => κ k s).eval (log q)) atTop (𝓝 0)

namespace CutLt

variable {D B : ℝ → ℝ → ℝ} {K : ℕ} {h c κ H Φ : ℕ → ℝ → ℝ}

/-- The defect on the ray `s` fixed. -/
noncomputable def defectκ (K : ℕ) (κ : ℕ → ℝ → ℝ) : ℝ :=
  -∑ k ∈ Finset.range K, FP fun v => κ k v * log v ^ (k + 1) / (k + 1)

theorem swap_w (hD : CutLt D K h c κ H Φ) :
    HasSwapDefect (fun V w => D (V * w) w) (defectκ K κ) := by
  have h1 := wexp_swap_flat hD.w_zero true
  have h2 := wexp_swap_pos hD.w_top (K := K) (A := fun k T => κ k (exp T)) (fun T => by
    have := (hD.lim_κ (exp T) (exp_pos T)).comp tendsto_exp_atTop
    refine this.congr fun Y => ?_
    simp [cutPoly_eval, mul_comm]) false
  have h3 := h1.add h2
  rw [zero_add] at h3
  have e : (-∑ k ∈ Finset.range K, FP fun v => κ k (exp (log v)) * log v ^ (k + 1) / (k + 1)) =
      defectκ K κ := by
    unfold defectκ
    congr 1
    refine Finset.sum_congr rfl fun k _ => cut_fp_congr fun v hv => by rw [exp_log hv]
  rw [← e]
  refine h3.congr fun V hV w hw => ?_
  unfold wexpSide
  by_cases h4 : w < 1
  · simp only [h4, decide_true, ↓reduceIte, abs_of_nonpos (log_nonpos hw.le h4.le), neg_neg,
      sub_neg_eq_add, exp_add, exp_log hV, exp_log hw, Bool.true_eq_false, add_zero]
  · simp only [h4, decide_false, ↓reduceIte, abs_of_nonneg (log_nonneg (not_lt.1 h4)),
      exp_add, exp_log hV, exp_log hw, Bool.false_eq_true, zero_add]

theorem ray_κ (hD : CutLt D K h c κ H Φ) (T : ℝ) : Tendsto (fun Y =>
    D (exp (T - Y + Y) / (1 + exp (T - Y))) (exp Y / (1 + exp (T - Y))) -
      ∑ k ∈ Finset.range K, Y ^ k * κ k (exp T)) atTop (𝓝 0) := by
  refine ((hD.lim_κ' (exp T) (exp_pos T)).comp tendsto_exp_atTop).congr fun Y => ?_
  have h1 := exp_pos T
  have h2 := exp_pos Y
  simp only [Function.comp_apply, cutPoly_eval, log_exp, sub_add_cancel, exp_sub, mul_comm (κ _ _)]
  congr 2 <;> field_simp

theorem ray_c (hD : CutLt D K h c κ H Φ) (T : ℝ) : Tendsto (fun Y =>
    D (exp (T + Y + Y) / (1 + exp (T + Y))) (exp Y / (1 + exp (T + Y))) -
      ∑ k ∈ Finset.range K, Y ^ k * c k (exp (-T))) atTop (𝓝 0) := by
  refine ((hD.lim_c' (exp (-T)) (exp_pos _)).comp tendsto_exp_atTop).congr fun Y => ?_
  have h1 := exp_pos T
  have h2 := exp_pos Y
  simp only [Function.comp_apply, cutPoly_eval, log_exp, exp_add, exp_neg, mul_comm (c _ _)]
  congr 2 <;> field_simp <;> ring

theorem c_classE (hD : CutLt D K h c κ H Φ) {k : ℕ} (hk : k < K) : ClassE (c k) := by
  refine (wexp_profile_neg hD.q_top (K := K) (B := fun k T => c k (exp (-T))) hD.ray_c hk).congr
    fun v hv => by rw [neg_neg, exp_log hv]

theorem swap_q (hD : CutLt D K h c κ H Φ) :
    HasSwapDefect (fun V q => D (q * V / (1 + V)) (q / (1 + V)))
      (defectκ K κ + -∑ k ∈ Finset.range K, FP fun v => c k v * log v ^ (k + 1) / (k + 1)) := by
  have h1 := wexp_swap_flat hD.q_zero true
  have h2 := wexp_swap_both hD.q_top (K := K) (A := fun k T => κ k (exp T))
    (B := fun k T => c k (exp (-T))) hD.ray_κ hD.ray_c false
  have h3 := h1.add h2
  rw [zero_add] at h3
  have e : (-(∑ k ∈ Finset.range K, FP fun v => κ k (exp (log v)) * log v ^ (k + 1) / (k + 1)) +
      -∑ k ∈ Finset.range K, FP fun v => c k (exp (-(-log v))) * log v ^ (k + 1) / (k + 1)) =
      defectκ K κ + -∑ k ∈ Finset.range K, FP fun v => c k v * log v ^ (k + 1) / (k + 1) := by
    unfold defectκ
    congr 2
    · refine Finset.sum_congr rfl fun k _ => cut_fp_congr fun v hv => by rw [exp_log hv]
    · refine Finset.sum_congr rfl fun k _ => cut_fp_congr fun v hv => by rw [neg_neg, exp_log hv]
  rw [← e]
  refine h3.congr fun V hV q hq => ?_
  unfold wexpSide
  by_cases h4 : q < 1
  · simp only [h4, decide_true, ↓reduceIte, abs_of_nonpos (log_nonpos hq.le h4.le), neg_neg,
      sub_neg_eq_add, exp_add, exp_log hV, exp_log hq, Bool.true_eq_false, add_zero, mul_comm q]
  · simp only [h4, decide_false, ↓reduceIte, abs_of_nonneg (log_nonneg (not_lt.1 h4)),
      exp_add, exp_log hV, exp_log hq, Bool.false_eq_true, zero_add, mul_comm q]

/-- Step 1: from `s` to `V = s / w` at fixed `w`. -/
theorem inner_w (hD : CutLt D K h c κ H Φ) {w : ℝ} (hw : 0 < w) {g : ℝ}
    (hg : HasFP (fun s => D s w) g) : HasFP (fun V => D (V * w) w)
      (g + (cutInt K (fun k => c k w) (log w) - cutInt K (fun k => h k w) (log w))) := by
  have hE : ∃ f : ℝ → ℝ, WexpE f ∧ ∃ t, ∀ s, 0 < s → D s w = f (log s + t) := by
    rcases le_total w 1 with h1 | h1
    · refine ⟨_, hD.w_zero.fix (Y₀ := -log w) (by linarith [log_nonpos hw.le h1]), -log w,
        fun s hs => ?_⟩
      simp only [neg_neg, sub_neg_eq_add, neg_add_cancel_right, exp_log hs, exp_log hw]
    · refine ⟨_, hD.w_top.fix (Y₀ := log w) (log_nonneg h1), -log w, fun s hs => ?_⟩
      simp only [neg_add_cancel_right, exp_log hs, exp_log hw]
  obtain ⟨f, hf, t, ht⟩ := hE
  obtain ⟨n0, n1⟩ := hf.near_ends t ht
  have := hasFP_cut_scale hg (integrable_cut_tails hg.fpable n0 n1 (hD.lim_h w hw)
    (hD.lim_c w hw)) hw
  simpa only [mul_comm w] using this

/-- Step 3: from `w` to `q = w (1 + V)` at fixed `V`. -/
theorem outer_V (hD : CutLt D K h c κ H Φ) {V : ℝ} (hV : 0 < V) {g : ℝ}
    (hg : HasFP (fun w => D (V * w) w) g) :
    HasFP (fun q => D (q * V / (1 + V)) (q / (1 + V)))
      (g + (cutInt K (fun k => Φ k V) (-log (1 + V)) - cutInt K (fun k => H k V)
        (-log (1 + V)))) := by
  obtain ⟨p, hp⟩ := hD.w_zero.near (log V) 0
  obtain ⟨q, hq⟩ := hD.w_top.near (log V) 0
  have h1 := hasFP_cut_scale hg (integrable_cut_tails hg.fpable
    ⟨p, hp.congr' fun Y _ => by simp [sub_eq_add_neg, exp_add, exp_log hV]⟩
    ⟨q, hq.congr' fun Y _ => by simp [exp_add, exp_log hV]⟩ (hD.lim_H V hV) (hD.lim_Φ V hV))
    (inv_pos.2 (show 0 < 1 + V by linarith))
  rw [log_inv] at h1
  refine h1.congr fun q _ => ?_
  congr 1 <;> ring

/-- Step 5: from `V` to `p` at fixed `q`. -/
theorem inner_q (hD : CutLt D K h c κ H Φ) {q : ℝ} (hq : 0 < q) (hB0 : ∀ p, q ≤ p → B p q = 0)
    (hB : ∀ V, 0 < V → B (q * V / (1 + q + V)) q * ((1 + q) / (1 + q + V)) =
      D (q * V / (1 + V)) (q / (1 + V))) {g : ℝ}
    (hg : HasFP (fun V => D (q * V / (1 + V)) (q / (1 + V))) g) : HasFP (fun p => B p q)
      (g + (cutInt K (fun k => h k q) (log q) - cutInt K (fun k => h k q) (log (1 + q)))) := by
  have hE : ∃ f : ℝ → ℝ, WexpE f ∧ ∃ t, ∀ V, 0 < V →
      D (q * V / (1 + V)) (q / (1 + V)) = f (log V + t) := by
    rcases le_total q 1 with h1 | h1
    · refine ⟨_, hD.q_zero.fix (Y₀ := -log q) (by linarith [log_nonpos hq.le h1]), 0,
        fun V hV => ?_⟩
      simp only [neg_neg, sub_neg_eq_add, add_zero, exp_add, exp_log hV, exp_log hq, mul_comm q]
    · refine ⟨_, hD.q_top.fix (Y₀ := log q) (log_nonneg h1), 0, fun V hV => ?_⟩
      simp only [add_zero, exp_add, exp_log hV, exp_log hq, mul_comm q]
  obtain ⟨f, hf, t, ht⟩ := hE
  obtain ⟨n0, n1⟩ := hf.near_ends t ht
  set P : Polynomial ℝ := (cutPoly K fun k => h k q).comp (.X + .C (log q)) with hP
  have hi := integrable_cut_tails hg.fpable n0 n1 (P := P) (Q := 0) (by
    refine (hD.lim_h' q hq).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with V hV
    rw [log_mul hq.ne' (ne_of_gt hV)]
    simp [hP, add_comm]) (by simpa using hD.vanish q hq)
  have hq1 : 0 < 1 + q := by linarith
  have hi' : Integrable (fun V => B (q * V / (1 + q + V)) q * ((1 + q) / (1 + q + V)) -
      logTail P 0 V) dlogMeasure := by
    refine (integrable_congr ?_).2 hi
    filter_upwards [ae_dlog_pos] with V hV
    rw [hB V hV]
  have key := hasFP_of_mobius (f := fun p => B p q) hq hq1 hB0 hi'
    (hg.congr fun V hV => (hB V hV).symm)
  have e : ∫ u in (-log (q / (1 + q)))..0, P.eval u =
        cutInt K (fun k => h k q) (log q) - cutInt K (fun k => h k q) (log (1 + q)) := by
      simp only [hP, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [intervalIntegral.integral_comp_add_right (fun u => (cutPoly K fun k => h k q).eval u),
        cutPoly_integral, log_div hq.ne' hq1.ne']
      congr 2 <;> ring
  rwa [e] at key

/-- **The change of the cut on `p < q`.** `B` is the density for `dp dq / (p q)`, and vanishes for
`p ≥ q`. The corrections: `e₁` at the face `p = 0`, `e₀` at the origin, `e₂` at `(∞, ∞)`. -/
theorem hasIterFP (hD : CutLt D K h c κ H Φ) (hB0 : ∀ q, 0 < q → ∀ p, q ≤ p → B p q = 0)
    (hB : ∀ q, 0 < q → ∀ V, 0 < V → B (q * V / (1 + q + V)) q * ((1 + q) / (1 + q + V)) =
      D (q * V / (1 + V)) (q / (1 + V))) {A e₁ e₀ e₂ : ℝ} (hA : HasIterFP D A)
    (h₁ : HasFP (fun w => cutInt K (fun k => h k w) (log (1 + w))) e₁)
    (h₀ : HasFP (fun v => cutInt K (fun k => H k v) (-log (1 + v))) e₀)
    (h₂ : HasFP (fun v => cutInt K (fun k => Φ k v) (-log (1 + v))) e₂) :
    HasIterFP B (A - e₁ - e₀ + e₂) := by
  obtain ⟨A₁, B₁, a1, b1, d1⟩ := hD.swap_w
  obtain ⟨A₂, B₂, a2, b2, d2⟩ := hD.swap_q
  -- step 3
  have s3 : B₂ = B₁ + (e₂ - e₀) := by
    refine b2.unique (b1.change_inner ?_ (h₂.sub h₀))
    filter_upwards [ae_dlog_pos] with V hV g hg using hD.outer_V hV hg
  -- the coefficients at `s = ∞`
  have hc : HasFP (fun w => cutInt K (fun k => c k w) (log w))
      (∑ k ∈ Finset.range K, FP fun v => c k v * log v ^ (k + 1) / (k + 1)) := by
    refine hasFP_finset_sum _ fun k hk => ?_
    exact ((((hD.c_classE (Finset.mem_range.1 hk)).mul (classE_log_pow (k + 1))).const_mul
      ((k + 1 : ℝ)⁻¹)).congr fun v _ => by rw [div_eq_inv_mul]).fpable.hasFP
  -- step 1
  obtain ⟨G₁, g1, g1'⟩ := a1
  obtain ⟨G, g0, g0'⟩ := hA
  have hh : HasFP (fun w => cutInt K (fun k => h k w) (log w)) _ :=
    ((hc.sub (g1'.sub g0')).congr_ae (by
      filter_upwards [g1, g0, ae_dlog_pos] with w hw1 hw0 hw
      have := hw1.unique (hD.inner_w hw hw0)
      linarith))
  -- step 5
  have s5 := a2.change_inner (F' := B) (by
    filter_upwards [ae_dlog_pos] with q hq g hg
    exact hD.inner_q hq (hB0 q hq) (hB q hq) hg) (hh.sub h₁)
  convert s5 using 1
  linarith

end CutLt

/-! ### The region `p > q` -/

/-- The data of the change of the cut for the chart `q = s`, `p = s + (1 + s) w`: `H` at the
origin and `φ` at `w = ∞`. -/
structure CutGt (D : ℝ → ℝ → ℝ) (K : ℕ) (H φ : ℕ → ℝ → ℝ) : Prop where
  w_zero : WexpMem {0, 1} fun X Y => D (exp X) (exp (-Y))
  w_top : WexpMem {0} fun X Y => D (exp X) (exp Y)
  vanish : ∀ s, 0 < s → Tendsto (fun w => D s w) (𝓝[>] 0) (𝓝 0)
  lim_H : ∀ v, 0 < v → Tendsto (fun w => D (v * w) w -
    (cutPoly K fun k => H k v).eval (log w)) (𝓝[>] 0) (𝓝 0)
  lim_φ : ∀ s, 0 < s → Tendsto (fun w => D s w -
    (cutPoly K fun k => φ k s).eval (log w)) atTop (𝓝 0)

theorem tendsto_exp_neg_nhdsGT : Tendsto (fun Y => exp (-Y)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero, .of_forall fun _ => exp_pos _⟩

/-- The limit at the origin in the form of the class. -/
theorem cut_ray_origin {D : ℝ → ℝ → ℝ} {K : ℕ} {H : ℕ → ℝ → ℝ}
    (hl : ∀ v, 0 < v → Tendsto (fun w => D (v * w) w -
      (cutPoly K fun k => H k v).eval (log w)) (𝓝[>] 0) (𝓝 0)) (T : ℝ) :
    Tendsto (fun Y => D (exp (T - Y)) (exp (-Y)) -
      ∑ k ∈ Finset.range K, Y ^ k * ((-1) ^ k * H k (exp T))) atTop (𝓝 0) := by
  refine ((hl (exp T) (exp_pos T)).comp tendsto_exp_neg_nhdsGT).congr fun Y => ?_
  simp only [Function.comp_apply, cutPoly_eval, log_exp, sub_eq_add_neg, exp_add]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow]
  ring

namespace CutGt

variable {D B : ℝ → ℝ → ℝ} {K : ℕ} {H φ : ℕ → ℝ → ℝ}

theorem swap (hD : CutGt D K H φ) :
    HasSwapDefect D (∑ k ∈ Finset.range K, FP fun v => H k v * (-log v) ^ (k + 1) / (k + 1)) := by
  have h1 := wexp_swap_pos hD.w_zero (K := K) (A := fun k T => (-1) ^ k * H k (exp T))
    (cut_ray_origin hD.lim_H) true
  have h3 := h1.add (wexp_swap_flat hD.w_top false)
  rw [add_zero, ← Finset.sum_neg_distrib] at h3
  have e : (∑ k ∈ Finset.range K, -FP fun v =>
      (-1) ^ k * H k (exp (log v)) * log v ^ (k + 1) / (k + 1)) =
      ∑ k ∈ Finset.range K, FP fun v => H k v * (-log v) ^ (k + 1) / (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← cut_fp_neg]
    refine cut_fp_congr fun v hv => ?_
    rw [exp_log hv, neg_pow (log v), pow_succ (-1 : ℝ)]
    ring
  rw [← e]
  refine h3.congr fun s hs w hw => ?_
  unfold wexpSide
  by_cases h4 : w < 1
  · simp only [h4, decide_true, ↓reduceIte, abs_of_nonpos (log_nonpos hw.le h4.le), neg_neg,
      exp_log hs, exp_log hw, Bool.true_eq_false, add_zero]
  · simp only [h4, decide_false, ↓reduceIte, abs_of_nonneg (log_nonneg (not_lt.1 h4)),
      exp_log hs, exp_log hw, Bool.false_eq_true, zero_add]

/-- From `w` to `p` at fixed `s`. -/
theorem inner (hD : CutGt D K H φ) {s : ℝ} (hs : 0 < s) (hB0 : ∀ p, 0 < p → p ≤ s → B p s = 0)
    (hB : ∀ w, 0 < w → B (s + (1 + s) * w) s * ((1 + s) * w / (s + (1 + s) * w)) = D s w) {g : ℝ}
    (hg : HasFP (fun w => D s w) g) :
    HasFP (fun p => B p s) (g + cutInt K (fun k => φ k s) (-log (1 + s))) := by
  obtain ⟨p, hp⟩ := hD.w_zero.near (log s) 0
  obtain ⟨q, hq⟩ := hD.w_top.near (log s) 0
  have hi := integrable_cut_tails hg.fpable (P := 0) (Q := cutPoly K fun k => φ k s)
    ⟨p, hp.congr' fun Y _ => by simp [exp_log hs]⟩ ⟨q, hq.congr' fun Y _ => by simp [exp_log hs]⟩
    (by simpa using hD.vanish s hs) (hD.lim_φ s hs)
  have hi' : Integrable (fun w => B (s + (1 + s) * w) s * ((1 + s) * w / (s + (1 + s) * w)) -
      logTail 0 (cutPoly K fun k => φ k s) w) dlogMeasure := by
    refine (integrable_congr ?_).2 hi
    filter_upwards [ae_dlog_pos] with w hw
    rw [hB w hw]
  have key := hasFP_of_affine (f := fun p => B p s) hs (show 0 < 1 + s by linarith) hB0 hi'
    (hg.congr fun w hw => (hB w hw).symm)
  rwa [cutPoly_integral, cutInt_zero, zero_sub, sub_neg_eq_add] at key

/-- **The change of the cut on `p > q`.** `B` is the density for `dp dq / (p q)`, and vanishes for
`p ≤ q`. The corrections: the sum at the origin, and `e` at the face `w = ∞`. -/
theorem hasIterFP (hD : CutGt D K H φ) (hB0 : ∀ s, 0 < s → ∀ p, 0 < p → p ≤ s → B p s = 0)
    (hB : ∀ s, 0 < s → ∀ w, 0 < w →
      B (s + (1 + s) * w) s * ((1 + s) * w / (s + (1 + s) * w)) = D s w)
    {A e : ℝ} (hA : HasIterFP D A)
    (h₁ : HasFP (fun s => cutInt K (fun k => φ k s) (-log (1 + s))) e) :
    HasIterFP B (A - (∑ k ∈ Finset.range K,
      FP fun v => H k v * (-log v) ^ (k + 1) / (k + 1)) + e) := by
  obtain ⟨A', B', a, b, d⟩ := hD.swap
  have h2 := b.change_inner (F' := B) (by
    filter_upwards [ae_dlog_pos] with s hs g hg
    exact hD.inner hs (hB0 s hs) (hB s hs) hg) h₁
  rw [hA.unique a]
  convert h2 using 1
  linarith

end CutGt

/-- The corrections term by term. -/
theorem hasFP_cutInt {K : ℕ} {a : ℕ → ℝ → ℝ} {l : ℝ → ℝ}
    (h : ∀ k < K, FPable fun x => a k x * l x ^ (k + 1) / (k + 1)) :
    HasFP (fun x => cutInt K (fun k => a k x) (l x))
      (∑ k ∈ Finset.range K, FP fun x => a k x * l x ^ (k + 1) / (k + 1)) :=
  hasFP_finset_sum _ fun k hk => (h k (Finset.mem_range.1 hk)).hasFP

end QED.Polylog
