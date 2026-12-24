/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordJoint
public import QED.Polylog.MovingWordInf
import QED.Polylog.MovingWordDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Continuity of the regularized value at infinity in the letters

`mwordInf_continuousAt`: the letters are continuous, and each is positive or identically zero.
Letters may cross.
-/

public section

open Filter Topology Set Real Polynomial

namespace QED.Polylog

variable {ι : Type*} {c : ι → ℝ → ℝ} {w : List ι} {y₀ : ℝ}

/-- Local form of the joint continuity, at a fixed argument. -/
theorem mword_continuousAt_param {U : Set ℝ} (hU : IsOpen U) (hy : y₀ ∈ U)
    (hw : ∀ i ∈ w, (∀ y ∈ U, c i y = 0) ∨ ContinuousOn (c i) U ∧ ∀ y ∈ U, 0 < c i y) {x : ℝ}
    (hx : 0 < x) : ContinuousAt (fun y => mword (w.map (c · y)) x) y₀ := by
  have h := mword_joint (E := U) (c := fun i y => c i y) (w := w)
    (fun i hi => (hw i hi).imp (fun h e => h e e.2) fun h =>
      ⟨continuousOn_iff_continuous_domRestrict.1 h.1, fun e => h.2 e e.2⟩) ⟨y₀, hy⟩ hx
  have h2 : ContinuousAt (fun e : U => mword (w.map (c · (e : ℝ))) x) ⟨y₀, hy⟩ :=
    ContinuousAt.comp (f := fun e : U => (e, x))
      (g := fun p : U × ℝ => mword (w.map (c · (p.1 : ℝ))) p.2) h (by fun_prop)
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y₀, hy⟩)
    (g := fun y => mword (w.map (c · y)) x)).1 h2

theorem mwordAsym_natDegree_le (w : List ℝ) : (mwordAsym w).natDegree ≤ w.length :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hj => mwordAsym_coeff_eq_zero hj

theorem mwordAsym_coeff_continuousAt {U : Set ℝ} (hU : IsOpen U) (hy : y₀ ∈ U)
    (hw : ∀ i ∈ w, (∀ y ∈ U, c i y = 0) ∨ ContinuousOn (c i) U ∧ ∀ y ∈ U, 0 < c i y) (n : ℕ) :
    ContinuousAt (fun y => (mwordAsym (w.map (c · y))).coeff n) y₀ := by
  induction w generalizing n with
  | nil => simpa using continuousAt_const
  | cons a w ih =>
    have ih' := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
    cases n with
    | succ n =>
      simp only [List.map_cons, mwordAsym_coeff_succ]
      exact (ih' n).div_const _
    | zero =>
      -- common bounds of the letters near `y₀`
      obtain ⟨μ, Λ, h0, h1, h2, h3⟩ : ∃ μ Λ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ ≤ Λ ∧
          ∀ᶠ y in 𝓝 y₀, MwordIn μ Λ ((a :: w).map (c · y)) := by
        clear ih ih'
        generalize a :: w = v at hw
        induction v with
        | nil => exact ⟨1, 1, one_pos, le_rfl, le_rfl, by simp [MwordIn]⟩
        | cons b v ih =>
          obtain ⟨μ, Λ, h0, h1, h2, h3⟩ := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
          rcases hw b List.mem_cons_self with h | ⟨h, h'⟩
          · refine ⟨μ, Λ, h0, h1, h2, ?_⟩
            filter_upwards [h3, hU.mem_nhds hy] with y h3 hyU r hr
            rw [List.map_cons, List.mem_cons] at hr
            rcases hr with rfl | hr
            exacts [.inl (h y hyU), h3 r hr]
          · have hb := h' y₀ hy
            have hc := h.continuousAt (hU.mem_nhds hy)
            refine ⟨min μ (c b y₀ / 2), max Λ (c b y₀ + 1), lt_min h0 (half_pos hb),
              (min_le_left _ _).trans h1,
              (min_le_left _ _).trans (h2.trans (le_max_left _ _)), ?_⟩
            filter_upwards [h3, hc.eventually_const_lt (half_lt_self hb),
              hc.eventually_lt_const (lt_add_one _)] with y h3 h4 h5 r hr
            rw [List.map_cons, List.mem_cons] at hr
            rcases hr with rfl | hr
            · exact .inr ⟨(min_le_right _ _).trans h4.le, h5.le.trans (le_max_right _ _)⟩
            · exact (h3 r hr).imp_right fun e =>
                ⟨(min_le_left _ _).trans e.1, e.2.trans (le_max_left _ _)⟩
      obtain ⟨C, -, hC⟩ := mwordAsym_bound (w.length + 1) (ε := 1 / 4) (by norm_num) le_rfl
      set B := C * μ ^ (-(2 * (1 / 4)) : ℝ) * Λ ^ (1 / 2 : ℝ) with hB
      have ht : Tendsto (fun x : ℝ => B * (x ^ (-(1 / 2 - 1 / 4) : ℝ) +
          x ^ (-(1 / 2 + 1 / 4) : ℝ))) atTop (𝓝 0) := by
        have := ((tendsto_rpow_neg_atTop (y := (1 / 2 - 1 / 4 : ℝ)) (by norm_num)).add
          (tendsto_rpow_neg_atTop (y := (1 / 2 + 1 / 4 : ℝ)) (by norm_num))).const_mul B
        simpa using this
      refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
      obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨x, h4, h5, h6⟩ := ((ht.eventually_lt_const hε).and
        ((eventually_ge_atTop Λ).and (eventually_gt_atTop 0))).exists
      refine ⟨_, h3, fun y => mword ((a :: w).map (c · y)) x -
        ∑ k ∈ Finset.range (w.length + 1),
          (mwordAsym (w.map (c · y))).coeff k / (k + 1) * log x ^ (k + 1), ?_, fun y hy => hu ?_⟩
      · exact (mword_continuousAt_param hU hy hw h6).sub
          (tendsto_finsetSum _ fun k _ => ((ih' k).div_const _).mul_const _)
      · have h7 := hC ((a :: w).map (c · y)) (by simp) μ Λ h0 h1 h2 hy x h5
        have h8 : (mwordAsym ((a :: w).map (c · y))).eval (log x) =
            (mwordAsym ((a :: w).map (c · y))).coeff 0 + ∑ k ∈ Finset.range (w.length + 1),
              (mwordAsym (w.map (c · y))).coeff k / (k + 1) * log x ^ (k + 1) := by
          rw [eval_eq_sum_range' (n := w.length + 2) (Nat.lt_succ_of_le
            ((mwordAsym_natDegree_le _).trans (by simp))), Finset.sum_range_succ']
          simp only [List.map_cons, mwordAsym_coeff_succ, pow_zero, mul_one]
          ring
        rw [dist_comm, Real.dist_eq]
        refine lt_of_le_of_lt ?_ h4
        rw [h8] at h7
        rw [sub_sub, add_comm (∑ k ∈ _, _)]
        exact h7

/-- **Continuity in the letters**, also where letters cross. -/
theorem mwordInf_continuousAt {U : Set ℝ} (hU : IsOpen U) (hy : y₀ ∈ U)
    (hw : ∀ i ∈ w, (∀ y ∈ U, c i y = 0) ∨ ContinuousOn (c i) U ∧ ∀ y ∈ U, 0 < c i y) :
    ContinuousAt (fun y => mwordInf (w.map (c · y))) y₀ :=
  mwordAsym_coeff_continuousAt hU hy hw 0

end QED.Polylog

end
