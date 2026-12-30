/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointPath
public import QED.FourLoop.GroupV.OtherFive.JointDirectional
import QED.FourLoop.GroupV.Below

/-!
# A directional residual before taking the dimension limit

The normalized slope is `2 z` times the derivative with respect to `z`.
Thus it converges to `-2 (1 - t)` times the derivative with respect to `t`.
At each point the entire weighted combination may be simplified before
taking the limit. No separate limit for a discarded label is required.
-/

open Finset Filter Topology Set QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive.Family

variable {n : ℕ} (D : Family n)

/-- Value at dimension `d`, before taking the limit. -/
noncomputable def raw (i : Fin n) (t d : ℝ) : ℝ :=
  (Path.sideVal (D.side i) d (1 - t)).re / D.den i

/-- Normalized slope in the convention of `Path.slope`. -/
noncomputable def rawSlope (i : Fin n) (t d : ℝ) : ℝ :=
  (Path.sideVal (Path.slope (D.side i)) d (1 - t)).re / D.den i

/-- Multiplier converting the derivative in `t` into a slope in `z`. -/
def scale (t : ℝ) : ℝ := -(2 * (1 - t))

/-- Jointly obtain analyticity, convergence of the value and convergence of the
slope. The slope formula is needed only away from `t = 1`. -/
theorem limits {i : Fin n} (ext : Regular (D.side i)) :
    AnalyticOnNhd ℝ (fun t => D.value t i) (Ioi 0) ∧
      ∀ t : ℝ, 0 < t → Tendsto (D.raw i t) toFour (𝓝 (D.value t i)) ∧
        (t ≠ 1 → Tendsto (D.rawSlope i t) toFour
          (𝓝 (scale t * deriv (fun x => D.value x i) t))) := by
  obtain ⟨g, hg, h⟩ := limit_of_ext toFour_nhds ext
  have hlim (t : ℝ) (ht : 0 < t) : Tendsto (D.raw i t) toFour (𝓝 ((g t).re / D.den i)) :=
    ((Complex.continuous_re.tendsto _).comp ((h t ht).1.comp tendsto_single)).div_const _
  have hv (t : ℝ) (ht : 0 < t) : D.value t i = (g t).re / D.den i :=
    (hlim t ht).limUnder_eq
  have he (t : ℝ) (ht : 0 < t) :
      (fun x => D.value x i) =ᶠ[𝓝 t] fun x => (g x).re / D.den i :=
    (eventually_gt_nhds ht).mono hv
  constructor
  · intro t ht
    have ha : AnalyticAt ℝ (fun x => (g x).re / D.den i) t :=
      ((Complex.reCLM.analyticAt _).comp (hg t ht)).div analyticAt_const
        (by exact_mod_cast (D.family.pos i).ne')
    exact ha.congr (he t ht).symm
  intro t ht
  refine ⟨by rw [hv t ht]; exact hlim t ht, fun h1 => ?_⟩
  have hd : HasDerivAt (fun x => (g x).re / D.den i) ((deriv g t).re / D.den i) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht).differentiableAt.hasDerivAt).div_const _
  have hs : Tendsto (fun d => Path.sideVal (Path.slope (D.side i)) d (1 - t)) toFour
      (𝓝 ((scale t : ℂ) * deriv g t)) := by
    refine (((h t ht).2.comp tendsto_single).const_mul (scale t : ℂ)).congr' ?_
    filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d hd' hd0
    have hn : 1 - t ≠ 0 := sub_ne_zero.mpr h1.symm
    have h7 := (Path.hasDerivAt_sideVal hd' hd0 hn (sub_lt_self 1 ht)
      (D.family.seed i)).scomp t ((hasDerivAt_id t).const_sub 1)
    have h8 : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    have h9 : deriv (fun s => Path.sideVal (D.side i) d (1 - s)) t = _ := h7.deriv
    simp only [Function.comp_apply]
    rw [h9, neg_one_smul, scale, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
    rfl
  have hr := ((Complex.continuous_re.tendsto _).comp hs).div_const (D.den i : ℝ)
  rw [(he t ht).deriv_eq, hd.deriv, ← mul_div_assoc]
  change Tendsto (fun d => (Path.sideVal (Path.slope (D.side i)) d (1 - t)).re / D.den i)
    toFour _
  simpa only [Function.comp_def, Complex.re_ofReal_mul] using hr

/-- One number at finite dimension, with all canceling terms still inside the sums. -/
noncomputable def defect (t : ℝ) (w b : Fin n → ℝ) (d : ℝ) : ℝ :=
  ∑ i, w i * D.rawSlope i t d - scale t * ∑ i, b i * D.raw i t d

/-- Only this scalar limit is used. -/
theorem defect_limit (ext : ∀ i, Regular (D.side i)) {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1)
    (w b : Fin n → ℝ) :
    Tendsto (D.defect t w b) toFour
      (𝓝 (scale t * (∑ i, w i * deriv (fun x => D.value x i) t -
        ∑ i, b i * D.value t i))) := by
  have ha := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
    (((D.limits (ext i)).2 t ht).2 h1).const_mul (w i)
  have hb := tendsto_finsetSum (univ : Finset (Fin n)) fun i _ =>
    ((D.limits (ext i)).2 t ht).1.const_mul (b i)
  refine (ha.sub (hb.const_mul (scale t))).trans_eq (congrArg 𝓝 ?_)
  simp only [mul_sub, mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- It suffices to bound the absolute residual along a sequence approaching
four. A comparison term tending to zero is allowed. -/
theorem action_of_defect (ext : ∀ i, Regular (D.side i)) {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1)
    {w b : Fin n → ℝ} {δ : ℝ} {r : ℝ → ℝ} (hr : Tendsto r toFour (𝓝 0))
    (h : ∃ᶠ d in toFour, |D.defect t w b d| ≤ |scale t| * δ + r d) :
    Action D.value t w b δ := by
  have ha := (D.defect_limit ext ht h1 w b).abs
  have hb := hr.const_add (|scale t| * δ)
  have he := le_of_tendsto_of_tendsto_of_frequently ha hb h
  rw [abs_mul, add_zero] at he
  exact le_of_mul_le_mul_left he (abs_pos.mpr (by
    unfold scale
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h1.symm))))

/-- A vanishing residual gives an exact directional identity. -/
theorem action_exact (ext : ∀ i, Regular (D.side i)) {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1)
    {w b : Fin n → ℝ} (h : Tendsto (D.defect t w b) toFour (𝓝 0)) :
    Action D.value t w b 0 := by
  apply D.action_of_defect ext ht h1 (r := fun d => |D.defect t w b d|)
  · simpa using h.abs
  · exact (Eventually.of_forall fun _ => by simp).frequently

end QED.FourLoop.GroupV.OtherFive.Family
