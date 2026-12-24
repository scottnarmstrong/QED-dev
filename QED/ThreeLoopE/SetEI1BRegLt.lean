/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BCoefLt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Side B: words in `g` as functions of `log w`

`g = i1BG w = (1 + √(1 + w)) / w`. `i1BG_word_reg`: a word in `g` with letters `≥ 0` is, as a
function of `log w`, in the class together with its derivative. Hence `i1BLtH_reg`, the field
`reg_h` of `CutLtBase` for the chart `lt`.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- The logarithmic derivative of `g` in `log w`. -/
theorem i1BG_hasDerivAt (T : ℝ) : HasDerivAt (fun T => i1BG (exp T))
    (-(i1BG (exp T) * ((2 * i1BG (exp T) + 1) / (2 * i1BG (exp T) + 2)))) T := by
  have hw := exp_pos T
  have h1 : 0 < 1 + exp T := by linarith
  have hr := sqrt_pos.2 h1
  have h2 : HasDerivAt (fun T => 1 + exp T) (exp T) T := (hasDerivAt_exp T).const_add 1
  have h3 := ((h2.sqrt h1.ne').const_add 1).div (hasDerivAt_exp T) hw.ne'
  refine h3.congr_deriv ?_
  have hs := sq_sqrt h1.le
  rw [i1BG]
  set r := √(1 + exp T)
  have e : exp T = r ^ 2 - 1 := by linarith
  have hr1 : 0 < r ^ 2 - 1 := e ▸ hw
  have hr2 : 0 < r - 1 := by nlinarith
  rw [e]
  have e2 : (1 + r) / (r ^ 2 - 1) = 1 / (r - 1) := by
    rw [div_eq_div_iff hr1.ne' hr2.ne']; ring
  rw [e2]
  have e3 : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
  rw [e3]
  field_simp
  ring

/-- A function of `g` with limits at `g = 0` and `g = ∞`. -/
theorem i1BG_fun_mem {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioi 0)) {a b A : ℝ} (hA : 0 ≤ A)
    (h0 : ∀ g, 0 < g → |φ g - a| ≤ A * g) (h1 : ∀ g, 0 < g → |φ g - b| ≤ A * g⁻¹) :
    WexpE fun T => φ (i1BG (exp T)) := by
  refine .of_near (p := .C a) (q := .C b)
    (hc.comp_continuous continuous_i1BG_exp fun T => i1BG_pos (exp_pos T))
    ⟨1 / 2, A * 3, by norm_num, by positivity, fun Y hY => ?_⟩
    ⟨1, A, one_pos, hA, fun Y hY => ?_⟩
  · rw [Polynomial.eval_C, mul_assoc]
    exact (h0 _ (i1BG_pos (exp_pos _))).trans
      (mul_le_mul_of_nonneg_left (i1BG_top_bounds hY).2.2 hA)
  · rw [Polynomial.eval_C]
    refine (h1 _ (i1BG_pos (exp_pos _))).trans (mul_le_mul_of_nonneg_left ?_ hA)
    simpa using (i1BG_inv_bounds hY).2.2

/-- **A word in `g` is regular in `log w`.** -/
theorem i1BG_word_reg {v : List ℝ} (hv : ∀ r ∈ v, r = 0 ∨ 0 < r) :
    WexpReg fun T => mword v (i1BG (exp T)) := by
  have hE (v : List ℝ) (hv : ∀ r ∈ v, r = 0 ∨ 0 < r) : WexpE fun T => mword v (i1BG (exp T)) := by
    obtain ⟨_, p, hp⟩ := mword_near hv (fun Y => i1BG_pos (exp_pos Y))
      (continuous_i1BG_exp.measurable) (by norm_num) i1BG_log_top
    obtain ⟨_, q, hq⟩ := mword_near hv (fun Y => i1BG_pos (exp_pos (-Y)))
      (continuous_i1BG_exp.measurable.comp measurable_neg) one_ne_zero i1BG_log_zero
    exact .of_near ((mword_continuousOn fun r hr => (hv r hr).elim (·.ge) le_of_lt).comp_continuous
      continuous_i1BG_exp fun T => i1BG_pos (exp_pos T)) hp hq
  refine ⟨hE v hv, ?_⟩
  cases v with
  | nil => exact ⟨_, .const 0, fun T => by simpa using hasDerivAt_const T (1 : ℝ)⟩
  | cons a v =>
    have hv' := fun r hr => hv r (List.mem_cons_of_mem a hr)
    have hd (T : ℝ) := (mword_hasDerivAt (fun r hr => (hv r hr).elim (·.ge) le_of_lt)
      (i1BG_pos (exp_pos T))).comp T (i1BG_hasDerivAt T)
    have h1 : WexpE fun T => (fun g => (2 * g + 1) / (2 * g + 2)) (i1BG (exp T)) := by
      refine i1BG_fun_mem (φ := fun g => (2 * g + 1) / (2 * g + 2)) (a := 1 / 2) (b := 1) (A := 1)
        ?_ zero_le_one (fun g hg => ?_) fun g hg => ?_
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun g hg => ?_
        have : 0 < g := hg
        positivity
      · have : (2 * g + 1) / (2 * g + 2) - 1 / 2 = g / (2 * g + 2) := by field_simp; ring
        rw [this, abs_of_pos (by positivity), one_mul]
        exact div_le_self hg.le (by linarith)
      · have : (2 * g + 1) / (2 * g + 2) - 1 = -(1 / (2 * g + 2)) := by field_simp; ring
        rw [this, abs_neg, abs_of_pos (by positivity), one_mul, ← one_div]
        exact one_div_le_one_div_of_le hg (by linarith)
    have h2 : WexpE fun T => (fun g => g / (g + a)) (i1BG (exp T)) := by
      rcases hv a List.mem_cons_self with rfl | ha
      · convert WexpE.const 1 using 2 with T
        have := i1BG_pos (exp_pos T)
        simp [this.ne']
      · refine i1BG_fun_mem (φ := fun g => g / (g + a)) (a := 0) (b := 1) (A := max a a⁻¹)
          ?_ (le_max_of_le_left ha.le) (fun g hg => ?_) fun g hg => ?_
        · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun g hg => ?_
          have : 0 < g := hg
          positivity
        · rw [sub_zero, abs_of_pos (by positivity)]
          calc g / (g + a) ≤ g / a := div_le_div_of_nonneg_left hg.le ha (by linarith)
            _ = a⁻¹ * g := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le
        · have : g / (g + a) - 1 = -(a / (g + a)) := by field_simp; ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
          calc a / (g + a) ≤ a / g := div_le_div_of_nonneg_left ha.le hg (by linarith)
            _ = a * g⁻¹ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine ⟨_, ((WexpE.const (-1)).mul (h2.mul h1)).mul (hE v hv'), fun T => (hd T).congr_deriv ?_⟩
    have := i1BG_pos (exp_pos T)
    ring

/-- A table with words in `g` only is regular in `log w`. -/
theorem i1TabSum_reg {G : ℕ → ℝ} (hG : ∀ b, G b = 0 ∨ 0 < G b) (S : ℕ → ℝ) (T : List I1TabTerm)
    (s : ℝ) : WexpReg fun W => i1TabSum S G T s (i1BG (exp W)) :=
  WexpReg.list_sum _ fun c _ => (i1BG_word_reg fun r hr => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hr
    exact hG b).const_mul _

/-- `CutLtBase.reg_h` for the chart `lt`. -/
theorem i1BLtH_reg (k : ℕ) : WexpReg fun T => i1BLtH k (exp T) := by
  by_cases hk : k ∈ Finset.range 4
  · simp only [i1BLtH_eq hk (exp_pos _)]
    exact ((i1TabSum_reg i1WB2GLt_nonneg _ _ _).const_mul _).const_mul _
  · convert WexpReg.const 0 using 2 with T
    rw [Finset.mem_range] at hk
    match k with
    | 0 | 1 | 2 | 3 => omega
    | k + 4 => simp [i1BLtH, i1CorrELt]

end QED.ThreeLoopE

end
