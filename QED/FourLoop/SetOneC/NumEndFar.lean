/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumBoundTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the inner functions for large `L`

For fixed `K` the bounds of the inner functions show that the products which occur in the boundary
terms at `L → ∞` tend to zero, and that `L² Q` tends to `J(K) / 2`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num
namespace Ends
open _root_.QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L : ℝ}

/-! ### Limits of the products which occur at the ends -/

/-- The rate `(1 + log (1 + L)) / (1 + L)`. -/
def rate (L : ℝ) : ℝ := (1 + log (1 + L)) / (1 + L)

theorem rate_nonneg (hL : 0 < L) : 0 ≤ rate L := by
  have := log_nonneg (show 1 ≤ 1 + L by linarith)
  unfold rate; positivity

theorem loopJ_rate (hL : 0 < L) : loopJ L ≤ 6 * rate L :=
  (loopJ_le hL).trans_eq (by rw [rate]; ring)

/-- `L rate² → 0`, hence also `rate → 0`. -/
theorem rate_limits : Tendsto rate atTop (𝓝 0) ∧
    Tendsto (fun L => (1 + L) * rate L ^ 2) atTop (𝓝 0) := by
  have hs : Tendsto (fun L : ℝ => 1 + L) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have h (n : ℕ) : Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have h₀ := (h 0).comp hs
  have h₁ := (h 1).comp hs
  have h₂ := (h 2).comp hs
  constructor
  · have := h₀.add h₁
    rw [add_zero] at this
    refine this.congr fun L => ?_
    simp only [Function.comp, rate]
    ring
  · have := (h₀.add (h₁.const_mul 2)).add h₂
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : 1 + L ≠ 0 := by linarith
    simp only [Function.comp, rate]
    field_simp
    ring

theorem loopJ_zero : Tendsto loopJ atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using rate_limits.1.const_mul 6)
  · filter_upwards [eventually_gt_atTop 0] with L hL using (loopJ_pos hL).le
  · filter_upwards [eventually_gt_atTop 0] with L hL using loopJ_rate hL

theorem loopJ_square : Tendsto (fun L => L * loopJ L ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using rate_limits.2.const_mul 36)
  · filter_upwards [eventually_gt_atTop 0] with L hL using by positivity
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have h₁ := loopJ_rate hL
    have h₂ := (loopJ_pos hL).le
    have h₃ := rate_nonneg hL
    calc L * loopJ L ^ 2 ≤ (1 + L) * (6 * rate L) ^ 2 := by gcongr; linarith
      _ = _ := by ring

/-- A function bounded by a multiple of a function which tends to zero. -/
theorem squeeze {f g : ℝ → ℝ} {c : ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ L, 0 < L → |f L| ≤ c * g L) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hg.const_mul c)
  filter_upwards [eventually_gt_atTop 0] with L hL using h L hL

/-- The constant in the estimate of `E - J(L) / 2`. -/
def farE (K : ℝ) : ℝ := ratio K * K * (2 + K / 4) / 2

theorem funE_far (hK : 0 ≤ K) (hL : 0 < L) :
    L * |funE K L - loopJ L / 2| ≤ farE K * loopJ L := by
  have h := funE_sub hK hL
  have hj := loopJ_pos hL
  have hr := ratio_pos hK
  have hc : 0 ≤ farE K := by unfold farE; positivity
  calc _ ≤ L * (farE K * (loopJ L / (4 + L))) := by gcongr; exact h
    _ = farE K * loopJ L * (L / (4 + L)) := by ring
    _ ≤ farE K * loopJ L * 1 := by
      gcongr
      exact (div_le_one (by linarith)).2 (by linarith)
    _ = _ := mul_one _

/-- `(E - J(L) / 2) J(L) L² → 0`. -/
theorem far_E_J (hK : 0 ≤ K) :
    Tendsto (fun L => (funE K L - loopJ L / 2) * loopJ L * L ^ 2) atTop (𝓝 0) := by
  refine squeeze (c := farE K) loopJ_square fun L hL => ?_
  have hj := loopJ_pos hL
  rw [abs_mul, abs_mul, abs_of_pos hj, abs_of_pos (by positivity : 0 < L ^ 2)]
  calc _ = L * |funE K L - loopJ L / 2| * (loopJ L * L) := by ring
    _ ≤ farE K * loopJ L * (loopJ L * L) :=
        mul_le_mul_of_nonneg_right (funE_far hK hL) (by positivity)
    _ = _ := by ring

/-- `(2 E - J(L)) L → 0`. -/
theorem far_E (hK : 0 ≤ K) :
    Tendsto (fun L => (2 * funE K L - loopJ L) * L) atTop (𝓝 0) := by
  refine squeeze (c := 2 * farE K) loopJ_zero fun L hL => ?_
  have h := funE_far hK hL
  rw [show (2 * funE K L - loopJ L) * L = 2 * (L * (funE K L - loopJ L / 2)) by ring, abs_mul,
    abs_mul, abs_of_pos hL, abs_of_pos two_pos]
  linarith

/-- `J(L) L (L² Q - J(K) / 2) → 0`. -/
theorem far_Q_J (hK : 0 < K) :
    Tendsto (fun L => loopJ L * L * (funQ K L * L ^ 2 - loopJ K / 2)) atTop (𝓝 0) := by
  refine squeeze (c := tailConst K) loopJ_square fun L hL => ?_
  have hj := loopJ_pos hL
  rw [abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ loopJ L * L * (tailConst K * loopJ L) := by gcongr; exact funQ_sub hK hL
    _ = _ := by ring

/-- `L² Q → J(K) / 2`. -/
theorem far_Q (hK : 0 < K) : Tendsto (fun L => funQ K L * L ^ 2) atTop (𝓝 (loopJ K / 2)) := by
  have h := squeeze (f := fun L => funQ K L * L ^ 2 - loopJ K / 2) loopJ_zero
    fun L hL => funQ_sub hK hL
  simpa using h.add_const (loopJ K / 2)

theorem funN_far (hK : 0 ≤ K) (hL : 0 < L) : |funN K L| ≤ 2 * ratio K * K * loopJ L := by
  obtain ⟨h₁, h₂⟩ := funN_bound hK hL
  have hj := loopJ_pos hL
  have hr := ratio_pos hK
  rw [abs_of_nonneg h₁]
  calc _ ≤ 2 * ratio K * K * (L / (4 + L)) * loopJ L := h₂
    _ ≤ 2 * ratio K * K * 1 * loopJ L := by
      gcongr
      exact (div_le_one (by linarith)).2 (by linarith)
    _ = _ := by ring

theorem far_N (hK : 0 ≤ K) : Tendsto (funN K) atTop (𝓝 0) :=
  squeeze loopJ_zero fun _ hL => funN_far hK hL

/-- `N J(L) L → 0`. -/
theorem far_N_J (hK : 0 ≤ K) : Tendsto (fun L => funN K L * loopJ L * L) atTop (𝓝 0) := by
  refine squeeze (c := 2 * ratio K * K) loopJ_square fun L hL => ?_
  have hj := loopJ_pos hL
  rw [abs_mul, abs_mul, abs_of_pos hj, abs_of_pos hL]
  calc _ ≤ 2 * ratio K * K * loopJ L * loopJ L * L := by gcongr; exact funN_far hK hL
    _ = _ := by ring

theorem far_E_zero (hK : 0 ≤ K) : Tendsto (funE K) atTop (𝓝 0) :=
  squeeze loopJ_zero fun _ hL => by
    obtain ⟨h₁, h₂⟩ := funE_bound hK hL
    rwa [abs_of_nonneg h₁]

/-- `E J(L) L → 0`. -/
theorem far_E_J_one (hK : 0 ≤ K) : Tendsto (fun L => funE K L * loopJ L * L) atTop (𝓝 0) := by
  refine squeeze (c := ratio K / 2) loopJ_square fun L hL => ?_
  have hj := loopJ_pos hL
  obtain ⟨h₁, h₂⟩ := funE_bound hK hL
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ ratio K / 2 * loopJ L * loopJ L * L := by gcongr
    _ = _ := by ring

theorem far_A (hK : 0 ≤ K) : Tendsto (funA K) atTop (𝓝 0) :=
  squeeze rate_limits.1 fun _ hL => by
    obtain ⟨h₁, h₂⟩ := funA_bound hK hL
    rwa [abs_of_nonneg h₁]

/-- `F J(L) → 0`. -/
theorem far_F_J (hK : 0 ≤ K) : Tendsto (fun L => funF K L * loopJ L) atTop (𝓝 0) := by
  refine squeeze (c := 2 * K) loopJ_square fun L hL => ?_
  have hj := loopJ_pos hL
  obtain ⟨h₁, h₂⟩ := funF_bound hK hL
  rw [abs_of_nonneg (by positivity)]
  calc _ ≤ 2 * K * L * loopJ L * loopJ L := by gcongr
    _ = _ := by ring

/-- `F / (L + 4) → 0`. -/
theorem far_F (hK : 0 ≤ K) : Tendsto (fun L => funF K L / (L + 4)) atTop (𝓝 0) := by
  refine squeeze (c := 2 * K) loopJ_zero fun L hL => ?_
  have hj := loopJ_pos hL
  obtain ⟨h₁, h₂⟩ := funF_bound hK hL
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
  have : 0 ≤ 2 * K * loopJ L * 4 := by positivity
  linarith

/-- `Q J(L) L² → 0`. -/
theorem far_Q_J_two (hK : 0 < K) : Tendsto (fun L => funQ K L * loopJ L * L ^ 2) atTop (𝓝 0) := by
  have h := (far_Q hK).mul loopJ_zero
  rw [mul_zero] at h
  exact h.congr fun L => by ring

/-- `Q J(L) L → 0`. -/
theorem far_Q_J_one (hK : 0 < K) : Tendsto (fun L => funQ K L * loopJ L * L) atTop (𝓝 0) := by
  have h := (far_Q_J_two hK).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  field_simp

end

end Ends
end QED.FourLoop.DressedLoop.Num

end
