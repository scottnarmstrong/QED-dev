/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumMain
import QED.FourLoop.SetOneC.UnitBound
import QED.FourLoop.SetOneC.Decouple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the coefficient as two integrals of the outer functions

With `K = x ^ 2 / (1 - x)`, the coefficient of group I(c) is `V + π ^ 2 W`, where `V` and `W` are
the integrals over `(0, 1)` of `(1 - x) polRow K (outer K)` and `(1 - x) polPi K (outer K)`. Both
integrands are continuous and bounded on `(0, 1)`: the dressed polarization is at most a multiple
of `K`, and `0 < loopJ K ≤ 1` with `1 - loopJ K ≤ K`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog QED.TwoLoop.UnitVPLink

namespace QED.FourLoop.DressedLoop.Num.Final

noncomputable section

/-- The integrand over `(0, 1)` that belongs to a combination `G` of the outer functions. -/
def integrand (G : ℝ → (Fin 15 → ℝ) → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * G (photonVar x) (outer (photonVar x))

section
variable {x : ℝ}

theorem momentum_pos (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < photonVar x :=
  div_pos (pow_pos hx.1 2) (sub_pos.mpr hx.2)

theorem mul_momentum (hx : x ∈ Ioo (0 : ℝ) 1) : (1 - x) * photonVar x = x ^ 2 := by
  have : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  unfold photonVar
  field_simp

theorem integrand_sum (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) * dressedPol (photonVar x) = integrand polRow x + π ^ 2 * integrand polPi x := by
  rw [polarizationStatement _ (momentum_pos hx), integrand, integrand]
  ring

/-! ### Continuity -/

theorem continuousOn_outer (i : Fin 15) : ContinuousOn (fun K => outer K i) (Ioi 0) :=
  fun K hK => (Outer.systemStatement K hK i).continuousAt.continuousWithinAt

theorem continuousOn_momentum : ContinuousOn photonVar (Ioo 0 1) := by
  unfold photonVar
  exact (continuousOn_id.pow 2).div (continuousOn_const.sub continuousOn_id) fun x hx =>
    (sub_pos.mpr hx.2).ne'

theorem continuousOn_integrand {G : ℝ → (Fin 15 → ℝ) → ℝ}
    (hG : ContinuousOn (fun K => G K (outer K)) (Ioi 0)) :
    ContinuousOn (integrand G) (Ioo 0 1) :=
  (continuousOn_const.sub continuousOn_id).mul
    (hG.comp continuousOn_momentum fun _ hx => momentum_pos hx)

theorem continuousOn_polPi : ContinuousOn (integrand polPi) (Ioo 0 1) := by
  refine continuousOn_integrand ?_
  unfold polPi
  exact ((continuousOn_const.mul ((continuousOn_outer 0).sub continuousOn_const)).div
    continuousOn_id fun K hK => (ne_of_gt hK)).add continuousOn_const

theorem continuousOn_polRow : ContinuousOn (integrand polRow) (Ioo 0 1) := by
  refine continuousOn_integrand fun K hK => ContinuousAt.continuousWithinAt ?_
  have h0 : K ≠ 0 := ne_of_gt hK
  have h4 : K + 4 ≠ 0 := by have : (0 : ℝ) < K := hK; positivity
  have h (i : Fin 15) : ContinuousAt (fun K => outer K i) K :=
    (Outer.systemStatement K hK i).continuousAt
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7; have := h 8; have := h 9; have := h 10; have := h 11; have := h 12
  have := h 13; have := h 14
  unfold polRow
  fun_prop (disch := positivity)

/-! ### Bounds -/

/-- `|J(K) - 1| ≤ K`. -/
theorem loop_sub_one {K : ℝ} (hK : 0 < K) : |loopJ K - 1| ≤ K := by
  have h1 := Bound.loopJ_le_one hK
  have h2 := Bound.loopJ_ge hK
  have h3 : 1 - K ≤ 4 / (K + 4) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

theorem bound_polPi (hx : x ∈ Ioo (0 : ℝ) 1) : ‖integrand polPi x‖ ≤ 1 := by
  have hK := momentum_pos hx
  have h0 := sub_pos.mpr hx.2
  have h1 : |2 / 3 * (loopJ (photonVar x) - 1) / photonVar x| ≤ 2 / 3 := by
    rw [abs_div, abs_mul, abs_of_pos hK, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      div_le_iff₀ hK]
    exact mul_le_mul_of_nonneg_left (loop_sub_one hK) (by norm_num)
  rw [integrand, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0]
  have h2 : |polPi (photonVar x) (outer (photonVar x))| ≤ 1 := by
    change |2 / 3 * (loopJ (photonVar x) - 1) / photonVar x + 1 / 9| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)]
    linarith
  calc _ ≤ 1 * 1 := mul_le_mul (by linarith [hx.1]) h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem exists_bound : ∃ C, ∀ x ∈ Ioo (0 : ℝ) 1, ‖(1 - x) * dressedPol (photonVar x)‖ ≤ C := by
  obtain ⟨C, β, h⟩ := exists_tameDensity unitBound
  refine ⟨|C / β * bubbleSize β|, fun x hx => ?_⟩
  have h0 := sub_pos.mpr hx.2
  have h1 := dressed_le h (momentum_pos hx).le
  have h2 : photonVar x * (C / β * bubbleSize β) ≤ photonVar x * |C / β * bubbleSize β| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (momentum_pos hx).le
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0]
  calc _ ≤ (1 - x) * (photonVar x * |C / β * bubbleSize β|) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) h0.le
    _ = x ^ 2 * |C / β * bubbleSize β| := by rw [← mul_assoc, mul_momentum hx]
    _ ≤ 1 * |C / β * bubbleSize β| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1.le hx.2.le) (abs_nonneg _)
    _ = _ := one_mul _

theorem integrable_bounded {f : ℝ → ℝ} {C : ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ ≤ C) : IntegrableOn f (Ioo 0 1) :=
  Integrable.of_bound (hf.aestronglyMeasurable measurableSet_Ioo) C
    (ae_restrict_of_forall_mem measurableSet_Ioo h)

theorem integrable_polPi : IntegrableOn (integrand polPi) (Ioo 0 1) :=
  integrable_bounded continuousOn_polPi fun _ hx => bound_polPi hx

theorem integrable_polRow : IntegrableOn (integrand polRow) (Ioo 0 1) := by
  obtain ⟨C, hC⟩ := exists_bound
  refine integrable_bounded (C := C + π ^ 2 * 1) continuousOn_polRow fun x hx => ?_
  have e : integrand polRow x =
      (1 - x) * dressedPol (photonVar x) - π ^ 2 * integrand polPi x := by
    rw [integrand_sum hx]; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (hC x hx) ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg π)]
  exact mul_le_mul_of_nonneg_left (bound_polPi hx) (sq_nonneg π)

end

/-! ### The coefficient -/

/-- **The coefficient of group I(c) as two integrals** of the outer functions. -/
theorem coefficient_eq : coefficientIc = (∫ x in Ioo (0 : ℝ) 1, integrand polRow x) +
    π ^ 2 * ∫ x in Ioo (0 : ℝ) 1, integrand polPi x := by
  rw [← integral_const_mul, ← integral_add integrable_polRow (integrable_polPi.const_mul _),
    Bridge.coefficientIc_eq_integral]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => integrand_sum hx

end

end QED.FourLoop.DressedLoop.Num.Final

end
