/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.BridgeKernel
public import QED.FourLoop.SetOneC.NumExpand
public import QED.FourLoop.SetOneC.NumRelMain
public import QED.FourLoop.SetOneC.NumBoundOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Decay of the Euclidean kernel

For fixed `K > 0` the subtracted kernel `(T(K, L) - 16) / K - T₁(L)` is `O(log L / L²)` as
`L → ∞`: with the expansions of the inner functions all terms of order `L log L`, `L`, `log L`,
`1`, `log L / L` and `1 / L` cancel. Together with continuity this gives a bound by
`C L ^ (-5 / 4)` for `L ≥ 1`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Asymptotics

namespace QED.FourLoop.DressedLoop.Bridge
open Num Num.Expand Num.RelMain

noncomputable section

variable {K L : ℝ}

/-! ### The elementary functions -/

/-- A polynomial in `1 / L`. -/
theorem pure_poly (u v w z : ℝ) : Pure u v w fun L => u + v / L + w / L ^ 2 + z / L ^ 3 := by
  refine (inv_pow_bound le_rfl z).congr_left fun L => ?_
  ring

/-- `C(L) = 3 / L` up to `O(1 / L²)`. -/
theorem massFactor_far (hL : 2 ≤ L) : |massFactor L - 3 / L| ≤ 4 * (1 / L ^ 2) := by
  have h0 : 0 < L := by linarith
  have hx0 : 0 ≤ 1 + 4 / L := by positivity
  have hv := sq_sqrt hx0
  have hv1 : 1 ≤ √(1 + 4 / L) := one_le_sqrt.2 (by linarith [div_pos four_pos h0])
  have hr : √(L ^ 2 + 4 * L) = L * √(1 + 4 / L) := by
    rw [show L ^ 2 + 4 * L = L ^ 2 * (1 + 4 / L) by field_simp, sqrt_mul (sq_nonneg L),
      sqrt_sq h0.le]
  rw [massFactor, hr]
  generalize √(1 + 4 / L) = v at hv hv1
  obtain ⟨u, rfl⟩ : ∃ u, v = 1 + 2 * u := ⟨(v - 1) / 2, by ring⟩
  have hu : 0 ≤ u := by linarith
  have ht : 1 / L = u + u ^ 2 := by linear_combination (-1 / 4) * hv
  have e : 1 + (2 - L) * (2 / (L + L * (1 + 2 * u))) - 3 / L =
      -(u ^ 2 + 3 * u * (1 / L)) / (1 + u) := by
    have h1 : 1 + (2 - L) * (2 / (L + L * (1 + 2 * u))) = 1 + (2 * (1 / L) - 1) / (1 + u) := by
      have : 1 + u ≠ 0 := by positivity
      rw [show L + L * (1 + 2 * u) = 2 * L * (1 + u) by ring]
      field_simp
    have : 1 + u ≠ 0 := by positivity
    rw [h1, show 3 / L = 3 * (1 / L) by ring, ht]
    field_simp
    ring
  have hd : (u ^ 2 + 3 * u * (1 / L)) / (1 + u) ≤ u ^ 2 + 3 * u * (1 / L) :=
    div_le_self (by positivity) (by linarith)
  have h2 : 0 ≤ (u ^ 2 + 3 * u * (1 / L)) / (1 + u) := by positivity
  rw [e, neg_div, abs_neg, abs_of_nonneg h2, show 1 / L ^ 2 = (1 / L) ^ 2 by ring]
  refine hd.trans ?_
  rw [ht]
  nlinarith [pow_nonneg hu 3, pow_nonneg hu 4]

/-- `C(L) / L` in the calculus. -/
theorem far_massFactor : Far 0 0 0 0 0 3 0 fun L => massFactor L / L := by
  have h : (fun L => massFactor L / L - 3 / L ^ 2) =O[atTop] fun L => log L / L ^ (0 + 3) := by
    refine IsBigO.trans (g := fun L : ℝ => 1 / L ^ 3) (IsBigO.of_bound 4 ?_) ?_
    · filter_upwards [eventually_ge_atTop 2] with L hL
      have h0 : 0 < L := by linarith
      rw [show massFactor L / L - 3 / L ^ 2 = (massFactor L - 3 / L) / L by ring, norm_eq_abs,
        norm_eq_abs, abs_div, abs_of_pos h0, abs_of_pos (by positivity : 0 < 1 / L ^ 3),
        div_le_iff₀ h0]
      refine (massFactor_far hL).trans_eq ?_
      field_simp
    · simpa using term_small 1 0 (le_refl (0 + 3))
  refine h.congr_left fun L => ?_
  simp [tail]

/-! ### The kernel -/

/-- The closed form of `T(K, L) - 16`. -/
def closedKernel (K L : ℝ) : ℝ :=
  RelMain.kernelT K L - 80 + 48 * loopJ K + 48 * loopJ L - 48 * massFactor L * (loopJ K - 1)

/-- The closed form of `T₁(L)`. -/
def closedZero (L : ℝ) : ℝ :=
  (-12 * (L ^ 2 + 4 * L + 12) + 72 * (L + 2) * loopJ L) / (L * (L + 4) ^ 2) + 8 * massFactor L

theorem far_closedZero : Far 0 0 0 0 0 12 0 fun L => closedZero L / L := by
  refine Far.to ((((far_const (-12)).mul (pure_poly 1 4 12 0)).mul (pure_inv 8 16)
    |>.divL 2 |>.pad.pad).add ((((far_loopJ.mul (pure_poly 72 144 0 0)).mul (pure_inv 8 16)
      |>.divL 3 |>.pad.pad.pad.pad)).add (far_massFactor.smul 8))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    have h4 : L + 4 ≠ 0 := by positivity
    have e : 1 + 8 / L + 16 / L ^ 2 = (L + 4) ^ 2 / L ^ 2 := by field_simp; ring
    rw [closedZero, e]
    field_simp
    ring
  all_goals norm_num

theorem far_funA (hK : 0 < K) : Far 0 0 0 (K - K * (K + 4) / 2 * loopJ K) K
    (-K ^ 2 / 4 + K * (K + 4) * (K + 6) / 4 * loopJ K) (-(K * (K + 8) / 2)) (funA K) := by
  refine IsBigO.congr_left (funA_expand hK) fun L => ?_
  simp only [tail]
  ring

/-- All orders above `log L / L²` cancel in the subtracted kernel. -/
theorem far_kernel (hK : 0 < K) :
    Far 0 0 0 0 0 0 0 fun L => (closedKernel K L / K - closedZero L) / L := by
  have hE := (far_funE hK).mulL.mul (pure_poly (-4 / K * (3 * K ^ 2 + 4 * K - 4))
    (-4 / K * (3 * K ^ 3 + 20 * K ^ 2 - 16 * K - 8))
    (-4 / K * (4 * K ^ 3 - 16 * K ^ 2 + 72 * K + 32)) (-4 / K * (-4 * K ^ 3 - 8 * K ^ 2 + 32 * K)))
  have hJ := far_loopJ.mulL.mul (pure_poly (2 / K * (3 * K ^ 2 + 4 * K - 4))
    (2 / K * (10 * K ^ 2 + 16 * K - 8)) (2 / K * (4 * K ^ 2 - 24 * K + 32)) 0)
  have hQ := (far_funQ hK).mulL.mulL.mul (pure_poly (-4 * (3 * K ^ 2 + 10 * K + 4))
    (-4 * (10 * K ^ 2 + 40 * K + 24 + (K + 4) * (3 * K ^ 2 + 10 * K + 4)))
    (-4 * (4 * K ^ 2 + 24 * K - 64 + (K + 4) * (10 * K ^ 2 + 40 * K + 24)))
    (-4 * ((K + 4) * (4 * K ^ 2 + 24 * K - 64))))
  have hN := (far_funN hK).mul (pure_poly (2 / K * (12 * K ^ 2 + 28 * K - 13))
    (2 / K * (28 * K ^ 2 + 50 * K + 44)) (2 / K * (-13 * K ^ 2 + 44 * K)) 0)
  have hF := (far_funF hK).mul (pure_poly (2 / K * (6 * K - 11)) (2 / K * (34 - 11 * K)) 0 0)
  have hA := (far_funA hK).mul (pure_poly (-16 / K) (-16 / K * (2 * K)) (-16 / K * (K ^ 2 - 4)) 0)
  have hC := (far_const 1).mul (pure_poly (2 * (3 * K ^ 2 + 10 * K + 4) * loopJ K)
    (2 * (4 * K ^ 2 + 16 * K - 24) * loopJ K + (-36 + 48 * loopJ K))
    (2 * (-4 * K ^ 2 - 8 * K + 32) * loopJ K) 0)
  have hM := ((far_loopJ.divL 1).pad.pad.smul 48).add
    (far_massFactor.smul (-48 * (loopJ K - 1)))
  refine Far.to (((((((((hE.add hJ).add hQ).add hN).add hF).add hA).add hC).add hM).smul
    (1 / K)).add (far_closedZero.smul (-1))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [closedKernel, RelMain.kernelT, tOne, tJK, tJL, tE, tF, tN, tQ, tA]
    field_simp
    ring
  all_goals field_simp; ring

/-- The subtracted kernel is `O(log L / L²)`. -/
theorem kernel_isBigO (hK : 0 < K) :
    (fun L => closedKernel K L / K - closedZero L) =O[atTop] fun L => log L / L ^ 2 := by
  have h := (isBigO_refl (fun L : ℝ => L) atTop).mul (far_kernel hK)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [tail]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [zero_add]
    field_simp

theorem kernel_continuousOn (hK : 0 < K) :
    ContinuousOn (fun L => closedKernel K L / K - closedZero L) (Ioi 0) := by
  have h₁ := Num.Bound.continuousOn_loopJ
  have h₂ := Num.Bound.slice Num.Bound.continuousOn_funE hK.le
  have h₃ := Num.Bound.slice Num.Bound.continuousOn_funN hK.le
  have h₄ := Num.Bound.slice Num.Bound.continuousOn_funF hK.le
  have h₅ := Num.Bound.slice Num.Bound.continuousOn_funQ hK.le
  have h₆ := Num.Bound.slice Num.Bound.continuousOn_funA hK.le
  have hp : ∀ L ∈ Ioi (0 : ℝ), L ≠ 0 := fun L hL => ne_of_gt hL
  have hq : ∀ L ∈ Ioi (0 : ℝ), K * L ≠ 0 := fun L hL => mul_ne_zero hK.ne' (hp L hL)
  have h₇ : ContinuousOn massFactor (Ioi 0) := by
    unfold massFactor
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun L hL => ?_))
    have h0 : 0 < L := hL
    positivity
  have h₈ : ContinuousOn closedZero (Ioi 0) := by
    unfold closedZero
    refine ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun L hL => ?_)
      (by fun_prop)
    have h0 : 0 < L := hL
    positivity
  have hK' := hK.ne'
  have t₁ : ContinuousOn (tJK K) (Ioi 0) := by
    unfold tJK; exact ContinuousOn.div (by fun_prop) (by fun_prop) hp
  have t₂ : ContinuousOn (tJL K) (Ioi 0) := by unfold tJL; fun_prop
  have t₃ : ContinuousOn (tE K) (Ioi 0) := by
    unfold tE; exact ContinuousOn.div (by fun_prop) (by fun_prop) hq
  have t₄ : ContinuousOn (tF K) (Ioi 0) := by
    unfold tF; exact ContinuousOn.div (by fun_prop) (by fun_prop) hq
  have t₅ : ContinuousOn (tN K) (Ioi 0) := by
    unfold tN; exact ContinuousOn.div (by fun_prop) (by fun_prop) hq
  have t₆ : ContinuousOn (tQ K) (Ioi 0) := by unfold tQ; fun_prop
  have t₇ : ContinuousOn (tA K) (Ioi 0) := by
    unfold tA; exact ContinuousOn.div (by fun_prop) (by fun_prop) hq
  simp only [closedKernel, RelMain.kernelT, tOne]
  fun_prop

/-- **Decay of the subtracted kernel**, for the closed forms. -/
theorem closed_decay (hK : 0 < K) : ∃ C, ∀ L, 1 ≤ L →
    |closedKernel K L / K - closedZero L| ≤ C * L ^ (-(5 / 4) : ℝ) := by
  have h1 : (fun L : ℝ => log L / L ^ 2) =O[atTop] fun L => L ^ (-(5 / 4) : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (r := 3 / 4) (by norm_num)).isBigO.mul
      (isBigO_refl (fun L : ℝ => 1 / L ^ 2) atTop)
    refine h.congr' (.of_forall fun L => by ring) ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [one_div, ← rpow_natCast, ← rpow_neg hL.le, ← rpow_add hL]
    norm_num
  obtain ⟨C, hC, hb⟩ := ((kernel_isBigO hK).trans h1).exists_pos
  obtain ⟨x₀, hx⟩ := eventually_atTop.1 hb.bound
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((kernel_continuousOn hK).mono fun L (hL : L ∈ Icc 1 (max 1 x₀)) =>
      (lt_of_lt_of_le one_pos hL.1 : 0 < L))
  have hpow {L : ℝ} (hL : 1 ≤ L) : 0 < L ^ (-(5 / 4) : ℝ) := rpow_pos_of_pos (by linarith) _
  refine ⟨C + |M| * (max 1 x₀) ^ (5 / 4 : ℝ), fun L hL => ?_⟩
  have h0 := hpow hL
  have h2 : 0 < (max 1 x₀) ^ (5 / 4 : ℝ) := rpow_pos_of_pos (by positivity) _
  rw [add_mul]
  rcases le_total x₀ L with h | h
  · have h3 := hx L h
    rw [norm_eq_abs, norm_eq_abs, abs_of_pos h0] at h3
    have : 0 ≤ |M| * (max 1 x₀) ^ (5 / 4 : ℝ) * L ^ (-(5 / 4) : ℝ) := by positivity
    linarith
  · have h3 := (hM L ⟨hL, h.trans (le_max_right _ _)⟩).trans (le_abs_self M)
    rw [norm_eq_abs] at h3
    have h4 : 1 ≤ (max 1 x₀) ^ (5 / 4 : ℝ) * L ^ (-(5 / 4) : ℝ) := by
      rw [rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact rpow_le_rpow (by linarith) (h.trans (le_max_right _ _)) (by norm_num)
    have h5 : |M| * 1 ≤ |M| * ((max 1 x₀) ^ (5 / 4 : ℝ) * L ^ (-(5 / 4) : ℝ)) := by gcongr
    have h6 : 0 < C * L ^ (-(5 / 4) : ℝ) := by positivity
    linarith

/-- **Decay of the kernel**: for fixed `K > 0` the subtracted kernel is at most
`C L ^ (-5 / 4)` for `L ≥ 1`. -/
theorem kernel_decay {K : ℝ} (hK : 0 < K) : ∃ C, ∀ L, 1 ≤ L →
    |(bridgeKernel K L - 16) / K - kernelZero L| ≤ C * L ^ (-(5 / 4) : ℝ) := by
  obtain ⟨C, hC⟩ := closed_decay hK
  refine ⟨C, fun L hL => (le_of_eq ?_).trans (hC L hL)⟩
  have h0 : 0 < L := by linarith
  rw [bridgeKernel_eq hK h0, kernelZero, bubble_eq h0, closedKernel, closedZero]
  congr 2
  ring

end

end QED.FourLoop.DressedLoop.Bridge

end
