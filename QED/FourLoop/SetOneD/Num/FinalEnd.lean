/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.FinalEndTests
public import QED.FourLoop.SetOneD.Num.ZeroTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral from the values at `y = 1/32`

* `last_near_one`: the function 29 tends to the integral at `y = 1`, with the rate `1 - y`.
* `value_of_end`: the integral from the values of the thirty functions at `y = 255/256`.
* `numbers_of_start`: the integral from their values at `y = 1/32`, up to `10 ^ (-60)`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace QED.FourLoop.QuenchedLoop.Num
noncomputable section
open QED.Quadrature.Residual (Code nil val val_int codeVal)
open QED.Quadrature.RegularEnd (term)
open QED.Quadrature.RegularEnd.Check
open QED.Quadrature.RegularEnd.Check.Data (exEq zr lead_near leadQ leadE)
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.FourLoop.QuenchedLoop.Copies

variable {G : ℝ → Fin 30 → ℝ} {V : ℝ → ℝ}

theorem endVar_one (x : ℝ) : endVar 1 (-1) 8 x = 1 - x / 256 := by norm_num [endVar]; ring

theorem endVar_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : endVar 1 (-1) 8 x ∈ Ioo (0 : ℝ) 1 := by
  rw [endVar_one]; constructor <;> linarith [hx.1, hx.2]

/-- The integrand is integrable on every interval inside `[0, 1]`. -/
theorem primitive_integrable (h : Growth V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t => (1 - t) * V (photonVar t)) volume a b := by
  obtain ⟨C, -, hC⟩ := weighted_bound h
  obtain ⟨_, hd⟩ := h
  have c : ContinuousOn (fun t => (1 - t) * V (photonVar t)) (Ioo 0 1) := fun t ht => by
    have c₁ : ContinuousAt photonVar t := by
      unfold photonVar
      exact (continuousAt_id.pow 2).div (continuousAt_const.sub continuousAt_id)
        (sub_pos.mpr ht.2).ne'
    have c₂ : ContinuousAt (fun t => V (photonVar t)) t :=
      ContinuousAt.comp (f := photonVar) (hd _ (photonVar_pos ht)).1.continuousAt c₁
    exact ((continuousAt_const.sub continuousAt_id).mul c₂).continuousWithinAt
  have i : IntegrableOn (fun t => (1 - t) * V (photonVar t)) (Ioo 0 1) :=
    IntegrableOn.of_bound (by simp) (c.aestronglyMeasurable measurableSet_Ioo) C
      ((ae_restrict_mem measurableSet_Ioo).mono hC)
  rw [intervalIntegrable_iff, uIoc_of_le hab]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr i).mono_set (Ioc_subset_Ioc ha hb)

/-- **The function 29 near `y = 1`**, with `y = 1 - x / 256`. -/
theorem last_near_one (hG : Input G V) : ∃ C, ∀ᶠ x in 𝓝[>] (0 : ℝ),
    |G (endVar 1 (-1) 8 x) 29 - primitive V 1| ≤ C * x ^ (1 : ℝ) := by
  obtain ⟨C, hC, hp⟩ := primitive_piece hG.growth
  refine ⟨3 * C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
  have hy := endVar_mem hx
  have e : 1 - endVar 1 (-1) 8 x = x / 256 := by rw [endVar_one]; ring
  rw [hG.last _ hy, Real.rpow_one]
  set y := endVar 1 (-1) 8 x
  have h₁ : |primitive V y| ≤ C := by
    refine (hp 0 y le_rfl hy.1.le hy.2.le).trans ?_
    calc C * (y - 0) ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hC
      _ = C := mul_one C
  have h₂ := hp y 1 hy.1.le hy.2.le le_rfl
  have h₃ : primitive V 1 = primitive V y + ∫ t in y..1, (1 - t) * V (photonVar t) :=
    (intervalIntegral.integral_add_adjacent_intervals (primitive_integrable hG.growth
      le_rfl hy.1.le hy.2.le) (primitive_integrable hG.growth hy.1.le hy.2.le le_rfl)).symm
  have h₄ : |lastFactor y - 1| ≤ 2 * (1 - y) := by
    have : lastFactor y - 1 = -((1 - y) * (1 + y + y ^ 2 - y ^ 3)) := by rw [lastFactor]; ring
    have b₁ : 0 ≤ 1 + y + y ^ 2 - y ^ 3 := by
      nlinarith [hy.1, hy.2, mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy.2.le)]
    have b₂ : 1 + y + y ^ 2 - y ^ 3 ≤ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr hy.2.le))
        (by linarith [hy.1] : (0 : ℝ) ≤ 1 + y)]
    rw [this, abs_neg, abs_mul, abs_of_nonneg b₁, abs_of_nonneg (sub_nonneg.mpr hy.2.le), mul_comm]
    exact mul_le_mul_of_nonneg_right b₂ (sub_nonneg.mpr hy.2.le)
  have h₅ : lastFactor y * primitive V y - primitive V 1 = (lastFactor y - 1) * primitive V y -
      ∫ t in y..1, (1 - t) * V (photonVar t) := by rw [h₃]; ring
  rw [h₅]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₆ := mul_le_mul h₄ h₁ (abs_nonneg _) (by linarith [hy.2])
  rw [e] at h₆ h₂
  nlinarith [mul_nonneg hC hx.1.le]

/-- **The integral from the values at `y = 255/256`.** -/
theorem value_of_end (hG : Input G V)
    (h : Close G (255 / 256) Panel10.sol 1 Panel10.wt Infinity.lastError) :
    |primitive V 1 - (Infinity.value : ℝ)| ≤ 1 / 10 ^ 60 := by
  obtain ⟨C, hC⟩ := last_near_one hG
  have e₁ : endVar 1 (-1) 8 1 = 255 / 256 := by rw [endVar_one]; norm_num
  have e₂ : exEq Infinity.data Infinity.last = (0, 0) := by decide +kernel
  have θ : Infinity.data.theta = 1 / 16 := by
    rw [Data.theta, show Infinity.data.tL = 5 from rfl]; norm_num
  have key := lead_near (q := Infinity.last) (J := (Finset.univ : Finset (Fin 1)))
    (P := fun _ => (0, 0)) (ζ := fun _ => primitive V 1) (s := 1) (μ := 79 / 8)
    (κ := 1 / 2 ^ 496) (H := 1 / 2 ^ 223) (Z := endFun G 1 (-1) 8 Infinity.data_n) (C := C)
    Infinity.passed Infinity.start Infinity.pow Infinity.equations
    (by decide +kernel) (end_solution hG.sol (fun x hx => endVar_mem hx) Infinity.data_n rfl
      Infinity.passed Infinity.system) (by decide +kernel) (fun j => ?_) (hC.mono fun x hx => ?_)
    ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · have h₁ := (Rat.cast_le (K := ℝ)).mpr Infinity.lead
    rw [Finset.filter_true_of_mem (fun _ _ => by rw [e₂]; norm_num), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, one_smul] at key
    push_cast at h₁ key
    have h₂ := abs_sub_le (primitive V 1) (leadQ Infinity.data Infinity.leadData Infinity.endData
      Infinity.last : ℝ) (Infinity.value : ℝ)
    exact h₂.trans ((add_comm _ _).le.trans ((add_le_add le_rfl key).trans h₁))
  · have h₁ := h (Fin.cast Infinity.data_n j)
    have h₂ := Infinity.same_values j j.2
    have h₃ := Infinity.same_errors j j.2
    rw [val_int] at h₁
    rw [endFun, e₁, zr, h₂, h₃]
    push_cast
    rw [mul_div_assoc]
    exact h₁
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, term]
    simp only [Real.rpow_zero, pow_zero, mul_one]
    exact hx
  · rw [θ, show Infinity.data.k = 14 from rfl, show Infinity.data.r = 0 from rfl,
      show Infinity.data.p = 0 from rfl, show Infinity.endData.top = 8 from rfl,
      show Infinity.endData.lo = 0 from rfl]
    norm_num
  · rw [θ, show Infinity.endData.lo = 0 from rfl, show Infinity.data.h = 0 from rfl]
    norm_num
  · rw [θ, show Infinity.endData.lo = 0 from rfl, show Infinity.data.h = 0 from rfl,
      show Infinity.leadData.T = 12 from rfl]
    norm_num
  · rw [e₂]; norm_num
  · have h₁ := (Rat.cast_le (K := ℝ)).mpr Infinity.rate
    push_cast at h₁ ⊢
    exact h₁
  · norm_num
  · have h₁ := (Rat.cast_le (K := ℝ)).mpr Infinity.change
    push_cast at h₁ ⊢
    exact h₁

/-- **The integral from the values at `y = 1/32`.** If the thirty functions at `y = 1/32` are the
approximate ones up to `2 ^ (-340)`, relative to the weights, the integral is `value`, up to
`10 ^ (-60)`. -/
theorem numbers_of_start (hG : Input G V) (h : ∀ i : Fin 30,
    |G (1 / 32) i - val 365 360 (Panel0.sol.getD i nil) (-1)| ≤
      (Panel0.wt.getD i 0 : ℝ) * (1 / 2 ^ 340)) :
    |(∫ y in Ioo (0 : ℝ) 1, (1 - y) * V (photonVar y)) - (Infinity.value : ℝ)| ≤ 1 / 10 ^ 60 := by
  have h₁ : Close G (1 / 32) Panel0.sol (-1) Panel0.wt (2 ^ 20) := fun i => by
    have e : ((2 ^ 20 : ℕ) : ℝ) / 2 ^ 360 = 1 / 2 ^ 340 := by
      rw [show 360 = 20 + 340 from rfl, pow_add, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [e, Int.cast_neg, Int.cast_one]
    exact h i
  have h₂ := value_of_end hG (passage hG.sol h₁)
  rwa [primitive, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h₂

end
end QED.FourLoop.QuenchedLoop.Num
end
