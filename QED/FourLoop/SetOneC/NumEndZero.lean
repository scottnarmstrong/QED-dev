/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumBoundInner
public import QED.FourLoop.SetOneC.NumElemRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the inner functions for small `L`

For fixed `K` the functions `E`, `N`, `F`, `A`, `Q` have a derivative in `L` at `L = 0` from the
right. The derivatives are combinations of the moments `∫ 1 / (w (s + K)^m)`, which are rational
functions of `K` and `J (K)` by a recurrence.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num
namespace Ends
open _root_.QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L s κ : ℝ}

/-- A function `f L = f 0 + L g L` with `g` continuous at `0` has the derivative `g 0`. -/
theorem one_sided {f g : ℝ → ℝ} (h : ∀ L, 0 ≤ L → f L = f 0 + L * g L)
    (hg : ContinuousWithinAt g (Ici 0) 0) : HasDerivWithinAt f (g 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have h₁ : L ≠ 0 := fun e => hL.2 e
  rw [slope_def_field, h L hL.1, sub_zero]
  field_simp
  ring

/-- Continuity in the second variable at `0`. -/
theorem restrict {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f quadrant) (hK : 0 ≤ K) :
    ContinuousWithinAt (fun L => f (K, L)) (Ici 0) 0 :=
  ContinuousWithinAt.comp (f := fun L : ℝ => (K, L)) (hf (K, 0) ⟨hK, self_mem_Ici⟩)
    (by fun_prop) fun _ hL => ⟨hK, hL⟩

/-- The integral of a sum with a factor. -/
theorem split {a b c : ℝ → ℝ} (hb : IntegrableOn b (Ioi 4)) (hc : IntegrableOn c (Ioi 4))
    (h : ∀ s, 4 < s → a s = b s + L * c s) :
    ∫ s in Ioi (4 : ℝ), a s = (∫ s in Ioi (4 : ℝ), b s) + L * ∫ s in Ioi (4 : ℝ), c s := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => h s hs,
    integral_add hb (hc.const_mul L), integral_const_mul]

theorem bounded_int {f b : ℝ → ℝ} (hm : Measurable f) (hb : IntegrableOn b (Ioi 4))
    (h : ∀ s, 4 < s → |f s| ≤ b s) : IntegrableOn f (Ioi 4) :=
  hb.mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => h s hs))

/-! ### The common estimates -/

theorem inv_r (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hs : 4 < s) :
    1 / rootR K L s ≤ ratio κ / s := by
  have h₀ := ratio_pos hK
  have h₁ := ratio_mono hκ
  exact (inv_rootR_le hK hL hs).trans
    (div_le_div₀ (by linarith) h₁ (by linarith) (by linarith))

theorem inv_q (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hs : 4 < s) :
    1 / denQ K L s ≤ ratio κ ^ 2 := by
  have h₀ := ratio_pos hK
  have h₁ := ratio_mono hκ
  refine (inv_denQ_le hK hL hs).trans ?_
  calc ratio K ^ 2 / (s + L) ^ 2 ≤ ratio K ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith))
    _ ≤ _ := by gcongr

theorem weight_kappa (c : ℝ) : IntegrableOn (fun s => c * (2 / (rootW s * (s + 0)))) (Ioi 4) :=
  (kernel_int le_rfl).const_mul c

theorem square_root (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    rootR K L s ^ 2 = (s + K) ^ 2 + L * (2 * (s - K) + L) := by
  rw [rootR_sq hK hL hs, sumN]; ring

theorem abs_num (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : L ≤ κ) (hs : 4 < s) :
    |2 * (s - K) + L| ≤ (2 + κ) * (s + K) := by
  have : 0 ≤ κ := hL.trans hκ
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_three {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) : |a * b * c| = |a| * b * c := by
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]

/-! ### The difference quotients -/

/-- The difference quotient of the integrand of `N`. -/
def quotN (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  4 * p.1 / (rootR p.1 p.2 s * (sumN p.1 p.2 s + rootR p.1 p.2 s) * rootW s)

/-- The difference quotient of the integrand of `F`. -/
def quotF (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  4 * p.1 / ((sumN p.1 p.2 s + rootR p.1 p.2 s) * rootW s)

/-- The difference quotient of the integrand of `E`. -/
def quotE (p : ℝ × ℝ) (s : ℝ) : ℝ :=
  -(2 * (s - p.1) + p.2) / (rootR p.1 p.2 s * (s + p.1) * (s + p.1 + rootR p.1 p.2 s) * rootW s)

/-- The difference quotient of the integrand of `A`. -/
def quotA (p : ℝ × ℝ) (s : ℝ) : ℝ := logL p.1 p.2 s *
  (4 * p.1 / (rootR p.1 p.2 s * sumN p.1 p.2 s * (sumN p.1 p.2 s + rootR p.1 p.2 s)))

/-- The difference quotient of the integrand of `Q`. -/
def quotQ (p : ℝ × ℝ) (s : ℝ) : ℝ := -(s / rootW s) *
  ((2 * (s - p.1) + p.2) /
      ((s + p.1 + rootR p.1 p.2 s) * rootR p.1 p.2 s * (s + p.1) * denQ p.1 p.2 s) +
    (2 * (s - p.1) + p.2 + s * p.1) / (denQ p.1 p.2 s * (s + p.1) ^ 3))

theorem quot_meas (p : ℝ × ℝ) : Measurable (quotN p) ∧ Measurable (quotF p) ∧
    Measurable (quotE p) ∧ Measurable (quotA p) ∧ Measurable (quotQ p) := by
  have h₁ := measurable_rootR p.1 p.2
  have h₂ := measurable_sumN p.1 p.2
  have h₃ := measurable_denQ p.1 p.2
  have h₄ := measurable_logL p.1 p.2
  have h₅ := measurable_rootW
  unfold quotN quotF quotE quotA quotQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop

theorem quotN_bound (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hs : 4 < s) :
    |quotN (K, L) s| ≤ 2 * κ * ratio κ * (2 / (rootW s * (s + 0))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hn := sumN_ge (L := L) (s := s) hK
  have hs₀ : 0 < s := by linarith
  have hk := hK.trans hκ
  have hc := ratio_pos hk
  have hnr : 0 < sumN K L s + rootR K L s := by linarith
  have h₁ := inv_r hK hL hκ hs
  have h₂ : 1 / (sumN K L s + rootR K L s) ≤ 1 := (div_le_one hnr).2 (by linarith)
  have e : quotN (K, L) s = 4 * K * (1 / rootR K L s) * (1 / (sumN K L s + rootR K L s)) *
      (1 / rootW s) := by rw [quotN]; field_simp
  rw [e, abs_of_nonneg (by positivity)]
  calc _ ≤ 4 * κ * (ratio κ / s) * 1 * (1 / rootW s) := by gcongr
    _ = _ := by rw [add_zero]; field_simp; ring

theorem quotF_bound (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hs : 4 < s) :
    |quotF (K, L) s| ≤ 2 * κ * (2 / (rootW s * (s + 0))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hn := sumN_ge (L := L) (s := s) hK
  have hs₀ : 0 < s := by linarith
  have hk := hK.trans hκ
  have hnr : 0 < sumN K L s + rootR K L s := by linarith
  have h₂ : 1 / (sumN K L s + rootR K L s) ≤ 1 / s := one_div_le_one_div_of_le hs₀ (by linarith)
  have e : quotF (K, L) s = 4 * K * (1 / (sumN K L s + rootR K L s)) * (1 / rootW s) := by
    rw [quotF]; field_simp
  rw [e, abs_of_nonneg (by positivity)]
  calc _ ≤ 4 * κ * (1 / s) * (1 / rootW s) := by gcongr
    _ = _ := by rw [add_zero]; field_simp; ring

theorem quotE_bound (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hκ' : L ≤ κ) (hs : 4 < s) :
    |quotE (K, L) s| ≤ (2 + κ) * ratio κ / 2 * (2 / (rootW s * (s + 0))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hs₀ : 0 < s := by linarith
  have hk := hK.trans hκ
  have hc := ratio_pos hk
  have hu : 0 < s + K := by linarith
  have h₁ := inv_r hK hL hκ hs
  have h₂ : 1 / (s + K + rootR K L s) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h₃ : |2 * (s - K) + L| * (1 / (s + K)) ≤ 2 + κ := by
    rw [mul_one_div, div_le_iff₀ hu]
    exact abs_num hK hL hκ' hs
  have e : quotE (K, L) s = -(2 * (s - K) + L) * (1 / (s + K) * (1 / rootR K L s) *
      (1 / (s + K + rootR K L s)) * (1 / rootW s)) := by rw [quotE]; field_simp
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity :
    0 ≤ 1 / (s + K) * (1 / rootR K L s) * (1 / (s + K + rootR K L s)) * (1 / rootW s))]
  calc _ = |2 * (s - K) + L| * (1 / (s + K)) * (1 / rootR K L s) *
        (1 / (s + K + rootR K L s)) * (1 / rootW s) := by ring
    _ ≤ (2 + κ) * (ratio κ / s) * 1 * (1 / rootW s) := by gcongr
    _ = _ := by rw [add_zero]; field_simp

theorem quotA_bound (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hs : 4 < s) :
    |quotA (K, L) s| ≤ 4 * κ * ratio κ *
      ((log (ratio κ ^ 2) + log (s + 0)) / (s + 0) ^ 3) := by
  have hr := rootR_pos hK hL hs
  have hn := sumN_ge (L := L) (s := s) hK
  have hs₀ : 0 < s := by linarith
  have hk := hK.trans hκ
  have hc := ratio_pos hk
  have hc₀ := ratio_pos hK
  have hm := ratio_mono hκ
  have hn₀ : 0 < sumN K L s := by linarith
  have hl := logL_nonneg hK hL hs
  have h₀ : logL K L s ≤ log (ratio κ ^ 2) + log s := by
    refine (logL_le hK hL hs).trans ?_
    rw [← log_mul (by positivity) hs₀.ne']
    exact log_le_log (by positivity) (by gcongr)
  have h₁ := inv_r hK hL hκ hs
  have h₂ : 1 / (sumN K L s + rootR K L s) ≤ 1 / s := one_div_le_one_div_of_le hs₀ (by linarith)
  have h₃ : 1 / sumN K L s ≤ 1 / s := one_div_le_one_div_of_le hs₀ (by linarith)
  have h₄ := hl.trans h₀
  have e : quotA (K, L) s = logL K L s * (4 * K * (1 / rootR K L s) * (1 / sumN K L s) *
      (1 / (sumN K L s + rootR K L s))) := by rw [quotA]; field_simp
  rw [e, abs_of_nonneg (by positivity)]
  calc _ ≤ (log (ratio κ ^ 2) + log s) * (4 * κ * (ratio κ / s) * (1 / s) * (1 / s)) := by gcongr
    _ = _ := by rw [add_zero]; field_simp

theorem quotQ_bound (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : K ≤ κ) (hκ' : L ≤ κ) (hs : 4 < s) :
    |quotQ (K, L) s| ≤ ((2 + κ) * ratio κ ^ 3 + (2 + 2 * κ) * ratio κ ^ 2) / 2 *
      (2 / (rootW s * (s + 0))) := by
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hq := denQ_pos hK hL hs
  have hs₀ : 0 < s := by linarith
  have hk := hK.trans hκ
  have hc := ratio_pos hk
  have hu : 0 < s + K := by linarith
  have h₁ := inv_r hK hL hκ hs
  have h₂ := inv_q hK hL hκ hs
  have h₃ : s * (1 / (s + K + rootR K L s)) ≤ 1 := by
    rw [mul_one_div]; exact (div_le_one (by linarith)).2 (by linarith)
  have h₃' : s * (1 / (s + K)) ≤ 1 := by
    rw [mul_one_div]; exact (div_le_one (by linarith)).2 (by linarith)
  have h₃'' : 1 / (s + K) ≤ 1 / s := one_div_le_one_div_of_le hs₀ (by linarith)
  have h₄ := abs_num hK hL hκ' hs
  have h₅ : |2 * (s - K) + L| * (1 / (s + K)) ≤ 2 + κ := by
    rw [mul_one_div, div_le_iff₀ hu]; exact h₄
  have h₆ : |2 * (s - K) + L + s * K| * (1 / (s + K)) ≤ 2 + 2 * κ := by
    rw [mul_one_div, div_le_iff₀ hu]
    have : 0 ≤ s * K := by positivity
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg this]
    have : s * K ≤ κ * (s + K) := by nlinarith
    linarith
  have e : quotQ (K, L) s = -(1 / rootW s) *
      ((2 * (s - K) + L) * (1 / (s + K)) * (s * (1 / (s + K + rootR K L s)) *
        (1 / rootR K L s) * (1 / denQ K L s)) +
      (2 * (s - K) + L + s * K) * (1 / (s + K)) * (s * (1 / (s + K)) * (1 / (s + K)) *
        (1 / denQ K L s))) := by
    rw [quotQ]; field_simp
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / rootW s)]
  have a₁ : 0 ≤ s * (1 / (s + K + rootR K L s)) * (1 / rootR K L s) * (1 / denQ K L s) := by
    positivity
  have a₂ : 0 ≤ s * (1 / (s + K)) * (1 / (s + K)) * (1 / denQ K L s) := by positivity
  have a₃ : (0 : ℝ) ≤ 1 / (s + K) := by positivity
  calc _ ≤ 1 / rootW s * (|2 * (s - K) + L| * (1 / (s + K)) *
        (s * (1 / (s + K + rootR K L s)) * (1 / rootR K L s) * (1 / denQ K L s)) +
      |2 * (s - K) + L + s * K| * (1 / (s + K)) * (s * (1 / (s + K)) * (1 / (s + K)) *
        (1 / denQ K L s))) := by
        gcongr
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_three a₃ a₁, abs_three a₃ a₂]
    _ ≤ 1 / rootW s * ((2 + κ) * (1 * (ratio κ / s) * ratio κ ^ 2) +
        (2 + 2 * κ) * (1 * (1 / s) * ratio κ ^ 2)) := by gcongr
    _ = _ := by rw [add_zero]; field_simp

/-! ### Continuity of the integrated quotients -/

theorem quotN_cont :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in Ioi (4 : ℝ), quotN p s) quadrant := by
  refine continuousOn_of_bound (fun p => (quot_meas p).1) (fun κ _ => weight_kappa _)
    (fun κ K L s hK hL hκ _ hs => quotN_bound hK hL hκ hs) fun s hs => ?_
  have h₁ := continuous_rootR s
  have h₂ := continuous_sumN s
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  have := rootR_pos hp.1 hp.2 hs
  have := sumN_pos hp.1 hp.2 hs
  have := rootW_pos hs
  positivity

theorem quotF_cont :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in Ioi (4 : ℝ), quotF p s) quadrant := by
  refine continuousOn_of_bound (fun p => (quot_meas p).2.1) (fun κ _ => weight_kappa _)
    (fun κ K L s hK hL hκ _ hs => quotF_bound hK hL hκ hs) fun s hs => ?_
  have h₁ := continuous_rootR s
  have h₂ := continuous_sumN s
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  have := rootR_pos hp.1 hp.2 hs
  have := sumN_pos hp.1 hp.2 hs
  have := rootW_pos hs
  positivity

theorem quotE_cont :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in Ioi (4 : ℝ), quotE p s) quadrant := by
  refine continuousOn_of_bound (fun p => (quot_meas p).2.2.1) (fun κ _ => weight_kappa _)
    (fun κ K L s hK hL hκ hκ' hs => quotE_bound hK hL hκ hκ' hs) fun s hs => ?_
  have h₁ := continuous_rootR s
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  have := rootR_pos hp.1 hp.2 hs
  have := rootW_pos hs
  have h₀ : 0 ≤ p.1 := hp.1
  have : 0 < s := by linarith
  positivity

theorem quotA_cont :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in Ioi (4 : ℝ), quotA p s) quadrant := by
  refine continuousOn_of_bound (fun p => (quot_meas p).2.2.2.1)
    (fun κ hκ => (log_cube_facts le_rfl (log_ratio_nonneg hκ)).1.const_mul _)
    (fun κ K L s hK hL hκ _ hs => quotA_bound hK hL hκ hs) fun s hs => ?_
  have h₁ := continuous_rootR s
  have h₂ := continuous_sumN s
  refine (continuousOn_logL hs).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
  have := rootR_pos hp.1 hp.2 hs
  have := sumN_pos hp.1 hp.2 hs
  positivity

theorem quotQ_cont :
    ContinuousOn (fun p : ℝ × ℝ => ∫ s in Ioi (4 : ℝ), quotQ p s) quadrant := by
  refine continuousOn_of_bound (fun p => (quot_meas p).2.2.2.2) (fun κ _ => weight_kappa _)
    (fun κ K L s hK hL hκ hκ' hs => quotQ_bound hK hL hκ hκ' hs) fun s hs => ?_
  have h₁ := continuous_rootR s
  have h₂ := continuous_denQ s
  refine continuousOn_const.mul ((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_).add
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)) <;>
  · have := rootR_pos hp.1 hp.2 hs
    have := denQ_pos hp.1 hp.2 hs
    have h₀ : 0 ≤ p.1 := hp.1
    have : 0 < s := by linarith
    positivity

/-! ### The derivatives as integrals -/

theorem funN_quot (hK : 0 ≤ K) (hL : 0 ≤ L) :
    funN K L = funN K 0 + L * ∫ s in Ioi (4 : ℝ), quotN (K, L) s := by
  refine split (integrand_N hK le_rfl) (bounded_int (quot_meas _).1 (weight_kappa _)
    fun s hs => quotN_bound hK hL le_rfl hs) fun s hs => ?_
  have hw := (rootW_pos hs).ne'
  have hr := rootR_pos hK hL hs
  have hn := sumN_pos hK hL hs
  have h := sumN_sub_rootR hK hL hs
  have hu : s + K ≠ 0 := by linarith
  rw [rootR_zero hK hs, show sumN K 0 s = s + K by rw [sumN, add_zero], div_self hu, sub_self,
    zero_div, zero_add, quotN]
  have e : sumN K L s / rootR K L s - 1 = (sumN K L s - rootR K L s) / rootR K L s := by
    field_simp
  rw [e, h]
  field_simp

theorem funF_quot (hK : 0 ≤ K) (hL : 0 ≤ L) :
    funF K L = funF K 0 + L * ∫ s in Ioi (4 : ℝ), quotF (K, L) s := by
  refine split (integrand_F hK le_rfl) (bounded_int (quot_meas _).2.1 (weight_kappa _)
    fun s hs => quotF_bound hK hL le_rfl hs) fun s hs => ?_
  have hw := (rootW_pos hs).ne'
  have hr := rootR_pos hK hL hs
  have hn := sumN_pos hK hL hs
  rw [rootR_zero hK hs, show sumN K 0 s = s + K by rw [sumN, add_zero], sub_self,
    zero_div, zero_add, quotF, sumN_sub_rootR hK hL hs]
  field_simp

theorem funA_quot (hK : 0 ≤ K) (hL : 0 ≤ L) :
    funA K L = funA K 0 + L * ∫ s in Ioi (4 : ℝ), quotA (K, L) s := by
  refine split (integrand_A hK le_rfl) (bounded_int (quot_meas _).2.2.2.1
    ((log_cube_facts le_rfl (log_ratio_nonneg hK)).1.const_mul _)
    fun s hs => quotA_bound hK hL le_rfl hs) fun s hs => ?_
  have hr := rootR_pos hK hL hs
  have hn := sumN_pos hK hL hs
  rw [rootR_zero hK hs, show sumN K 0 s = s + K by rw [sumN, add_zero], sub_self,
    mul_zero, zero_add, quotA]
  have e : 1 / rootR K L s - 1 / sumN K L s =
      (sumN K L s - rootR K L s) / (rootR K L s * sumN K L s) := by field_simp
  rw [e, sumN_sub_rootR hK hL hs]
  field_simp

theorem inv_diff (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : 4 < s) :
    s + K - rootR K L s = -(L * (2 * (s - K) + L)) / (s + K + rootR K L s) := by
  have hr := rootR_pos hK hL hs
  have h : s + K + rootR K L s ≠ 0 := by positivity
  rw [eq_div_iff h]
  linear_combination -square_root hK hL hs

theorem funE_quot (hK : 0 ≤ K) (hL : 0 ≤ L) :
    funE K L = funE K 0 + L * ∫ s in Ioi (4 : ℝ), quotE (K, L) s := by
  refine split (integrand_E hK le_rfl) (bounded_int (quot_meas _).2.2.1 (weight_kappa _)
    fun s hs => quotE_bound (κ := K + L) hK hL (by linarith) (by linarith) hs) fun s hs => ?_
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hu : 0 < s + K := by linarith
  have e : 1 / (rootR K L s * rootW s) = 1 / ((s + K) * rootW s) +
      (s + K - rootR K L s) / (rootR K L s * (s + K) * rootW s) := by field_simp; ring
  rw [rootR_zero hK hs, e, inv_diff hK hL hs, quotE]
  field_simp

theorem funQ_quot (hK : 0 ≤ K) (hL : 0 ≤ L) :
    funQ K L = funQ K 0 + L * ∫ s in Ioi (4 : ℝ), quotQ (K, L) s := by
  refine split (integrand_Q hK le_rfl) (bounded_int (quot_meas _).2.2.2.2 (weight_kappa _)
    fun s hs => quotQ_bound (κ := K + L) hK hL (by linarith) (by linarith) hs) fun s hs => ?_
  have hw := rootW_pos hs
  have hr := rootR_pos hK hL hs
  have hq := denQ_pos hK hL hs
  have hs₀ : 0 < s := by linarith
  have hu : 0 < s + K := by linarith
  have e₀ : denQ K 0 s = (s + K) ^ 2 := by rw [denQ, rootR_zero hK hs]; ring
  have e : s / (rootR K L s * rootW s * denQ K L s) = s / ((s + K) * rootW s * (s + K) ^ 2) +
      s / rootW s * ((s + K - rootR K L s) / (rootR K L s * (s + K) * denQ K L s) +
        ((s + K) ^ 2 - denQ K L s) / (denQ K L s * (s + K) ^ 3)) := by field_simp; ring
  have e₁ : (s + K) ^ 2 - denQ K L s = -(L * (2 * (s - K) + L + s * K)) := by
    rw [denQ, square_root hK hL hs]; ring
  rw [rootR_zero hK hs, e₀, e, inv_diff hK hL hs, e₁, quotQ]
  field_simp
  ring

/-! ### The moments -/

/-- The moments `∫ 1 / (w (s + K)^m) ds`. -/
def moment (m : ℕ) (K : ℝ) : ℝ := ∫ s in Ioi (4 : ℝ), 1 / (rootW s * (s + K) ^ m)

theorem moment_int (hK : 0 ≤ K) (m : ℕ) :
    IntegrableOn (fun s => 1 / (rootW s * (s + K) ^ (m + 1))) (Ioi 4) := by
  have := measurable_rootW
  refine bounded_int (by fun_prop) ((kernel_int hK).const_mul (1 / 2)) fun s hs => ?_
  have hw := rootW_pos hs
  have hu : 1 ≤ s + K := by linarith
  have h₀ : 0 < s + K := by linarith
  rw [abs_of_nonneg (by positivity)]
  calc 1 / (rootW s * (s + K) ^ (m + 1)) ≤ 1 / (rootW s * (s + K) ^ 1) := by
        gcongr
        omega
    _ = _ := by field_simp

theorem moment_one (hK : 0 < K) : moment 1 K = loopJ K / 2 := by
  rw [moment, loopJ_eq hK, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have := rootW_pos hs
  simp only [pow_one]
  field_simp

theorem rootW_deriv (hs : 4 < s) : HasDerivAt rootW ((s - 2) / rootW s) s := by
  have hw := rootW_pos hs
  have h := ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).sub_const 4)).sqrt (sqrt_pos.1 hw).ne'
  refine h.congr_deriv ?_
  change _ / (2 * rootW s) = _
  field_simp
  ring

theorem rootW_cont : Continuous rootW := by unfold rootW; fun_prop

theorem rootW_four : rootW 4 = 0 := by simp [rootW]

theorem edge_deriv (hK : 0 ≤ K) (m : ℕ) (hs : 4 < s) :
    HasDerivAt (fun s => rootW s / (s + K) ^ (m + 1))
      (-m * (1 / (rootW s * (s + K) ^ m)) +
        (2 * m + 1) * (K + 2) * (1 / (rootW s * (s + K) ^ (m + 1))) -
        (m + 1) * (K * (K + 4)) * (1 / (rootW s * (s + K) ^ (m + 2)))) s := by
  have hw := rootW_pos hs
  have hu : 0 < s + K := by linarith
  have h := (rootW_deriv hs).fun_div (((hasDerivAt_id' s).add_const K).fun_pow (m + 1))
    (pow_pos hu _).ne'
  refine h.congr_deriv ?_
  have e := rootW_sq hs
  have es : s = s + K - K := by ring
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  have hP := pow_pos hu m
  rw [show (s + K) ^ (m + 1) = (s + K) ^ m * (s + K) from pow_succ _ _,
    show (s + K) ^ (m + 2) = (s + K) ^ m * (s + K) ^ 2 from pow_add _ _ _]
  generalize (s + K) ^ m = P at *
  field_simp
  rw [e]
  ring

theorem moment_two (hK : 0 < K) :
    K * (K + 4) * moment 2 K = (K + 2) * (loopJ K / 2) - 1 := by
  have hi : IntegrableOn (fun s => (K + 2) * (1 / (rootW s * (s + K) ^ 1)) -
      K * (K + 4) * (1 / (rootW s * (s + K) ^ 2))) (Ioi 4) :=
    ((moment_int hK.le 0).const_mul _).sub ((moment_int hK.le 1).const_mul _)
  have hd : ∀ s ∈ Ioi (4 : ℝ), HasDerivAt (fun s => rootW s / (s + K) ^ 1)
      ((K + 2) * (1 / (rootW s * (s + K) ^ 1)) -
        K * (K + 4) * (1 / (rootW s * (s + K) ^ 2))) s := fun s hs =>
    (edge_deriv hK.le 0 hs).congr_deriv (by push_cast; ring)
  have hl : Tendsto (fun s => rootW s / (s + K) ^ 1) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun s : ℝ => 1 - K / (s + K)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ K tendsto_id))
    have h₂ := velocity_tendsto.mul h₁
    rw [sub_zero, mul_one] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_gt_atTop 4] with s hs
    have hs₀ : 0 < s := by linarith
    have hu : 0 < s + K := by linarith
    have e : rootW s = s * √(1 - 4 / s) := by
      rw [rootW, show s * (s - 4) = s ^ 2 * (1 - 4 / s) by field_simp, sqrt_mul (sq_nonneg s),
        sqrt_sq hs₀.le]
    rw [e]
    field_simp
    ring
  have hc : ContinuousWithinAt (fun s => rootW s / (s + K) ^ 1) (Ici 4) 4 :=
    (rootW_cont.continuousAt.div (by fun_prop) (by positivity)).continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hl
  rw [integral_sub ((moment_int hK.le 0).const_mul _) ((moment_int hK.le 1).const_mul _),
    integral_const_mul, integral_const_mul, rootW_four, zero_div, sub_zero] at h
  change (K + 2) * moment 1 K - K * (K + 4) * moment 2 K = 1 at h
  rw [moment_one hK] at h
  linarith

/-- The recurrence of the moments. -/
theorem moment_rec (hK : 0 ≤ K) (n : ℕ) : (n + 2) * (K * (K + 4)) * moment (n + 3) K =
    (2 * n + 3) * (K + 2) * moment (n + 2) K - (n + 1) * moment (n + 1) K := by
  have i₁ := (moment_int hK n).const_mul (-((n + 1 : ℕ) : ℝ))
  have i₂ := (moment_int hK (n + 1)).const_mul ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (K + 2))
  have i₃ := (moment_int hK (n + 2)).const_mul ((((n + 1 : ℕ) : ℝ) + 1) * (K * (K + 4)))
  have i₄ : IntegrableOn (fun s => -((n + 1 : ℕ) : ℝ) * (1 / (rootW s * (s + K) ^ (n + 1))) +
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * (K + 2) * (1 / (rootW s * (s + K) ^ (n + 1 + 1))))
        (Ioi 4) := i₁.add i₂
  have hl : Tendsto (fun s => rootW s / (s + K) ^ (n + 1 + 1)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s : ℝ => 1 / (s + K)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ K tendsto_id)
    refine squeeze_zero' ?_ ?_ h₁
    · filter_upwards [eventually_gt_atTop 4] with s hs
      have := rootW_pos hs
      have : 0 < s + K := by linarith
      positivity
    · filter_upwards [eventually_gt_atTop 4] with s hs
      have hu : 1 ≤ s + K := by linarith
      have h₀ : 0 < s + K := by linarith
      have hw := rootW_lt hs
      rw [div_le_div_iff₀ (by positivity) h₀, one_mul, pow_succ, pow_succ]
      have : 1 ≤ (s + K) ^ n := one_le_pow₀ hu
      nlinarith [mul_pos h₀ h₀, mul_le_mul_of_nonneg_right this (mul_pos h₀ h₀).le,
        mul_le_mul_of_nonneg_right (show rootW s ≤ s + K by linarith) h₀.le]
  have hc : ContinuousWithinAt (fun s => rootW s / (s + K) ^ (n + 1 + 1)) (Ici 4) 4 :=
    (rootW_cont.continuousAt.div (by fun_prop) (by positivity)).continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun s hs => edge_deriv hK (n + 1) hs)
    (i₄.sub i₃) hl
  rw [integral_sub i₄ i₃, integral_add i₁ i₂, integral_const_mul, integral_const_mul,
    integral_const_mul, rootW_four, zero_div, sub_zero] at h
  change -((n + 1 : ℕ) : ℝ) * moment (n + 1) K + (2 * ((n + 1 : ℕ) : ℝ) + 1) * (K + 2) *
    moment (n + 2) K - (((n + 1 : ℕ) : ℝ) + 1) * (K * (K + 4)) * moment (n + 3) K = 0 at h
  push_cast at h
  linear_combination -h

/-! ### The derivatives at `L = 0` -/

theorem at_zero (hK : 0 ≤ K) (hs : 4 < s) : rootR K 0 s = s + K ∧ sumN K 0 s = s + K ∧
    denQ K 0 s = (s + K) ^ 2 := by
  refine ⟨rootR_zero hK hs, by rw [sumN, add_zero], ?_⟩
  rw [denQ, rootR_zero hK hs]; ring

/-- **`N` at `L = 0`**: the value is `0` and the derivative is `2 K ∫ 1 / (w (s + K)²)`. -/
theorem funN_deriv_zero (hK : 0 ≤ K) :
    HasDerivWithinAt (funN K) (2 * K * moment 2 K) (Ici 0) 0 := by
  refine (one_sided (fun L hL => funN_quot hK hL) (restrict quotN_cont hK)).congr_deriv ?_
  rw [moment, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  obtain ⟨h₁, h₂, -⟩ := at_zero hK hs
  have := rootW_pos hs
  have : 0 < s + K := by linarith [mem_Ioi.1 hs]
  simp only [quotN, h₁, h₂]
  field_simp
  ring

/-- **`F` at `L = 0`**: the value is `0` and the derivative is `K J(K)`. -/
theorem funF_deriv_zero (hK : 0 < K) : HasDerivWithinAt (funF K) (K * loopJ K) (Ici 0) 0 := by
  refine (one_sided (fun L hL => funF_quot hK.le hL) (restrict quotF_cont hK.le)).congr_deriv ?_
  rw [show K * loopJ K = 2 * K * moment 1 K by rw [moment_one hK]; ring, moment,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  obtain ⟨h₁, h₂, -⟩ := at_zero hK.le hs
  have := rootW_pos hs
  have : 0 < s + K := by linarith [mem_Ioi.1 hs]
  simp only [quotF, h₁, h₂]
  field_simp
  ring

/-- **`E` at `L = 0`**: the value is `J(K) / 2`; the derivative is a combination of moments. -/
theorem funE_deriv_zero (hK : 0 ≤ K) :
    HasDerivWithinAt (funE K) (2 * K * moment 3 K - moment 2 K) (Ici 0) 0 := by
  refine (one_sided (fun L hL => funE_quot hK hL) (restrict quotE_cont hK)).congr_deriv ?_
  rw [moment, moment, ← integral_const_mul,
    ← integral_sub ((moment_int hK 2).const_mul _) (moment_int hK 1)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  obtain ⟨h₁, -, -⟩ := at_zero hK hs
  have := rootW_pos hs
  have : 0 < s + K := by linarith [mem_Ioi.1 hs]
  simp only [quotE, h₁]
  field_simp
  ring

/-- The value of `Q` at `L = 0`. -/
theorem funQ_zero (hK : 0 ≤ K) : funQ K 0 = moment 2 K - K * moment 3 K := by
  rw [moment, moment, ← integral_const_mul,
    ← integral_sub (moment_int hK 1) ((moment_int hK 2).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  obtain ⟨h₁, -, h₃⟩ := at_zero hK hs
  have := rootW_pos hs
  have : 0 < s + K := by linarith [mem_Ioi.1 hs]
  simp only [h₁, h₃]
  field_simp
  ring

/-- **`Q` at `L = 0`**: the derivative as a combination of moments. -/
theorem funQ_deriv_zero (hK : 0 ≤ K) : HasDerivWithinAt (funQ K)
    (K * (2 * K + 9) * moment 4 K - (K + 3) * moment 3 K - K ^ 2 * (K + 6) * moment 5 K)
      (Ici 0) 0 := by
  refine (one_sided (fun L hL => funQ_quot hK hL) (restrict quotQ_cont hK)).congr_deriv ?_
  have i₃ := (moment_int hK 2).const_mul (K + 3)
  have i₄ := (moment_int hK 3).const_mul (K * (2 * K + 9))
  have i₅ := (moment_int hK 4).const_mul (K ^ 2 * (K + 6))
  have i : IntegrableOn (fun s => K * (2 * K + 9) * (1 / (rootW s * (s + K) ^ 4)) -
      (K + 3) * (1 / (rootW s * (s + K) ^ 3))) (Ioi 4) := i₄.sub i₃
  rw [moment, moment, moment, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub i₄ i₃, ← integral_sub i i₅]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  obtain ⟨h₁, -, h₃⟩ := at_zero hK hs
  have := rootW_pos hs
  have : 0 < s + K := by linarith [mem_Ioi.1 hs]
  simp only [quotQ, h₁, h₃]
  field_simp
  ring

/-- The logarithm at `L = 0` does not depend on `K`. -/
theorem logL_zero (hK : 0 ≤ K) (hs : 4 < s) : logL K 0 s = Elem.pair 1 1 s := by
  obtain ⟨h₁, h₂, -⟩ := at_zero hK hs
  have hs₀ : 0 < s := by linarith
  have hu : 0 < s + K := by linarith
  obtain ⟨h₃, h₄⟩ := Elem.speed_args hs₀
  have e : rootW s / s = Elem.speed s := by rw [Elem.rootW_eq hs₀]; field_simp
  rw [logL, h₁, h₂, e, Elem.pair, one_mul, ← log_div h₃.ne' h₄.ne',
    show s + K + Elem.speed s * (s + K) = (s + K) * (1 + Elem.speed s) by ring,
    show s + K - Elem.speed s * (s + K) = (s + K) * (1 - Elem.speed s) by ring,
    mul_div_mul_left _ _ hu.ne']

/-- Integration by parts of the logarithm at `L = 0`. -/
theorem log_moment (hK : 0 ≤ K) : IntegrableOn (fun s => quotA (K, 0) s) (Ioi 4) ∧
    ∫ s in Ioi (4 : ℝ), quotA (K, 0) s = K * moment 2 K := by
  have hi : IntegrableOn (quotA (K, 0)) (Ioi 4) := bounded_int (quot_meas _).2.2.2.1
    ((log_cube_facts le_rfl (log_ratio_nonneg hK)).1.const_mul _)
    fun s hs => quotA_bound hK le_rfl le_rfl hs
  refine ⟨hi, ?_⟩
  have hm := (moment_int hK 1).const_mul K
  have hd : ∀ s ∈ Ioi (4 : ℝ), HasDerivAt (fun s => -K * Elem.pair 1 1 s / (s + K) ^ 2)
      (quotA (K, 0) s - K * (1 / (rootW s * (s + K) ^ (1 + 1)))) s := fun s hs => by
    have hw := (rootW_pos hs).ne'
    have hu : 0 < s + K := by linarith [mem_Ioi.1 hs]
    obtain ⟨h₁, h₂, -⟩ := at_zero hK hs
    refine (((Elem.half_deriv hs).const_mul (-K)).fun_div
      (((hasDerivAt_id' s).add_const K).fun_pow 2) (by positivity)).congr_deriv ?_
    simp only [quotA, h₁, h₂, logL_zero hK hs]
    field_simp
    norm_num
    ring
  have hc : ContinuousWithinAt (fun s => -K * Elem.pair 1 1 s / (s + K) ^ 2) (Ici 4) 4 := by
    obtain ⟨h₃, h₄⟩ := Elem.speed_args (s := 4) (by norm_num)
    have hB := Elem.speed_cont (s := 4) (by norm_num)
    have hp : ContinuousAt (Elem.pair 1 1) 4 :=
      ((continuousAt_const.add (continuousAt_const.mul hB)).log (by simpa using h₃.ne')).sub
        ((continuousAt_const.sub (continuousAt_const.mul hB)).log (by simpa using h₄.ne'))
    exact ((continuousAt_const.mul hp).div (by fun_prop) (by positivity)).continuousWithinAt
  have hl : Tendsto (fun s => -K * Elem.pair 1 1 s / (s + K) ^ 2) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s : ℝ => K * ratio K ^ 2 / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h₁
    filter_upwards [eventually_gt_atTop 4] with s hs
    have hs₀ : 0 < s := by linarith
    have hr := ratio_pos hK
    have h₂ := logL_nonneg hK le_rfl hs
    have h₃ := (logL_le hK le_rfl hs).trans (log_le_self (by positivity))
    rw [logL_zero hK hs] at h₂ h₃
    rw [norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_nonneg hK, abs_of_nonneg h₂,
      abs_of_nonneg (by positivity : 0 ≤ (s + K) ^ 2)]
    calc _ ≤ K * (ratio K ^ 2 * s) / s ^ 2 := by gcongr; linarith
      _ = _ := by field_simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd (hi.sub hm) hl
  rw [integral_sub hi hm, integral_const_mul, Elem.pair_four, mul_zero, zero_div, sub_zero] at h
  exact sub_eq_zero.1 h

/-- **`A` at `L = 0`**: the value is `0` and the derivative is `K ∫ 1 / (w (s + K)²)`. -/
theorem funA_deriv_zero (hK : 0 ≤ K) :
    HasDerivWithinAt (funA K) (K * moment 2 K) (Ici 0) 0 :=
  (one_sided (fun _ hL => funA_quot hK hL) (restrict quotA_cont hK)).congr_deriv (log_moment hK).2

/-! ### The derivatives in terms of `J(K)` -/

theorem moment_two_eq (hK : 0 < K) :
    moment 2 K = ((K + 2) * loopJ K - 2) / (2 * K * (K + 4)) := by
  rw [eq_div_iff (by positivity)]
  linear_combination 2 * moment_two hK

theorem moment_three_eq (hK : 0 < K) : moment 3 K =
    ((K ^ 2 + 4 * K + 6) * loopJ K - 3 * (K + 2)) / (2 * (K * (K + 4)) ^ 2) := by
  have h := moment_rec hK.le 0
  norm_num at h
  rw [moment_one hK, moment_two_eq hK] at h
  have e : moment 3 K = (3 * (K + 2) * (((K + 2) * loopJ K - 2) / (2 * K * (K + 4))) -
      loopJ K / 2) / (2 * (K * (K + 4))) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h
  rw [e]
  field_simp
  ring

theorem funE_slope (hK : 0 < K) : HasDerivWithinAt (funE K)
    (((K ^ 2 + 2 * K + 4) * loopJ K - 4 * (K + 1)) / (2 * K * (K + 4) ^ 2)) (Ici 0) 0 := by
  refine (funE_deriv_zero hK.le).congr_deriv ?_
  rw [moment_two_eq hK, moment_three_eq hK]
  field_simp
  ring

theorem funN_slope (hK : 0 < K) :
    HasDerivWithinAt (funN K) (((K + 2) * loopJ K - 2) / (K + 4)) (Ici 0) 0 := by
  refine (funN_deriv_zero hK.le).congr_deriv ?_
  rw [moment_two_eq hK]
  field_simp

theorem funA_slope (hK : 0 < K) :
    HasDerivWithinAt (funA K) (((K + 2) * loopJ K - 2) / (2 * (K + 4))) (Ici 0) 0 := by
  refine (funA_deriv_zero hK.le).congr_deriv ?_
  rw [moment_two_eq hK]
  field_simp

theorem funQ_zero_eq (hK : 0 < K) :
    funQ K 0 = (2 * (K + 1) * loopJ K + K - 2) / (2 * K * (K + 4) ^ 2) := by
  rw [funQ_zero hK.le, moment_two_eq hK, moment_three_eq hK]
  field_simp
  ring

theorem funQ_slope (hK : 0 < K) : HasDerivWithinAt (funQ K)
    (-((K ^ 4 + 16 * K ^ 3 + 102 * K ^ 2 + 24 * K + 72) +
      12 * (4 * K ^ 2 - 3 * K - 6) * loopJ K) / (12 * K ^ 2 * (K + 4) ^ 4)) (Ici 0) 0 := by
  have h₄ := moment_rec hK.le 1
  have h₅ := moment_rec hK.le 2
  norm_num at h₄ h₅
  have hp : 0 < K * (K + 4) := by positivity
  have e₄ : moment 4 K = (5 * (K + 2) * moment 3 K - 2 * moment 2 K) / (3 * (K * (K + 4))) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h₄
  have e₅ : moment 5 K = (7 * (K + 2) * moment 4 K - 3 * moment 3 K) / (4 * (K * (K + 4))) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h₅
  refine (funQ_deriv_zero hK.le).congr_deriv ?_
  rw [e₅, e₄, moment_two_eq hK, moment_three_eq hK]
  field_simp
  ring

/-! ### The values as limits -/

theorem near (f : ℝ → ℝ) {d : ℝ} (h : HasDerivWithinAt f d (Ici 0) 0) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  h.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem near_E (hK : 0 < K) : Tendsto (funE K) (𝓝[>] 0) (𝓝 (loopJ K / 2)) :=
  funE_zero hK ▸ near _ (funE_deriv_zero hK.le)

theorem near_N (hK : 0 ≤ K) : Tendsto (funN K) (𝓝[>] 0) (𝓝 0) := by
  have h := near _ (funN_deriv_zero hK)
  rwa [funN_zero hK] at h

theorem near_F (hK : 0 < K) : Tendsto (funF K) (𝓝[>] 0) (𝓝 0) := by
  have h := near _ (funF_deriv_zero hK)
  rwa [funF_zero hK.le] at h

theorem near_A (hK : 0 ≤ K) : Tendsto (funA K) (𝓝[>] 0) (𝓝 0) := by
  have h := near _ (funA_deriv_zero hK)
  rwa [funA_zero hK] at h

theorem near_Q (hK : 0 ≤ K) : Tendsto (funQ K) (𝓝[>] 0) (𝓝 (funQ K 0)) :=
  near _ (funQ_deriv_zero hK)

/-- `J(L) → 1` as `L → 0`. -/
theorem near_J : Tendsto loopJ (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun X : ℝ => 4 / (X + 4)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun X : ℝ => 4 / (X + 4)) 0 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    norm_num at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with X hX using loopJ_ge hX
  · filter_upwards [self_mem_nhdsWithin] with X hX using loopJ_le_one hX

/-- **The slope of `J` at `0`**: `(J(L) - 1) / L → -1 / 6`. -/
theorem near_J_slope : Tendsto (fun L => (loopJ L - 1) / L) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  have hw := measurable_rootW
  have hb : ∀ L s : ℝ, 0 ≤ L → 4 < s →
      |2 / (rootW s * (s * (s + L)))| ≤ 1 * (2 / (rootW s * (s + 0))) := fun L s hL hs => by
    have h₁ := rootW_pos hs
    have h₂ : 0 < s := by linarith
    rw [abs_of_nonneg (by positivity), one_mul, add_zero]
    refine div_le_div_of_nonneg_left two_pos.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h₂.le (by linarith)) h₁.le
  have hc : ContinuousOn (fun p : ℝ × ℝ => ∫ s in Ioi (4 : ℝ), 2 / (rootW s * (s * (s + p.2))))
      quadrant := by
    refine continuousOn_of_bound (fun p => by fun_prop) (fun κ _ => weight_kappa 1)
      (fun κ K L s _ hL _ _ hs => hb L s hL hs) fun s hs => ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
    have h₀ : 0 ≤ p.2 := hp.2
    have h₁ := rootW_pos hs
    have h₂ : 0 < s := by linarith
    positivity
  have h₀ : ∫ s in Ioi (4 : ℝ), 2 / (rootW s * (s * (s + 0))) = 1 / 6 := by
    have h := moment_rec (le_refl (0 : ℝ)) 0
    have h₁ : moment 1 0 = 1 / 2 := by
      have e : moment 1 0 = (∫ s in Ioi (4 : ℝ), 2 / (rootW s * s)) / 2 := by
        rw [moment, ← integral_div]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have := rootW_pos hs
        have : 0 < s := by linarith [mem_Ioi.1 hs]
        simp only [pow_one, add_zero]
        field_simp
      rw [e, kernel_zero_eq]
    norm_num at h
    rw [h₁] at h
    have h₂ : moment 2 0 = 1 / 12 := by linarith
    rw [show (1 : ℝ) / 6 = 2 * moment 2 0 by rw [h₂]; norm_num, moment, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [add_zero]
    ring
  have h := (restrict hc le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  simp only [h₀] at h
  refine (by simpa [neg_div] using h.neg : Tendsto (fun L => -∫ s in Ioi (4 : ℝ),
    2 / (rootW s * (s * (s + L)))) (𝓝[>] 0) (𝓝 (-1 / 6))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hL' : 0 < L := hL
  have hi : IntegrableOn (fun s => 2 / (rootW s * (s * (s + L)))) (Ioi 4) :=
    bounded_int (by fun_prop) (weight_kappa 1) fun s hs => hb L s hL'.le hs
  rw [eq_div_iff hL'.ne', loopJ_eq hL', ← kernel_zero_eq,
    ← integral_sub (kernel_int hL'.le) kernel_zero_int, neg_mul, mul_comm, ← integral_const_mul,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have h₁ := rootW_pos hs
  have h₂ : 0 < s := by linarith [mem_Ioi.1 hs]
  have h₃ : s + L ≠ 0 := by positivity
  field_simp
  ring

end

end Ends
end QED.FourLoop.DressedLoop.Num

end
