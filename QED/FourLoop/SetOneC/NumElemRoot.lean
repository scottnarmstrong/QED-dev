module

public import QED.FourLoop.SetOneC.NumElem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the relation from the derivative of the logarithm

The derivative in `s` of `l - log ((1 + B) / (1 - B))` integrates to zero over `s > 4`. This
expresses `N` through `E`, `Q` and `∫ 1 / (r w q)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num
namespace Elem
variable {K L s : ℝ}

theorem sumN_pos (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) : 0 < sumN K L s := by
  unfold sumN; positivity

theorem rootR_pos (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) : 0 < rootR K L s :=
  hs.trans_le (rootR_ge hK hL hs)

theorem rootR_deriv (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) :
    HasDerivAt (rootR K L) (sumN K L s / rootR K L s) s := by
  have hr := rootR_pos hK hL hs
  have h₁ : HasDerivAt (sumN K L) 1 s := ((hasDerivAt_id' s).add_const K).add_const L
  have h := ((h₁.fun_pow 2).sub_const (4 * K * L)).sqrt (sqrt_pos.mp hr).ne'
  refine h.congr_deriv ?_
  change _ / (2 * rootR K L s) = _
  field_simp
  norm_num

theorem log_args (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) :
    0 < sumN K L s + speed s * rootR K L s ∧ 0 < sumN K L s - speed s * rootR K L s := by
  have h₁ := mul_nonneg (speed_nonneg s) (rootR_pos hK hL hs).le
  have h₂ := mul_le_of_le_one_left (rootR_pos hK hL hs).le (speed_lt hs).le
  have h₃ := rootR_lt hK hL hs
  constructor <;> linarith [sumN_pos hK hL hs]

theorem logL_eq (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) :
    logL K L s = log (sumN K L s + speed s * rootR K L s) -
      log (sumN K L s - speed s * rootR K L s) := by
  obtain ⟨h₁, h₂⟩ := log_args hK hL hs
  have e : rootW s / s = speed s := by rw [rootW_eq hs]; field_simp
  rw [logL, e, log_div h₁.ne' h₂.ne']

theorem args_mul (hK : 0 < K) (hL : 0 < L) (hs : 4 ≤ s) :
    (sumN K L s + speed s * rootR K L s) * (sumN K L s - speed s * rootR K L s) =
      4 * denQ K L s / s := by
  have h₀ : 0 < s := by linarith
  have e : (sumN K L s + speed s * rootR K L s) * (sumN K L s - speed s * rootR K L s) =
    sumN K L s ^ 2 - speed s ^ 2 * rootR K L s ^ 2 := by ring
  rw [e, speed_sq hs, denQ, rootR_sq hK hL h₀, sumN]
  field_simp
  ring

/-- **The derivative of the logarithm `l` in `s`.** -/
theorem logL_deriv (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) : HasDerivAt (logL K L)
    ((sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
      (denQ K L s * rootR K L s * rootW s)) s := by
  have h₀ : 0 < s := by linarith
  obtain ⟨h₁, h₂⟩ := log_args hK hL h₀
  have hr := rootR_pos hK hL h₀
  have hB := speed_pos hs
  have hq := denQ_pos hK hL h₀
  have hn : HasDerivAt (sumN K L) 1 s := ((hasDerivAt_id' s).add_const K).add_const L
  have hm := (speed_deriv hs).fun_mul (rootR_deriv hK hL h₀)
  have h := ((hn.fun_add hm).log h₁.ne').fun_sub ((hn.fun_sub hm).log h₂.ne')
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h₀] with x hx using logL_eq hK hL hx
  have hp := args_mul hK hL hs.le
  have e₁ : rootR K L s ^ 2 = sumN K L s ^ 2 - 4 * K * L := by
    rw [rootR_sq hK hL h₀, sumN]; ring
  rw [rootW_eq h₀]
  generalize speed s = B at *
  generalize rootR K L s = r at *
  generalize sumN K L s = n at *
  generalize denQ K L s = q at *
  have a₁ := h₁.ne'
  have a₂ := h₂.ne'
  rw [div_sub_div _ _ a₁ a₂, hp]
  field_simp
  linear_combination (-2 * B ^ 2 * s ^ 2) * e₁

/-- The primitive which vanishes at both ends. -/
noncomputable def balance (K L s : ℝ) : ℝ := logL K L s - pair 1 1 s

theorem speed_quad (hs : 4 ≤ s) : (1 : ℝ) ^ 2 - 1 ^ 2 * speed s ^ 2 = 4 / s := by
  rw [speed_sq hs]; ring

theorem speed_args (hs : 0 < s) : 0 < 1 + speed s ∧ 0 < 1 - speed s :=
  ⟨by linarith [speed_nonneg s], by linarith [speed_lt hs]⟩

theorem half_deriv (hs : 4 < s) : HasDerivAt (pair 1 1) (1 / rootW s) s := by
  have h₀ : 0 < s := by linarith
  obtain ⟨h₁, h₂⟩ := speed_args h₀
  have hB := speed_deriv hs
  have h₃ := (((hB.const_mul 1).const_add 1).log (by linarith)).fun_sub
    (((hB.const_mul 1).const_sub 1).log (by linarith))
  refine h₃.congr_deriv ?_
  have hw := (rootW_pos hs).ne'
  have e := speed_quad hs.le
  have a₁ : 1 + 1 * speed s ≠ 0 := by linarith
  have a₂ : 1 - 1 * speed s ≠ 0 := by linarith
  have e' : (1 + 1 * speed s) * (1 - 1 * speed s) = 4 / s := by linear_combination e
  rw [div_sub_div _ _ a₁ a₂, e']
  field_simp
  ring

theorem balance_cont (hK : 0 < K) (hL : 0 < L) : ContinuousAt (balance K L) 4 := by
  have h₀ : (0 : ℝ) < 4 := by norm_num
  obtain ⟨h₁, h₂⟩ := log_args hK hL h₀
  obtain ⟨h₃, h₄⟩ := speed_args h₀
  have hB := speed_cont (s := 4) h₀.ne'
  have hr := (rootR_deriv hK hL h₀).continuousAt
  have hn : ContinuousAt (sumN K L) 4 := by unfold sumN; fun_prop
  have hl : ContinuousAt (logL K L) 4 := by
    refine (((hn.add (hB.mul hr)).log h₁.ne').sub ((hn.sub (hB.mul hr)).log h₂.ne')).congr ?_
    filter_upwards [lt_mem_nhds h₀] with x hx using (logL_eq hK hL hx).symm
  exact hl.sub (((continuousAt_const.add
    (continuousAt_const.mul hB)).log (by simpa using h₃.ne')).sub
    ((continuousAt_const.sub (continuousAt_const.mul hB)).log (by simpa using h₄.ne')))

theorem balance_four (hK : 0 < K) (hL : 0 < L) : balance K L 4 = 0 := by
  rw [balance, pair_four, logL_eq hK hL (by norm_num), speed_four]
  simp

/-- The primitive in the variable `1 / s`. -/
noncomputable def far (K L e : ℝ) : ℝ :=
  log (((1 + (K + L) * e) + √(1 - 4 * e) * √(1 + 2 * (K + L) * e + (K - L) ^ 2 * e ^ 2)) ^ 2 /
    ((1 + (2 * (K + L) + K * L) * e + (K - L) ^ 2 * e ^ 2) * (1 + √(1 - 4 * e)) ^ 2))

theorem balance_far (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) : balance K L s = far K L s⁻¹ := by
  have h₀ : 0 < s := by linarith
  obtain ⟨h₁, h₂⟩ := log_args hK hL h₀
  obtain ⟨h₃, h₄⟩ := speed_args h₀
  have hq := denQ_pos hK hL h₀
  have hp := args_mul hK hL hs.le
  have hv := speed_quad hs.le
  have e₁ : √(1 - 4 * s⁻¹) = speed s := by rw [speed, div_eq_mul_inv]
  have e₂ : √(1 + 2 * (K + L) * s⁻¹ + (K - L) ^ 2 * s⁻¹ ^ 2) = rootR K L s / s := by
    have : 1 + 2 * (K + L) * s⁻¹ + (K - L) ^ 2 * s⁻¹ ^ 2 = (rootR K L s / s) ^ 2 := by
      rw [div_pow, rootR_sq hK hL h₀]; field_simp
    rw [this, sqrt_sq (div_nonneg (rootR_pos hK hL h₀).le h₀.le)]
  have e₃ : 1 + (2 * (K + L) + K * L) * s⁻¹ + (K - L) ^ 2 * s⁻¹ ^ 2 = denQ K L s / s ^ 2 := by
    rw [denQ_eq hK hL h₀]; field_simp; ring
  have e₄ : 1 + (K + L) * s⁻¹ = sumN K L s / s := by rw [sumN]; field_simp; ring
  rw [balance, logL_eq hK hL h₀, pair, far, e₁, e₂, e₃, e₄, one_mul]
  rw [← log_div h₁.ne' h₂.ne', ← log_div h₃.ne' h₄.ne', ← log_div (by positivity) (by positivity)]
  congr 1
  have a₂ : sumN K L s - speed s * rootR K L s =
      4 * denQ K L s / s / (sumN K L s + speed s * rootR K L s) := by
    rw [← hp]; field_simp
  have a₄ : 1 - speed s = 4 / s / (1 + speed s) := by
    rw [← hv]; field_simp; ring
  rw [a₂, a₄]
  field_simp

theorem balance_limit (hK : 0 < K) (hL : 0 < L) : Tendsto (balance K L) atTop (𝓝 0) := by
  have hc : ContinuousAt (far K L) 0 := by
    unfold far
    refine ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) ?_ <;> norm_num
  have h₀ : far K L 0 = 0 := by unfold far; norm_num
  have h := hc.tendsto.comp tendsto_inv_atTop_zero
  rw [h₀] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 4] with s hs using (balance_far hK hL hs).symm

/-! ### Integrability -/

theorem weight : IntegrableOn (fun s => 1 / (s * rootW s)) (Ioi 4) := by
  have h := primitive (g := speed) (g' := fun s => 2 / (s * rootW s)) (speed_cont (by norm_num))
    (fun s hs => speed_deriv hs) (fun s hs => ?_) speed_limit
  · exact (h.1.const_mul (1 / 2)).congr (.of_forall fun s => by simp only; ring)
  · have h₀ : 0 < s := by linarith [mem_Ioi.mp hs]
    have := rootW_pos hs
    positivity

/-- A function of size `1 / s` divided by `w` is integrable. -/
theorem dominated {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f) (hb : ∀ s, 4 < s → |f s| ≤ C / s) :
    IntegrableOn (fun s => f s / rootW s) (Ioi 4) := by
  refine Integrable.mono' (weight.const_mul C) ?_ ?_
  · unfold rootW
    exact (hm.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h₀ : 0 < s := by linarith [mem_Ioi.mp hs]
    have hw := rootW_pos hs
    rw [norm_eq_abs, abs_div, abs_of_pos hw]
    calc |f s| / rootW s ≤ C / s / rootW s := div_le_div_of_nonneg_right (hb s hs) hw.le
      _ = C * (1 / (s * rootW s)) := by field_simp

theorem sumN_meas : Measurable (sumN K L) := by unfold sumN; fun_prop
theorem rootR_meas : Measurable (rootR K L) := by unfold rootR sumN; fun_prop
theorem denQ_meas : Measurable (denQ K L) := by unfold denQ rootR sumN; fun_prop

theorem denQ_ge (hK : 0 < K) (hL : 0 < L) (hs : 0 < s) : s ^ 2 ≤ denQ K L s := by
  have h := pow_le_pow_left₀ hs.le (rootR_ge hK hL hs) 2
  have : 0 < s * K * L := by positivity
  rw [denQ]; linarith

/-- The integrand of `E` is integrable. -/
theorem funE_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => 1 / (rootR K L s * rootW s)) (Ioi 4) := by
  refine (dominated (f := fun s => 1 / rootR K L s) (C := 1) (measurable_const.div rootR_meas)
    fun s hs => ?_).congr (.of_forall fun s => by simp only [div_div])
  have h₀ : 0 < s := by linarith
  rw [abs_of_pos (one_div_pos.mpr (rootR_pos hK hL h₀))]
  exact one_div_le_one_div_of_le h₀ (rootR_ge hK hL h₀)

/-- The integrand of `Q` is integrable. -/
theorem funQ_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => s / (rootR K L s * rootW s * denQ K L s)) (Ioi 4) := by
  refine (dominated (f := fun s => s / (rootR K L s * denQ K L s)) (C := 1)
    (measurable_id.div (rootR_meas.mul denQ_meas)) fun s hs => ?_).congr
      (.of_forall fun s => by simp only [div_div]; congr 1; ring)
  have h₀ : 0 < s := by linarith
  have hr := rootR_pos hK hL h₀
  have hq := denQ_pos hK hL h₀
  rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) h₀, one_mul]
  have h₁ := mul_le_mul (rootR_ge hK hL h₀) (denQ_ge hK hL h₀) (by positivity) hr.le
  nlinarith [mul_pos (sq_pos_of_pos h₀) (show 0 < s - 1 by linarith)]

/-- The integrand `1 / (r w q)` is integrable. -/
theorem cube_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => 1 / (rootR K L s * rootW s * denQ K L s)) (Ioi 4) := by
  refine (dominated (f := fun s => 1 / (rootR K L s * denQ K L s)) (C := 1)
    (measurable_const.div (rootR_meas.mul denQ_meas)) fun s hs => ?_).congr
      (.of_forall fun s => by simp only [div_div]; congr 1; ring)
  have h₀ : 0 < s := by linarith
  have hr := rootR_pos hK hL h₀
  have hq := denQ_pos hK hL h₀
  rw [abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le h₀ ?_
  have h₁ := mul_le_mul (rootR_ge hK hL h₀) (denQ_ge hK hL h₀) (by positivity) hr.le
  have h₂ : 1 ≤ s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₂ h₀.le]

/-- The integrand of `N` is integrable. -/
theorem funN_int (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => (sumN K L s / rootR K L s - 1) / rootW s) (Ioi 4) := by
  refine dominated (C := 2 * K * L) ((sumN_meas.div rootR_meas).sub_const 1) fun s hs => ?_
  have h₀ : 0 < s := by linarith
  have hr := rootR_pos hK hL h₀
  have hl := rootR_lt hK hL h₀
  have hg := rootR_ge hK hL h₀
  have e : sumN K L s / rootR K L s - 1 = (sumN K L s - rootR K L s) / rootR K L s := by
    field_simp
  have e₁ : (sumN K L s - rootR K L s) * (sumN K L s + rootR K L s) = 4 * K * L := by
    have : (sumN K L s - rootR K L s) * (sumN K L s + rootR K L s) =
      sumN K L s ^ 2 - rootR K L s ^ 2 := by ring
    rw [this, rootR_sq hK hL h₀, sumN]; ring
  have hd : 0 < sumN K L s - rootR K L s := by linarith
  rw [e, abs_of_pos (by positivity)]
  have h₁ : (sumN K L s - rootR K L s) / rootR K L s ≤ sumN K L s - rootR K L s :=
    div_le_self hd.le (by linarith)
  refine h₁.trans ((le_div_iff₀ h₀).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left (show 2 * s ≤ sumN K L s + rootR K L s by linarith) hd.le]

/-! ### The relation -/

/-- The integrand of `N` in terms of the other integrands and the derivative of the primitive. -/
theorem split (hK : 0 < K) (hL : 0 < L) (hs : 4 < s) :
    (sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
        (denQ K L s * rootR K L s * rootW s) - 1 / rootW s =
      (sumN K L s / rootR K L s - 1) / rootW s - K * L *
        (-(1 / (rootR K L s * rootW s)) +
          (K - L) ^ 2 * (1 / (rootR K L s * rootW s * denQ K L s)) +
          (3 * (K + L) + K * L + 8) * (s / (rootR K L s * rootW s * denQ K L s))) := by
  have h₀ : 0 < s := by linarith
  have hr := (rootR_pos hK hL h₀).ne'
  have hw := (rootW_pos hs).ne'
  have hq := (denQ_pos hK hL h₀).ne'
  have ew : rootW s ^ 2 = s * (s - 4) := sq_sqrt (mul_nonneg h₀.le (by linarith))
  have eq := denQ_eq hK hL h₀
  have er : rootR K L s ^ 2 = denQ K L s - s * K * L := by rw [denQ]; ring
  rw [ew, er]
  field_simp
  rw [eq, sumN]
  ring

/-- **The derivative of the logarithm integrates to zero.** -/
theorem integral_balance (hK : 0 < K) (hL : 0 < L) :
    IntegrableOn (fun s => (sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
        (denQ K L s * rootR K L s * rootW s) - 1 / rootW s) (Ioi 4) ∧
      ∫ s in Ioi (4 : ℝ), ((sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
        (denQ K L s * rootR K L s * rootW s) - 1 / rootW s) = 0 := by
  have hi : IntegrableOn (fun s => (sumN K L s * rootR K L s ^ 2 + 2 * K * L * rootW s ^ 2) /
      (denQ K L s * rootR K L s * rootW s) - 1 / rootW s) (Ioi 4) := by
    refine IntegrableOn.congr_fun ((funN_int hK hL).sub ((((funE_int hK hL).neg.add
      ((cube_int hK hL).const_mul ((K - L) ^ 2))).add
        ((funQ_int hK hL).const_mul (3 * (K + L) + K * L + 8))).const_mul (K * L)))
          (fun s hs => (split hK hL hs).symm) measurableSet_Ioi
  refine ⟨hi, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (balance_cont hK hL).continuousWithinAt
    (fun s hs => (logL_deriv hK hL hs).fun_sub (half_deriv hs)) hi (balance_limit hK hL)
  rw [balance_four hK hL, sub_zero] at h
  exact h

/-- **`N` in terms of `E`, `Q` and the integral of `1 / (r w q)`.** -/
theorem funN_eq (hK : 0 < K) (hL : 0 < L) : funN K L = K * L * (-funE K L +
    (K - L) ^ 2 * (∫ s in Ioi (4 : ℝ), 1 / (rootR K L s * rootW s * denQ K L s)) +
      (3 * (K + L) + K * L + 8) * funQ K L) := by
  have iE : IntegrableOn (fun s => -(1 / (rootR K L s * rootW s))) (Ioi 4) := (funE_int hK hL).neg
  have iC := (cube_int hK hL).const_mul ((K - L) ^ 2)
  have iQ := (funQ_int hK hL).const_mul (3 * (K + L) + K * L + 8)
  have i₂ : IntegrableOn (fun s => -(1 / (rootR K L s * rootW s)) +
      (K - L) ^ 2 * (1 / (rootR K L s * rootW s * denQ K L s))) (Ioi 4) := iE.add iC
  have i₃ : IntegrableOn (fun s => K * L * (-(1 / (rootR K L s * rootW s)) +
      (K - L) ^ 2 * (1 / (rootR K L s * rootW s * denQ K L s)) +
      (3 * (K + L) + K * L + 8) * (s / (rootR K L s * rootW s * denQ K L s)))) (Ioi 4) :=
    (i₂.add iQ).const_mul _
  have h := (integral_balance hK hL).2
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => split hK hL hs,
    integral_sub (funN_int hK hL) i₃, integral_const_mul, integral_add i₂ iQ, integral_add iE iC,
    integral_neg, integral_const_mul, integral_const_mul] at h
  exact sub_eq_zero.mp h

end Elem
end QED.FourLoop.DressedLoop.Num
end
