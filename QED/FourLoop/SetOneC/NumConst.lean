module

public import QED.FourLoop.SetOneC.NumElem
public import QED.Frozen.ThreeLoop.PiHatTwo
public import QED.Polylog.Basic
import QED.Chain.VPChainPiHat
import QED.Polylog.HPLValues
import QED.TwoLoop.UnitX
import QED.TwoLoop.UnitC
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: the constants

The integrals over the photon momentum `L` which do not depend on `K`. The substitution
`L = (1 - t)² / t` with `0 < t < 1` turns `J (L)` into `-2 t log t / (1 - t²)`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num
namespace Const
open QED.TwoLoop.Units QED.Polylog QED.Polylog.HPL Elem
variable {t : ℝ}

/-- The substitution `L = (1 - t)² / t`. -/
noncomputable def curve (t : ℝ) : ℝ := (1 - t) ^ 2 / t

theorem curve_pos (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < curve t :=
  div_pos (pow_pos (sub_pos.mpr ht.2) 2) ht.1

theorem curve_deriv (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt curve (-((1 - t ^ 2) / t ^ 2)) t := by
  have h₀ := ht.1.ne'
  refine ((((hasDerivAt_id' t).const_sub 1).fun_pow 2).fun_div (hasDerivAt_id' t)
    h₀).congr_deriv ?_
  field_simp
  norm_num
  ring

theorem curve_inj : InjOn curve (Ioo 0 1) := by
  intro a ha b hb h
  have h₁ := ha.1.ne'
  have h₂ := hb.1.ne'
  have h₃ : (1 - a) ^ 2 * b = (1 - b) ^ 2 * a := (div_eq_div_iff h₁ h₂).mp h
  have h₄ : (a - b) * (1 - a * b) = 0 := by linear_combination -h₃
  have h₅ : 1 - a * b ≠ 0 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) hb.1, hb.2]
  linarith [(mul_eq_zero.mp h₄).resolve_right h₅]

theorem curve_image : curve '' Ioo 0 1 = Ioi 0 := by
  ext L
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact curve_pos ht
  · intro hL
    have h₀ : 0 < L := hL
    have h₁ := root_gt h₀
    have h₂ := root_sq h₀
    generalize root L = y at *
    have h₃ : 0 < y + 1 := by linarith
    refine ⟨(y - 1) / (y + 1), ⟨div_pos (by linarith) h₃, (div_lt_one h₃).mpr (by linarith)⟩, ?_⟩
    have h₄ : y - 1 ≠ 0 := by linarith
    have h₅ : L * (y ^ 2 - 1) = 4 := by rw [h₂]; field_simp; ring
    have h₆ : L = 4 / ((y - 1) * (y + 1)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination h₅
    rw [curve, h₆]
    field_simp
    ring

/-- The substitution in an integral over `L`. -/
theorem subst {f g : ℝ → ℝ} {v : ℝ}
    (hg : IntervalIntegrable g volume 0 1 ∧ ∫ t in (0 : ℝ)..1, g t = v)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t ^ 2) / t ^ 2 * f (curve t) = g t) :
    IntegrableOn f (Ioi 0) ∧ ∫ L in Ioi (0 : ℝ), f L = v := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt curve (-((1 - t ^ 2) / t ^ 2)) (Ioo 0 1) t :=
    fun t ht => (curve_deriv ht).hasDerivWithinAt
  have e : EqOn (fun t => |-((1 - t ^ 2) / t ^ 2)| • f (curve t)) g (Ioo 0 1) := fun t ht => by
    have h₁ : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h₂ := ht.1
    simp only [abs_neg, smul_eq_mul]
    rw [abs_of_pos (by positivity), h t ht]
  rw [← curve_image]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd curve_inj]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg.1).congr_fun
      e.symm measurableSet_Ioo
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd curve_inj,
      setIntegral_congr_fun measurableSet_Ioo e, ← hg.2,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

theorem root_curve (ht : t ∈ Ioo (0 : ℝ) 1) : root (curve t) = (1 + t) / (1 - t) := by
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have h₂ := ht.1
  have e : 1 + 4 / curve t = ((1 + t) / (1 - t)) ^ 2 := by
    rw [curve]; field_simp; ring
  rw [root, e, sqrt_sq (by positivity)]

theorem loopJ_curve (ht : t ∈ Ioo (0 : ℝ) 1) :
    loopJ (curve t) = -2 * t * log t / (1 - t ^ 2) := by
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  have h₂ := ht.1
  have h₃ : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have e₁ : (1 + t) / (1 - t) + 1 = 2 / (1 - t) := by field_simp; ring
  have e₂ : (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) := by field_simp; ring
  rw [loopJ_eq (curve_pos ht), root_curve ht, e₁, e₂, log_div two_ne_zero h₁.ne',
    log_div (by positivity) h₁.ne', log_mul two_ne_zero h₂.ne', h₃, curve]
  field_simp
  ring

theorem near_one {f : ℝ → ℝ} (h : ContinuousAt f 1) : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem near_zero {f : ℝ → ℝ} (h : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

/-- **The integral of `1 / (L + 4)²`.** -/
theorem integral_inv_sq : IntegrableOn (fun L : ℝ => 1 / (L + 4) ^ 2) (Ioi 0) ∧
    ∫ L in Ioi (0 : ℝ), 1 / (L + 4) ^ 2 = 1 / 4 := by
  have hd : ∀ L ∈ Ici (0 : ℝ), HasDerivAt (fun L : ℝ => -(L + 4)⁻¹) (1 / (L + 4) ^ 2) L := by
    intro L hL
    have h : L + 4 ≠ 0 := by linarith [mem_Ici.mp hL]
    refine (((hasDerivAt_id' L).add_const 4).fun_inv h).fun_neg.congr_deriv ?_
    ring
  have hl : Tendsto (fun L : ℝ => -(L + 4)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_id)).neg
  have hp : ∀ L ∈ Ioi (0 : ℝ), 0 ≤ 1 / (L + 4) ^ 2 := fun L _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  norm_num

/-- **The integral of `J / (L + 4)`.** -/
theorem integral_loopJ_div : IntegrableOn (fun L => loopJ L / (L + 4)) (Ioi 0) ∧
    ∫ L in Ioi (0 : ℝ), loopJ L / (L + 4) = 2 * log 2 := by
  have hc : Continuous fun t : ℝ => t * log t := continuous_mul_log
  have h := intervalIntegrable_and_integral_eq_of_nonneg (A := 0) (B := 2 * log 2)
    (F := fun t => 2 * log (1 + t) - 2 * (t * log t) / (1 + t))
    (f := fun t => -2 * log t / (1 + t) ^ 2) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · rw [sub_zero] at h
    refine subst h fun t ht => ?_
    have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
    have h₂ := ht.1.ne'
    have h₃ : 1 + t ≠ 0 := by linarith [ht.1]
    have h₄ : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    have h₅ : curve t + 4 = (1 + t) ^ 2 / t := by rw [curve]; field_simp; ring
    rw [loopJ_curve ht, h₅, h₄]
    field_simp
  · have h₂ := ht.1.ne'
    have h₃ : 1 + t ≠ 0 := by linarith [ht.1]
    have a := (hasDerivAt_id' t).const_add 1
    refine (((a.log h₃).const_mul 2).fun_sub ((((hasDerivAt_id' t).fun_mul
      (hasDerivAt_log h₂)).const_mul 2).fun_div a h₃)).congr_deriv ?_
    field_simp
    ring
  · have := log_nonpos ht.1.le ht.2.le
    exact div_nonneg (by linarith) (sq_nonneg _)
  · have := near_zero (f := fun t => 2 * log (1 + t) - 2 * (t * log t) / (1 + t)) (by
      refine ((ContinuousAt.log (by fun_prop) (by norm_num)).const_mul 2).sub
        ((hc.continuousAt.const_mul 2).div (by fun_prop) (by norm_num)))
    simpa using this
  · have := near_one (f := fun t => 2 * log (1 + t) - 2 * (t * log t) / (1 + t)) (by
      refine ((ContinuousAt.log (by fun_prop) (by norm_num)).const_mul 2).sub
        ((hc.continuousAt.const_mul 2).div (by fun_prop) (by norm_num)))
    simpa [one_add_one_eq_two] using this

theorem log_sq_plus : IntervalIntegrable (fun t => log t ^ 2 / (1 + t)) volume 0 1 ∧
    ∫ t in (0 : ℝ)..1, log t ^ 2 / (1 + t) = 3 / 2 * zeta3 := by
  have t₀ : Tendsto (fun t => 2 * hpl [.negOne, .zero, .zero] t) (𝓝[>] 0) (𝓝 (2 * 0)) :=
    (tendsto_hpl_zero (w := [.negOne, .zero, .zero]) (by decide)).const_mul 2
  have t₁ : Tendsto (fun t => 2 * hpl [.negOne, .zero, .zero] t) (𝓝[<] 1)
      (𝓝 (2 * hpl [.negOne, .zero, .zero] 1)) :=
    (tendsto_hpl_one (by decide) [.zero, .zero]).const_mul 2
  have h := intervalIntegrable_and_integral_eq_of_nonneg
    (F := fun t => 2 * hpl [.negOne, .zero, .zero] t) (f := fun t => log t ^ 2 / (1 + t))
    (fun t ht => ?_) (fun t ht => ?_) t₀ t₁
  · rw [hpl_negOne_zero_zero_at_one] at h
    refine ⟨h.1, h.2.trans (by ring)⟩
  · refine ((hasDerivAt_hpl_cons .negOne [.zero, .zero] ht).const_mul 2).congr_deriv ?_
    rw [hpl_zero_zero]
    simp only [Letter.kernel]
    ring
  · exact div_nonneg (sq_nonneg _) (by linarith [ht.1])

/-- **The integral of `J²`.** -/
theorem integral_loopJ_sq : IntegrableOn (fun L => loopJ L ^ 2) (Ioi 0) ∧
    ∫ L in Ioi (0 : ℝ), loopJ L ^ 2 = 7 * zeta3 := by
  have h := unitIntegral_congr (g := fun t => 4 * log t ^ 2 / (1 - t ^ 2)) (b := 7 * zeta3)
    (unitIntegral_add (unitIntegral_const_mul intervalIntegrable_and_integral_log_sq_div_sub_one
      (-2)) (unitIntegral_const_mul log_sq_plus 2)) (fun t ht => ?_) (by ring)
  · refine subst h fun t ht => ?_
    have h₁ : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have h₂ := ht.1.ne'
    rw [loopJ_curve ht]
    field_simp
    ring
  · have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
    have h₁' : t - 1 ≠ 0 := by linarith [ht.2]
    have h₃ : 1 + t ≠ 0 := by linarith [ht.1]
    have h₄ : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [h₄]
    field_simp
    ring

/-! ### The integral with the vacuum polarization -/

/-- The one-loop vacuum polarization in terms of `J`. -/
theorem piHatTwo_eq {L : ℝ} (hL : 0 < L) : ThreeLoop.piHatTwo L =
    -5 / 9 + 4 / (3 * L) + (L - 2) * (L + 4) * loopJ L / (6 * L) := by
  obtain ⟨t, ht, rfl⟩ : L ∈ curve '' Ioo 0 1 := by rw [curve_image]; exact hL
  have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
  have h₂ := ht.1.ne'
  have h₃ : 1 + t ≠ 0 := by linarith [ht.1]
  have h₄ : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have h := QED.Chain.piHat_photonVar (x := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [sub_sub_cancel] at h
  rw [loopJ_curve ht]
  refine Eq.trans h ?_
  rw [QED.Chain.piHatX, sub_sub_cancel, h₄, curve]
  field_simp
  ring

/-- The function `C (L) = 1 + (2 - L) u` with `u = 2 / (L + √(L² + 4 L))`. -/
noncomputable def shellC (L : ℝ) : ℝ := 1 + (2 - L) * (2 / (L + √(L ^ 2 + 4 * L)))

theorem shellC_curve (ht : t ∈ Ioo (0 : ℝ) 1) :
    shellC (curve t) = 1 + (2 - curve t) * (t / (1 - t)) := by
  have h₁ : 0 < 1 - t := by linarith [ht.2]
  have h₂ := ht.1
  have e : curve t ^ 2 + 4 * curve t = ((1 - t) * (1 + t) / t) ^ 2 := by
    rw [curve]; field_simp; ring
  rw [shellC, e, sqrt_sq (by positivity)]
  have e₁ : curve t + (1 - t) * (1 + t) / t = 2 * (1 - t) / t := by rw [curve]; field_simp; ring
  rw [e₁]
  congr 2
  field_simp

/-- The second remainder of the logarithm at `1`, divided by the square. -/
noncomputable def restOne (t : ℝ) : ℝ := (log t - (t - 1)) / (t - 1) ^ 2

/-- The third remainder of the logarithm at `1`, divided by the cube. -/
noncomputable def restTwo (t : ℝ) : ℝ := (log t - (t - 1) + (t - 1) ^ 2 / 2) / (t - 1) ^ 3

theorem restOne_bound (ht : t ∈ Ioo (0 : ℝ) 1) : |restOne t + 1 / 2| ≤ (1 - t) / t := by
  have h₁ : 0 < 1 - t := by linarith [ht.2]
  have h := abs_log_sub_add_sum_range_le (x := 1 - t) (by rw [abs_of_pos h₁]; linarith [ht.1]) 2
  rw [abs_of_pos h₁, sub_sub_cancel] at h
  norm_num [Finset.sum_range_succ] at h
  have h₂ : t - 1 ≠ 0 := by linarith
  have e : restOne t + 1 / 2 = (1 - t + (1 - t) ^ 2 / 2 + log t) / (1 - t) ^ 2 := by
    rw [restOne]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < (1 - t) ^ 2), div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

theorem restOne_limit : Tendsto restOne (𝓝[<] 1) (𝓝 (-1 / 2)) := by
  have h₁ : Tendsto (fun t : ℝ => (1 - t) / t) (𝓝[<] 1) (𝓝 0) := by
    have := near_one (f := fun t : ℝ => (1 - t) / t)
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero)
    simpa using this
  have h₂ : Tendsto (fun t => restOne t + 1 / 2) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₁
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using restOne_bound ht
  have h₃ := h₂.sub_const (1 / 2)
  simpa [neg_div] using h₃

theorem restOne_integral : IntervalIntegrable restOne volume 0 1 ∧
    ∫ t in (0 : ℝ)..1, restOne t = -1 := by
  have hc : Continuous fun t : ℝ => t * log t := continuous_mul_log
  have h := intervalIntegrable_and_integral_eq_of_nonpos_Ioo zero_lt_one (A := 0) (B := -1)
    (F := fun t => -(t * log t) / (t - 1)) (f := restOne) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · simpa using h
  · have h₁ : t - 1 ≠ 0 := by linarith [ht.2]
    have h₂ := ht.1.ne'
    refine ((((hasDerivAt_id' t).fun_mul (hasDerivAt_log h₂)).fun_neg).fun_div
      ((hasDerivAt_id' t).sub_const 1) h₁).congr_deriv ?_
    rw [restOne]
    field_simp
    ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [log_le_sub_one_of_pos ht.1]) (sq_nonneg _)
  · have := near_zero (f := fun t => -(t * log t) / (t - 1))
      (hc.neg.continuousAt.div (by fun_prop) (by norm_num))
    simpa using this
  · have h₁ := near_one (f := fun t : ℝ => t - 1) (by fun_prop)
    have h₂ := near_one (f := fun t : ℝ => t) (by fun_prop)
    have h₃ := (h₂.mul ((h₁.mul restOne_limit).add_const 1)).neg
    rw [show -((1 : ℝ) * ((1 - 1) * (-1 / 2) + 1)) = -1 by norm_num] at h₃
    refine h₃.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have : t - 1 ≠ 0 := by linarith [ht.2]
    rw [restOne]
    field_simp
    ring

theorem restTwo_integral : IntervalIntegrable restTwo volume 0 1 ∧
    ∫ t in (0 : ℝ)..1, restTwo t = 3 / 4 := by
  have hc : Continuous fun t : ℝ => t * log t := continuous_mul_log
  have h := intervalIntegrable_and_integral_eq_of_nonneg_Ioo zero_lt_one (A := -1 / 2) (B := 1 / 4)
    (F := fun t => ((t - 2) * (t * log t) + (t - 1)) / (2 * (t - 1) ^ 2)) (f := restTwo)
    (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · refine ⟨h.1, h.2.trans (by norm_num)⟩
  · have h₁ : t - 1 ≠ 0 := by linarith [ht.2]
    have h₂ := ht.1.ne'
    have a := hasDerivAt_id' t
    refine ((((a.sub_const 2).fun_mul (a.fun_mul (hasDerivAt_log h₂))).fun_add
      (a.sub_const 1)).fun_div (((a.sub_const 1).fun_pow 2).const_mul 2)
        (by positivity)).congr_deriv ?_
    rw [restTwo]
    field_simp
    norm_num
    ring
  · have h₁ : 0 < 1 - t := by linarith [ht.2]
    have hs := hasSum_pow_div_log_of_abs_lt_one (x := 1 - t)
      (by rw [abs_of_pos h₁]; linarith [ht.1])
    have h₂ := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) hs
    rw [sub_sub_cancel] at h₂
    norm_num [Finset.sum_range_succ] at h₂
    have h₃ : log t - (t - 1) + (t - 1) ^ 2 / 2 ≤ 0 := by nlinarith
    have h₄ : (t - 1) ^ 3 ≤ 0 := by
      have : (t - 1) ^ 3 = -(1 - t) ^ 3 := by ring
      rw [this]; linarith [pow_pos h₁ 3]
    exact div_nonneg_of_nonpos h₃ h₄
  · have := near_zero (f := fun t => ((t - 2) * (t * log t) + (t - 1)) / (2 * (t - 1) ^ 2))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    norm_num at this
    simpa [neg_div] using this
  · have h₁ := near_one (f := fun t : ℝ => log t) (continuousAt_log one_ne_zero)
    have h₃ := (h₁.sub restOne_limit).const_mul (1 / 2)
    norm_num at h₃
    norm_num
    refine h₃.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have : t - 1 ≠ 0 := by linarith [ht.2]
    rw [restOne]
    field_simp
    ring

theorem poly_integral :
    IntervalIntegrable (fun t : ℝ => 5 * t / 9 - 22 / 9 - 16 / (3 * (t + 1))) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (5 * t / 9 - 22 / 9 - 16 / (3 * (t + 1))) =
        -13 / 6 - 16 / 3 * log 2 := by
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => 5 / 18 * t ^ 2 - 22 / 9 * t - 16 / 3 * log (t + 1))
      (5 * t / 9 - 22 / 9 - 16 / (3 * (t + 1))) t := fun t ht => by
    have h₃ : t + 1 ≠ 0 := by linarith [ht.1]
    have a := hasDerivAt_id' t
    refine ((((a.fun_pow 2).const_mul (5 / 18)).fun_sub (a.const_mul (22 / 9))).fun_sub
      (((a.add_const 1).log h₃).const_mul (16 / 3))).congr_deriv ?_
    field_simp
    norm_num
    ring
  have h := intervalIntegrable_and_integral_eq_of_nonpos_Ioo zero_lt_one
    (fun t ht => hF t (Ioo_subset_Icc_self ht)) (fun t ht => ?_)
    (near_zero (hF 0 (by norm_num)).continuousAt) (near_one (hF 1 (by norm_num)).continuousAt)
  · refine ⟨h.1, h.2.trans ?_⟩
    norm_num
  · have : 0 < 16 / (3 * (t + 1)) := by have := ht.1; positivity
    linarith [ht.2]

theorem log_integral :
    IntervalIntegrable (fun t : ℝ => (2 / 3 - t / 3) * log t) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (2 / 3 - t / 3) * log t = -7 / 12 := by
  have hc : Continuous fun t : ℝ => t * log t := continuous_mul_log
  have hF : Continuous fun t : ℝ => (2 / 3 - t / 6) * (t * log t) - 2 / 3 * t + t ^ 2 / 12 := by
    fun_prop
  have h := intervalIntegrable_and_integral_eq_of_nonpos_Ioo zero_lt_one
    (F := fun t : ℝ => (2 / 3 - t / 6) * (t * log t) - 2 / 3 * t + t ^ 2 / 12)
    (f := fun t : ℝ => (2 / 3 - t / 3) * log t) (fun t ht => ?_) (fun t ht => ?_)
    (near_zero hF.continuousAt) (near_one hF.continuousAt)
  · refine ⟨h.1, h.2.trans ?_⟩
    norm_num
  · have h₂ := ht.1.ne'
    have a := hasDerivAt_id' t
    refine (((((a.div_const 6).const_sub (2 / 3)).fun_mul
      (a.fun_mul (hasDerivAt_log h₂))).fun_sub (a.const_mul (2 / 3))).fun_add
        ((a.fun_pow 2).div_const 12)).congr_deriv ?_
    field_simp
    norm_num
    ring
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (log_nonpos ht.1.le ht.2.le)

/-- **The constant with the one-loop vacuum polarization.** -/
theorem integral_piHatTwo_shell :
    IntegrableOn (fun L => ThreeLoop.piHatTwo L * (shellC L - 3 / (L + 4))) (Ioi 0) ∧
      ∫ L in Ioi (0 : ℝ), ThreeLoop.piHatTwo L * (shellC L - 3 / (L + 4)) =
        2 / 3 * (π ^ 2 - 25 / 8 - 8 * log 2) := by
  have h := unitIntegral_add (unitIntegral_add (unitIntegral_add poly_integral log_integral)
    (unitIntegral_const_mul intervalIntegrable_and_integral_log_div_sub_one 4))
    (unitIntegral_add (unitIntegral_const_mul restOne_integral (-14 / 3))
      (unitIntegral_const_mul restTwo_integral (-16 / 3)))
  have e : -13 / 6 - 16 / 3 * log 2 + -7 / 12 + 4 * (π ^ 2 / 6) +
      (-14 / 3 * -1 + -16 / 3 * (3 / 4)) = 2 / 3 * (π ^ 2 - 25 / 8 - 8 * log 2) := by ring
  rw [e] at h
  refine subst h fun t ht => ?_
  have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
  have h₁' : t - 1 ≠ 0 := by linarith [ht.2]
  have h₂ := ht.1.ne'
  have h₃ : 1 + t ≠ 0 := by linarith [ht.1]
  have h₃' : t + 1 ≠ 0 := by linarith [ht.1]
  have h₄ : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have h₅ : curve t + 4 = (1 + t) ^ 2 / t := by rw [curve]; field_simp; ring
  have h₆ : ThreeLoop.piHatTwo (curve t) = QED.Chain.piHatX (1 - t) := by
    have h := QED.Chain.piHat_photonVar (x := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_sub_cancel] at h
    exact h
  rw [h₆, shellC_curve ht, h₅, QED.Chain.piHatX, sub_sub_cancel, h₄, curve, restOne, restTwo]
  have e₁ : t - 1 = -(1 - t) := by ring
  have e₂ : t + 1 = 1 + t := by ring
  rw [e₁, e₂]
  generalize log t = l
  field_simp
  ring

end Const
end QED.FourLoop.DressedLoop.Num
end
