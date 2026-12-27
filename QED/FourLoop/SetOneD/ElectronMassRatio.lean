/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassFlavour
import QED.FourLoop.SetOneD.ElectronPieceBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-loop mass term for the flavours of other masses

The two-loop counterterm `massTwo` is the one of the electron for every flavour, but what is
subtracted for a flavour of mass `M` has the exponentials `exp (-M ^ 2 t)`. The change from mass one
to mass `M` is again below an integrable majorant, because the function `massRatio` of the ratio of
the two photon parameters tends to `9 / 32` at zero and at infinity.

* `massRatio_inv`: `massRatio` has the same value at `r` and at `1 / r`;
* `massRatio_bound`: its distance to `9 / 32` is at most `5 √(min r (1 / r))`;
* `twoOn_bound`: a majorant of the remainder `massTwoRest` at mass one gives one at every mass
  `1 ≤ M`.
-/

@[expose] public section

open MeasureTheory Set Real QED.FourLoop.Nested

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The function of the ratio -/

theorem log_one_add_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x - x ^ 2 / 2 ≤ log (1 + x) ∧ log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 2 := by
  constructor
  · refine le_trans ?_ (le_log_one_add_of_nonneg h0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 3]
  · have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg h0 3
    have hy : 0 ≤ x - x ^ 2 / 2 + x ^ 3 / 2 := by nlinarith
    rw [log_le_iff_le_exp (by linarith)]
    refine le_trans ?_ (quadratic_le_exp_of_nonneg hy)
    have e : 1 + (x - x ^ 2 / 2 + x ^ 3 / 2) + (x - x ^ 2 / 2 + x ^ 3 / 2) ^ 2 / 2 =
        1 + x + x ^ 4 * (5 / 8 - x / 4 + x ^ 2 / 8) := by ring
    rw [e]
    have : 0 ≤ x ^ 4 * (5 / 8 - x / 4 + x ^ 2 / 8) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith

theorem massRatio_inv {r : ℝ} (hr : 0 < r) : massRatio r⁻¹ = massRatio r := by
  have h : log (1 + r⁻¹) = log (1 + r) - log r := by
    rw [← log_div (by positivity) hr.ne']
    congr 1
    field_simp
    ring
  rw [massRatio, massRatio, h, log_inv]
  field_simp
  ring

theorem ratio_small {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) : |massRatio r - 9 / 32| ≤ 5 * √r := by
  obtain ⟨a, b⟩ := log_one_add_bounds hr.le h1
  obtain ⟨e, he⟩ : ∃ e, log (1 + r) = r - r ^ 2 / 2 + r ^ 3 * e := by
    refine ⟨(log (1 + r) - (r - r ^ 2 / 2)) / r ^ 3, ?_⟩
    field_simp
    ring
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have e0 : 0 ≤ e := by
    by_contra! h
    nlinarith
  have e1 : e ≤ 1 / 2 := by
    by_contra! h
    nlinarith
  set x := √r with hx
  have hxp : 0 < x := sqrt_pos.mpr hr
  have hxr : r = x ^ 2 := (sq_sqrt hr.le).symm
  have hx1 : x ≤ 1 := sqrt_le_one.mpr h1
  have l0 : log r ≤ 0 := log_nonpos hr.le h1
  have l1 : -(2 * x) ≤ r * log r := by
    have h2 := log_le_sub_one_of_pos (inv_pos.mpr hxp)
    rw [log_inv] at h2
    have h3 : log r = 2 * log x := by
      rw [hxr, log_pow]
      norm_num
    have h4 : x ^ 2 * -log x ≤ x ^ 2 * x⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
    have h5 : x ^ 2 * x⁻¹ = x := by field_simp
    rw [h3, hxr]
    linarith
  have l2 : r * log r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le l0
  have hrx : r ≤ x := by rw [hxr]; nlinarith
  have key : massRatio r - 9 / 32 = -(11 * r / 16 + 1 / 8) * (r * log r) +
      r * (-(3 / 4) + r / 8 + 5 * r ^ 2 / 8 - 11 * r ^ 3 / 32 +
        e * (11 / 16 + r / 8 + r ^ 3 / 8 + 11 * r ^ 4 / 16)) := by
    rw [massRatio, he]
    field_simp
    ring
  have p2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le h1
  have p3 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le h1
  have p4 : r ^ 4 ≤ 1 := pow_le_one₀ hr.le h1
  have q2 : 0 ≤ r ^ 2 := by positivity
  have q4 : 0 ≤ r ^ 4 := by positivity
  set A := 11 / 16 + r / 8 + r ^ 3 / 8 + 11 * r ^ 4 / 16 with hA
  have A0 : 0 ≤ A := by positivity
  have A1 : A ≤ 2 := by linarith
  have u1 : e * A ≤ 1 := by nlinarith
  have u0 : 0 ≤ e * A := mul_nonneg e0 A0
  have v : |r * (-(3 / 4) + r / 8 + 5 * r ^ 2 / 8 - 11 * r ^ 3 / 32 + e * A)| ≤ 2 * x := by
    rw [abs_mul, abs_of_pos hr, mul_comm 2]
    exact mul_le_mul hrx (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hxp.le
  have w : |-(11 * r / 16 + 1 / 8) * (r * log r)| ≤ 2 * x := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by positivity), abs_of_nonpos l2]
    calc _ ≤ 1 * (2 * x) := mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
      _ = _ := one_mul _
  rw [key]
  exact (abs_add_le _ _).trans (by linarith)

/-- **The limits of `massRatio`** at zero and at infinity, with a rate. -/
theorem massRatio_bound {r : ℝ} (hr : 0 < r) : |massRatio r - 9 / 32| ≤ 5 * √(min r r⁻¹) := by
  rcases le_total r 1 with h | h
  · rw [min_eq_left (h.trans ((one_le_inv₀ hr).2 h))]
    exact ratio_small hr h
  · have h1 := inv_le_one_of_one_le₀ h
    rw [min_eq_right (h1.trans h), ← massRatio_inv hr]
    exact ratio_small (inv_pos.mpr hr) h1

theorem massRatio_measurable : Measurable massRatio := by
  unfold massRatio
  fun_prop

/-! ### The change of the mass -/

/-- **The remainder of the two-loop mass term for a flavour of mass `M`**, for positive photon
parameters, and zero otherwise. -/
def twoOn (M : ℝ) : ℝ × ℝ → ℝ := quadrant.indicator fun t =>
  (massTwo t.1 t.2 + massTwo t.2 t.1) / 2 -
    massRatio (t.1 / t.2) * exp (-(M ^ 2 * (t.1 + t.2))) / (t.1 * t.2) -
    (restOn M t.1 * (3 * exp (-(M ^ 2 * t.2)) / (4 * t.2)) +
      restOn M t.2 * (3 * exp (-(M ^ 2 * t.1)) / (4 * t.1))) / 2

/-- The difference of `twoOn M` and the remainder at mass one. -/
def twoShift (M a b : ℝ) : ℝ :=
  a⁻¹ * b⁻¹ * ((massRatio (a / b) - 9 / 32) * (expGap M a * exp (-b)) +
      (massRatio (a / b) - 9 / 32) * (expGap M b * exp (-a)) -
      (massRatio (a / b) - 9 / 16) * (expGap M a * expGap M b)) +
    3 / 8 * (massRest a * (b⁻¹ * expGap M b) + massRest b * (a⁻¹ * expGap M a))

variable {M a b : ℝ}

theorem twoOn_split (ha : 0 < a) (hb : 0 < b) :
    twoOn M (a, b) = massTwoRest a b + twoShift M a b := by
  have h : exp (-(M ^ 2 * (a + b))) = exp (-(M ^ 2 * a)) * exp (-(M ^ 2 * b)) := by
    rw [← exp_add]
    congr 1
    ring
  have h' : exp (-(a + b)) = exp (-a) * exp (-b) := by
    rw [← exp_add]
    congr 1
    ring
  rw [twoOn, indicator_of_mem (show (a, b) ∈ quadrant from ⟨ha, hb⟩)]
  simp only [restOn_split ha, restOn_split hb, massTwoRest, massTwoPole, twoShift, massLead, h, h',
    expGap]
  field_simp
  ring

theorem twoOn_one (ha : 0 < a) (hb : 0 < b) : twoOn 1 (a, b) = massTwoRest a b := by
  rw [twoOn_split ha hb]
  simp [twoShift, expGap]

theorem gap_mixed (ha : 0 < a) (hb : 0 < b) :
    √(min (a / b) (a / b)⁻¹) * (min a a⁻¹ * exp (-b)) ≤ √(min a a⁻¹) * √(min b b⁻¹) := by
  have self {x : ℝ} (hx : 0 < x) : min x x⁻¹ ≤ √(min x x⁻¹) :=
    le_sqrt_of_sq_le (by nlinarith [min_inv_pos hx, min_inv_le_one hx])
  have hr : 0 < a / b := div_pos ha hb
  have e1 : exp (-b) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have m0 := min_inv_pos ha
  rcases le_total 1 b with h | h
  · have h1 : √(min (a / b) (a / b)⁻¹) ≤ 1 := sqrt_le_one.mpr (min_inv_le_one hr)
    have h2 : exp (-b) ≤ √(min b b⁻¹) := by
      refine le_trans ?_ (self hb)
      rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h)]
      exact exp_neg_le_inv hb
    calc _ ≤ 1 * (√(min a a⁻¹) * √(min b b⁻¹)) :=
          mul_le_mul h1 (mul_le_mul (self ha) h2 (exp_pos _).le (sqrt_nonneg _)) (by positivity)
            zero_le_one
      _ = _ := one_mul _
  · have h1 : √(min (a / b) (a / b)⁻¹) * √(min a a⁻¹) ≤ √(min b b⁻¹) := by
      rw [← sqrt_mul (min_inv_pos hr).le]
      refine sqrt_le_sqrt ?_
      rw [min_eq_left (h.trans ((one_le_inv₀ hb).2 h))]
      calc _ ≤ (a / b)⁻¹ * a :=
            mul_le_mul (min_le_right _ _) (min_le_left _ _) m0.le (by positivity)
        _ = b := by field_simp
    have h2 : min a a⁻¹ * exp (-b) ≤ √(min a a⁻¹) * √(min a a⁻¹) := by
      rw [mul_self_sqrt m0.le]
      exact mul_le_of_le_one_right m0.le e1
    calc _ ≤ √(min (a / b) (a / b)⁻¹) * (√(min a a⁻¹) * √(min a a⁻¹)) := by gcongr
      _ = √(min a a⁻¹) * (√(min (a / b) (a / b)⁻¹) * √(min a a⁻¹)) := by ring
      _ ≤ _ := by gcongr

theorem half_eq (x : ℝ) : logMajor (1 / 2) x = x⁻¹ * √(min x x⁻¹) := by
  rw [logMajor, sqrt_eq_rpow]

theorem mixed_bound (hM : 1 ≤ M) (ha : 0 < a) (hb : 0 < b) {H : ℝ}
    (hH : |H| ≤ 5 * √(min (a / b) (a / b)⁻¹)) :
    |a⁻¹ * b⁻¹ * (H * (expGap M a * exp (-b)))| ≤
      5 * M ^ 2 * (logMajor (1 / 2) a * logMajor (1 / 2) b) := by
  have g0 := expGap_nonneg hM ha
  have g1 := expGap_le hM ha
  have hi : 0 < a⁻¹ * b⁻¹ := by positivity
  rw [abs_mul, abs_of_pos hi, abs_mul, abs_of_nonneg (mul_nonneg g0 (exp_pos _).le), half_eq,
    half_eq]
  calc _ ≤ a⁻¹ * b⁻¹ * (5 * √(min (a / b) (a / b)⁻¹) * (M ^ 2 * min a a⁻¹ * exp (-b))) := by
        gcongr
    _ = 5 * M ^ 2 * (a⁻¹ * b⁻¹) * (√(min (a / b) (a / b)⁻¹) * (min a a⁻¹ * exp (-b))) := by ring
    _ ≤ 5 * M ^ 2 * (a⁻¹ * b⁻¹) * (√(min a a⁻¹) * √(min b b⁻¹)) :=
        mul_le_mul_of_nonneg_left (gap_mixed ha hb) (by positivity)
    _ = _ := by ring

/-- **The change from mass one to mass `M` has an integrable majorant.** -/
theorem twoShift_bound (hM : 1 ≤ M) (ha : 0 < a) (hb : 0 < b) :
    |twoShift M a b| ≤ 19 * M ^ 4 * (logMajor (1 / 2) a * logMajor (1 / 2) b) := by
  have hr : 0 < a / b := div_pos ha hb
  have h1 := massRatio_bound hr
  have h2 : |massRatio (a / b) - 9 / 32| ≤ 5 * √(min (b / a) (b / a)⁻¹) := by
    rwa [min_comm, inv_div, ← inv_div a b]
  have h3 : |massRatio (a / b) - 9 / 16| ≤ 6 := by
    have h4 : √(min (a / b) (a / b)⁻¹) ≤ 1 := sqrt_le_one.mpr (min_inv_le_one hr)
    obtain ⟨h5, h6⟩ := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have A := mixed_bound hM ha hb h1
  have B := mixed_bound hM hb ha h2
  have gap {x : ℝ} (hx : 0 < x) :
      0 ≤ x⁻¹ * expGap M x ∧ x⁻¹ * expGap M x ≤ M ^ 2 * logMajor (1 / 2) x := by
    have h7 := inv_pos.mpr hx
    refine ⟨mul_nonneg h7.le (expGap_nonneg hM hx), ?_⟩
    calc _ ≤ x⁻¹ * (M ^ 2 * min x x⁻¹) := mul_le_mul_of_nonneg_left (expGap_le hM hx) h7.le
      _ = M ^ 2 * (x⁻¹ * min x x⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_logMajor (by norm_num) hx) (sq_nonneg M)
  obtain ⟨a0, a1⟩ := gap ha
  obtain ⟨b0, b1⟩ := gap hb
  set P := logMajor (1 / 2) a with hP
  set Q := logMajor (1 / 2) b with hQ
  have P0 : 0 ≤ P := logMajor_nonneg ha
  have Q0 : 0 ≤ Q := logMajor_nonneg hb
  have C : |(massRatio (a / b) - 9 / 16) * ((a⁻¹ * expGap M a) * (b⁻¹ * expGap M b))| ≤
      6 * ((M ^ 2 * P) * (M ^ 2 * Q)) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg a0 b0)]
    exact mul_le_mul h3 (mul_le_mul a1 b1 b0 (by positivity)) (by positivity) (by norm_num)
  have D : |massRest a * (b⁻¹ * expGap M b)| ≤ 4 * P * (M ^ 2 * Q) := by
    rw [abs_mul, abs_of_nonneg b0]
    exact mul_le_mul (massRest_bound ha) b1 b0 (by positivity)
  have E : |massRest b * (a⁻¹ * expGap M a)| ≤ 4 * Q * (M ^ 2 * P) := by
    rw [abs_mul, abs_of_nonneg a0]
    exact mul_le_mul (massRest_bound hb) a1 a0 (by positivity)
  have e : twoShift M a b = a⁻¹ * b⁻¹ * ((massRatio (a / b) - 9 / 32) * (expGap M a * exp (-b))) +
      b⁻¹ * a⁻¹ * ((massRatio (a / b) - 9 / 32) * (expGap M b * exp (-a))) -
      (massRatio (a / b) - 9 / 16) * ((a⁻¹ * expGap M a) * (b⁻¹ * expGap M b)) +
      3 / 8 * (massRest a * (b⁻¹ * expGap M b)) + 3 / 8 * (massRest b * (a⁻¹ * expGap M a)) := by
    rw [twoShift]
    ring
  have hM2 : M ^ 2 * (P * Q) ≤ M ^ 4 * (P * Q) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) (by positivity)
  rw [abs_le] at A B C D E
  rw [e, abs_le]
  constructor <;> nlinarith [A.1, A.2, B.1, B.2, C.1, C.2, D.1, D.2, E.1, E.2]

/-- **From mass one to all masses `1 ≤ M`**: a majorant of the remainder at mass one gives one at
mass `M`. -/
theorem twoOn_bound {δ K : ℝ} (hδ : δ ≤ 1 / 2) (hM : 1 ≤ M)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → |massTwoRest a b| ≤ K * logMajor δ a * logMajor δ b)
    (ha : 0 < a) (hb : 0 < b) :
    |twoOn M (a, b)| ≤ (K + 19 * M ^ 4) * (logMajor δ a * logMajor δ b) := by
  have h1 : logMajor (1 / 2) a * logMajor (1 / 2) b ≤ logMajor δ a * logMajor δ b :=
    mul_le_mul (logMajor_mono hδ ha) (logMajor_mono hδ hb) (logMajor_nonneg hb)
      (logMajor_nonneg ha)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 19 * M ^ 4)
  rw [twoOn_split ha hb]
  refine (abs_add_le _ _).trans ?_
  linarith [h a b ha hb, twoShift_bound hM ha hb]

/-! ### Measurability -/

theorem quadrant_measurable : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

/-- If the remainder at mass one is measurable, so is the one at mass `M`. -/
theorem twoOn_measurable (h : Measurable (quadrant.indicator fun t => massTwoRest t.1 t.2))
    (M : ℝ) : Measurable (twoOn M) := by
  have h1 := restOn_measurable 1
  have h2 := massRatio_measurable
  have h3 : Measurable (quadrant.indicator fun t : ℝ × ℝ =>
      t.1⁻¹ * t.2⁻¹ * ((massRatio (t.1 / t.2) - 9 / 32) * (expGap M t.1 * exp (-t.2)) +
        (massRatio (t.1 / t.2) - 9 / 32) * (expGap M t.2 * exp (-t.1)) -
        (massRatio (t.1 / t.2) - 9 / 16) * (expGap M t.1 * expGap M t.2)) +
      3 / 8 * (restOn 1 t.1 * (t.2⁻¹ * expGap M t.2) +
        restOn 1 t.2 * (t.1⁻¹ * expGap M t.1))) := by
    refine Measurable.indicator ?_ quadrant_measurable
    unfold expGap
    fun_prop
  convert h.add h3 using 1
  funext t
  by_cases ht : t ∈ quadrant
  · rw [Pi.add_apply, indicator_of_mem ht, indicator_of_mem ht, restOn_one ht.1, restOn_one ht.2]
    exact twoOn_split ht.1 ht.2
  · rw [Pi.add_apply, indicator_of_notMem ht, indicator_of_notMem ht, twoOn,
      indicator_of_notMem ht, add_zero]

end

end QED.FourLoop.QuenchedLoop.Electron

end
