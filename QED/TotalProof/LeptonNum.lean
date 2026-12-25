/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
import QED.TotalProof.LeptonInt
public import QED.TotalProof.LeptonNumBase
public import QED.TotalProof.LeptonNumKernel
import QED.TotalProof.LeptonNumLog
import QED.TotalProof.LeptonNumRho
import QED.Polylog.LiCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vacuum-polarization terms of a heavy lepton: asymptotics and numerical bounds

For `0 < y ≤ 1/10`, `a2SixVac y = y² (-(23/135) log (1/y) - 2π²/45 + 10117/24300)` up to an explicit
error of order `y³` (`abs_a2SixVac_sub_le`). At the mass ratios of the muon and the tau this gives
`a2SixVac_muon` and `a2SixVac_tau`; `a3Six_muon_tau` bounds the term with both leptons.
-/

public section

open Real MeasureTheory Set Filter Topology QED.ThreeLoop

namespace QED.TotalProof.VPNum

/-! ### The kernel part -/

theorem integral_sqrt_weight {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun s : ℝ => r * (√s)⁻¹ / (8 * s + r ^ 2)) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, r * (√s)⁻¹ / (8 * s + r ^ 2) ≤ 3 / 2 := by
  have h8 : 0 < √(8 : ℝ) := by positivity
  have h8s : √(8 : ℝ) ^ 2 = 8 := sq_sqrt (by norm_num)
  have hF : Continuous fun s : ℝ => 2 / √8 * arctan (√8 / r * √s) := by fun_prop
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => 2 / √8 * arctan (√8 / r * √s))
      (r * (√s)⁻¹ / (8 * s + r ^ 2)) s := by
    intro s hs
    have hs0 := hs.1
    have hq : 0 < √s := sqrt_pos.2 hs0
    have hq2 : √s ^ 2 = s := sq_sqrt hs0.le
    have h := (((hasDerivAt_sqrt hs0.ne').const_mul (√8 / r)).arctan).const_mul (2 / √8)
    refine h.congr_deriv ?_
    have e : 1 + (√8 / r * √s) ^ 2 = (8 * s + r ^ 2) / r ^ 2 := by
      rw [mul_pow, div_pow, h8s, hq2]; field_simp; ring
    rw [e]
    field_simp
  have hn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ r * (√s)⁻¹ / (8 * s + r ^ 2) := by
    intro s hs
    have := hs.1
    positivity
  obtain ⟨hi, hv⟩ := QED.Polylog.intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one hd hn
    ((hF.tendsto 0).mono_left nhdsWithin_le_nhds) ((hF.tendsto 1).mono_left nhdsWithin_le_nhds)
  refine ⟨hi, hv.trans_le ?_⟩
  simp only [sqrt_one, mul_one, sqrt_zero, mul_zero, arctan_zero, sub_zero]
  have h1 := (arctan_lt_pi_div_two (√8 / r)).le
  have h2 : (2.8 : ℝ) ≤ √8 := le_sqrt_of_sq_le (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ h8]
  nlinarith [pi_lt_d2]

/-- `(1 - log s)/(8s + r²)` against integrable functions with small integrals. -/
theorem one_sub_log_div_le {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - log s) / (8 * s + r ^ 2) ≤
      (1 - log (r ^ 2)) / 8 * (s + r ^ 2 / 8)⁻¹ + 2 * (r * (√s)⁻¹ / (8 * s + r ^ 2)) := by
  have h0 := hs.1
  have hq : 0 < √s := sqrt_pos.2 h0
  have h1 : log (r ^ 2) - log s ≤ 2 * (r * (√s)⁻¹) := by
    have h := log_le_sub_one_of_pos (show 0 < r * (√s)⁻¹ by positivity)
    rw [log_mul hr.ne' (by positivity), log_inv, log_sqrt h0.le] at h
    rw [log_pow]
    push_cast
    linarith
  have hD : 0 < 8 * s + r ^ 2 := by positivity
  have e : (1 - log (r ^ 2)) / 8 * (s + r ^ 2 / 8)⁻¹ = (1 - log (r ^ 2)) / (8 * s + r ^ 2) := by
    rw [show s + r ^ 2 / 8 = (8 * s + r ^ 2) / 8 by ring, inv_div]
    field_simp
  rw [e, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hD.le

/-- The kernel term against its main part, pointwise. -/
theorem abs_kernel_sub_le {y s : ℝ} (hy : 0 < y) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |kappaFour (1 - s) * piHatTwo (phU (y ^ 2) s) -
        (-(23 / 18) * piHatTwo (phU (y ^ 2) s) + y ^ 2 / 15 * kernM s)| ≤
      7 / 5 * y ^ 4 * ((1 - log (y ^ 2)) / 8 * (s + y ^ 2 / 8)⁻¹ +
        2 * (y * (√s)⁻¹ / (8 * s + y ^ 2))) := by
  have h0 := hs.1
  have hm : 0 < 1 - s := by linarith [hs.2]
  have hb : 0 < y ^ 2 := by positivity
  have hu := phU_nonneg hb.le h0
  have hM := abs_kernM_le hs
  have hlo := le_piHatTwo hu
  have hup := piHatTwo_le_linear hu
  set u := phU (y ^ 2) s with hudef
  have hus : u * s = y ^ 2 * (1 - s) ^ 2 := by rw [hudef]; unfold phU; field_simp
  set E := u / 15 - piHatTwo u with hE
  have hE0 : 0 ≤ E := by linarith
  have hE1 : E ≤ y ^ 4 * (1 - s) ^ 2 / (15 * s * (8 * s + y ^ 2)) := by
    refine (show E ≤ u ^ 2 / (15 * (8 + u)) by linarith).trans ?_
    have hx : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have e : u ^ 2 / (15 * (8 + u)) =
        y ^ 4 * (1 - s) ^ 4 / (15 * s * (8 * s + y ^ 2 * (1 - s) ^ 2)) := by
      rw [← hus]
      rw [show y ^ 4 * (1 - s) ^ 4 = (u * s) ^ 2 by rw [hus]; ring]
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 - s) ^ 2 * (8 * s + y ^ 2) ≤ 8 * s + y ^ 2 * (1 - s) ^ 2 := by nlinarith
    have h2 : 0 ≤ y ^ 4 * (1 - s) ^ 2 * (15 * s) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hkey : kappaFour (1 - s) * piHatTwo u - (-(23 / 18) * piHatTwo u + y ^ 2 / 15 * kernM s) =
      -(kernM s * (E * s / (1 - s) ^ 2)) := by
    have e1 : y ^ 2 * kernM s = (kappaFour (1 - s) + 23 / 18) * u := by
      unfold kernM
      have : u = y ^ 2 * (1 - s) ^ 2 / s := by rw [← hus]; field_simp
      rw [this]; ring
    have e2 : kernM s * (E * s / (1 - s) ^ 2) = (kappaFour (1 - s) + 23 / 18) * E := by
      unfold kernM; field_simp
    rw [e2, hE]
    linear_combination -(1 / 15) * e1
  rw [hkey, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ E * s / (1 - s) ^ 2)]
  have hl : 0 ≤ 1 - log s := by linarith [log_nonpos h0.le hs.2.le]
  have hF : E * s / (1 - s) ^ 2 ≤ y ^ 4 / (15 * (8 * s + y ^ 2)) := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right hE1 h0.le).trans (le_of_eq ?_)
    field_simp
  calc |kernM s| * (E * s / (1 - s) ^ 2)
      ≤ 21 * (1 - log s) * (y ^ 4 / (15 * (8 * s + y ^ 2))) :=
        mul_le_mul hM hF (by positivity) (by positivity)
    _ = 7 / 5 * y ^ 4 * ((1 - log s) / (8 * s + y ^ 2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_log_div_le hy hs) (by positivity)

/-! ### The asymptotic formula -/

/-- **`a2SixVac` at small mass ratio, with an explicit error.** -/
theorem abs_a2SixVac_sub_le {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1 / 10) :
    |a2SixVac y - y ^ 2 * (23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300)| ≤
      54 * (y ^ 2 / 4) ^ 2 * log (1 + 4 / y ^ 2) +
      23 / 18 * (y ^ 4 * (6 + 2 * log (1 + 1 / y ^ 2)) / 15) +
      7 / 5 * y ^ 4 * ((1 - log (y ^ 2)) / 8 * log (1 + 8 / y ^ 2) + 3) + y ^ 3 / 45 := by
  have hb : 0 < y ^ 2 := by positivity
  have hb1 : y ^ 2 ≤ 1 / 100 := by nlinarith
  -- the three parts
  have jA := LeptonInt.intervalIntegrable_setAHeavy y
  have jK := LeptonInt.intervalIntegrable_kappaFour_mul y
  have jB := LeptonInt.intervalIntegrable_setBPair y y
  have hsplit : a2SixVac y = (∫ x in (0 : ℝ)..1, (1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x)))) +
      (∫ x in (0 : ℝ)..1, kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x)))) + a3Six y y / 2 := by
    unfold a2SixVac a3Six
    rw [mul_div_cancel_left₀ _ two_ne_zero, ← intervalIntegral.integral_add jA jK,
      ← intervalIntegral.integral_add (jA.add jK) jB]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have hrefl : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 1 →
      IntervalIntegrable (fun s => f (1 - s)) volume 0 1 := fun h => by
    simpa using (h.comp_sub_left 1).symm
  have iA := hrefl jA
  have iK := hrefl jK
  simp only [sub_sub_cancel] at iA iK
  rw [integral_photon_eq (fun x => (1 - x) * piHatFour (y ^ 2 * (x ^ 2 / (1 - x)))),
    integral_photon_eq (fun x => kappaFour x * piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))))] at hsplit
  simp only [sub_sub_cancel] at hsplit
  -- the insertion
  obtain ⟨w1, x1⟩ := integral_inv_add (show 0 < y ^ 2 / 4 by positivity)
  have hA := abs_integral_sub_le iA (g := fun s => 41 / 162 * (y ^ 2 * (1 - s) ^ 2))
    (W := fun s => 54 * (y ^ 2 / 4) ^ 2 * (s + y ^ 2 / 4)⁻¹)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (w1.const_mul _) fun s hs => by
      refine (abs_insertion_sub_le hb hs).trans (le_of_eq ?_)
      ring
  have vA : ∫ s in (0 : ℝ)..1, 41 / 162 * (y ^ 2 * (1 - s) ^ 2) = 41 / 486 * y ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) (1 : ℝ), integral_pow]
    norm_num
    ring
  rw [vA, intervalIntegral.integral_const_mul, x1,
    show 1 / (y ^ 2 / 4) = 4 / y ^ 2 by field_simp] at hA
  -- the kernel
  obtain ⟨w2, x2⟩ := integral_inv_add (show 0 < y ^ 2 / 8 by positivity)
  obtain ⟨w3, x3⟩ := integral_sqrt_weight hy
  have iP := intervalIntegrable_piHatTwo_phU hb.le
  have iM := intervalIntegrable_kernM
  have hK := abs_integral_sub_le iK ((iP.const_mul (-(23 / 18))).add (iM.const_mul (y ^ 2 / 15)))
    (((w2.const_mul ((1 - log (y ^ 2)) / 8)).add (w3.const_mul 2)).const_mul (7 / 5 * y ^ 4))
    fun s hs => abs_kernel_sub_le hy hs
  rw [intervalIntegral.integral_add (iP.const_mul (-(23 / 18))) (iM.const_mul (y ^ 2 / 15)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_kernM,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (w2.const_mul _) (w3.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, x2,
    show 1 / (y ^ 2 / 8) = 8 / y ^ 2 by field_simp] at hK
  have hP := abs_integral_piHatTwo_sub_le hb hb1
  obtain ⟨hB0, hB1⟩ := a3Six_mem hy.le y
  have h4 : 0 ≤ 7 / 5 * y ^ 4 := by positivity
  have hK3 := mul_le_mul_of_nonneg_left (show (1 - log (y ^ 2)) / 8 * log (1 + 8 / y ^ 2) +
    2 * (∫ s in (0 : ℝ)..1, y * (√s)⁻¹ / (8 * s + y ^ 2)) ≤
    (1 - log (y ^ 2)) / 8 * log (1 + 8 / y ^ 2) + 3 by linarith) h4
  have hK := hK.trans hK3
  have hlog : log (y ^ 2) = 2 * log y := by rw [log_pow]; push_cast; ring
  have e4 : (y ^ 2) ^ 2 = y ^ 4 := by ring
  rw [e4] at hP
  rw [hsplit]
  generalize (1 - log (y ^ 2)) / 8 * log (1 + 8 / y ^ 2) = Q at *
  generalize log (1 + 4 / y ^ 2) = Q4 at *
  generalize log (1 + 1 / y ^ 2) = Q1 at *
  rw [hlog] at hP
  unfold phU at hP hK
  generalize (∫ s in (0 : ℝ)..1, piHatTwo (y ^ 2 * ((1 - s) ^ 2 / s))) = I1 at *
  generalize (∫ s in (0 : ℝ)..1, kappaFour (1 - s) * piHatTwo (y ^ 2 * ((1 - s) ^ 2 / s))) = I2
    at *
  generalize (∫ s in (0 : ℝ)..1, s * piHatFour (y ^ 2 * ((1 - s) ^ 2 / s))) = I3 at *
  have hB2 : y * y ^ 2 = y ^ 3 := by ring
  rw [hB2] at hB1
  rw [abs_le] at hA hK hP ⊢
  constructor <;> linarith [hA.1, hA.2, hK.1, hK.2, hP.1, hP.2]

/-! ### Numerical bounds -/

theorem log_le_of_le_pow {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ 2.7 ^ n) : log x ≤ n := by
  rw [log_le_iff_le_exp hx, ← mul_one (n : ℝ), exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n)

/-- The error of `abs_a2SixVac_sub_le` when `8/y²` is below `2.7ⁿ`. -/
theorem abs_a2SixVac_sub_le' {y : ℝ} {n : ℕ} (hy : 0 < y) (hy1 : y ≤ 1 / 10)
    (hn : 8 + y ^ 2 ≤ 2.7 ^ n * y ^ 2) :
    |a2SixVac y - y ^ 2 * (23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300)| ≤
      y ^ 4 * (54 / 16 * n + 23 / 270 * (6 + 2 * n) + 7 / 5 * ((1 + n) / 8 * n + 3)) +
        y ^ 3 / 45 := by
  have hb : 0 < y ^ 2 := by positivity
  have hq : ∀ c : ℝ, 0 < c → c ≤ 8 → log (1 + c / y ^ 2) ≤ n := fun c hc hc8 => by
    refine log_le_of_le_pow (by positivity) ?_
    rw [show 1 + c / y ^ 2 = (c + y ^ 2) / y ^ 2 by field_simp; ring, div_le_iff₀ hb]
    linarith
  have h8 := hq 8 (by norm_num) le_rfl
  have h4 := hq 4 (by norm_num) (by norm_num)
  have h1 := hq 1 (by norm_num) (by norm_num)
  have h0 : -log (y ^ 2) ≤ n := by
    rw [← log_inv]
    refine log_le_of_le_pow (by positivity) ?_
    rw [inv_eq_one_div, div_le_iff₀ hb]
    linarith
  have h80 : 0 ≤ log (1 + 8 / y ^ 2) := log_nonneg (by have : 0 < 8 / y ^ 2 := by positivity
                                                       linarith)
  have hp : (1 - log (y ^ 2)) / 8 * log (1 + 8 / y ^ 2) ≤ (1 + n) / 8 * n :=
    mul_le_mul (by linarith) h8 h80 (by positivity)
  refine (abs_a2SixVac_sub_le hy hy1).trans ?_
  have hy4 : 0 ≤ y ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 hy4, mul_le_mul_of_nonneg_left h1 hy4,
    mul_le_mul_of_nonneg_left hp hy4]

/-- `log y` from `y ^ k * 2 ^ j` close to `1`. -/
theorem log_bounds_of_pow {y a c : ℝ} (k j : ℕ) (hy : 0 < y) (ha : 0 < a)
    (h1 : a ≤ y ^ k * 2 ^ j) (h2 : y ^ k * 2 ^ j ≤ c) :
    1 - a⁻¹ ≤ k * log y + j * log 2 ∧ k * log y + j * log 2 ≤ c - 1 := by
  have e : log (y ^ k * 2 ^ j) = k * log y + j * log 2 := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  rw [← e]
  constructor
  · exact (one_sub_inv_le_log_of_pos ha).trans (log_le_log ha h1)
  · exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)

/-- **The muon term**: `a2SixVac (m_e/m_μ) = -2.17684(10)·10⁻⁵`. -/
theorem a2SixVac_muon : ∀ y ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181,
    |a2SixVac y + 2.17684e-5| ≤ 1.0e-7 := by
  rintro y ⟨h1, h2⟩
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) h1
  have l2 := pow_le_pow_left₀ (by norm_num) h1 2
  have u2 := pow_le_pow_left₀ hy.le h2 2
  have l3 := pow_le_pow_left₀ (by norm_num) h1 3
  have u3 := pow_le_pow_left₀ hy.le h2 3
  have u4 := pow_le_pow_left₀ hy.le h2 4
  have h := abs_a2SixVac_sub_le' (n := 13) hy (by linarith) (by norm_num at l2 u2 ⊢; linarith)
  obtain ⟨g1, g2⟩ := log_bounds_of_pow (a := 0.9489) (c := 0.949) 3 23 hy (by norm_num)
    (by norm_num at l3 ⊢; linarith) (by norm_num at u3 ⊢; linarith)
  have t1 := log_two_gt_d9
  have t2 := log_two_lt_d9
  have p1 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  have p2 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  norm_num at l2 u2 l3 u3 u4 g1 g2 t1 t2 p1 p2 h
  have m1 : 23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300 ≤ -(0.9305 : ℝ) := by
    norm_num; linarith
  have m2 : -(0.9308 : ℝ) ≤ 23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300 := by
    norm_num; linarith
  generalize 23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300 = Z at *
  have hb : 0 ≤ y ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_left m1 hb
  have k2 := mul_le_mul_of_nonneg_left m2 hb
  norm_num at k1 k2
  rw [abs_le] at h ⊢
  norm_num
  constructor <;> linarith [h.1, h.2]

/-- **The tau term**: `a2SixVac (m_e/m_τ) = -1.17(30)·10⁻⁷`. -/
theorem a2SixVac_tau : ∀ y ∈ Set.Icc (0.000287566 : ℝ) 0.000287604,
    |a2SixVac y + 1.1672e-7| ≤ 3e-8 := by
  rintro y ⟨h1, h2⟩
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) h1
  have l2 := pow_le_pow_left₀ (by norm_num) h1 2
  have u2 := pow_le_pow_left₀ hy.le h2 2
  have l4 := pow_le_pow_left₀ (by norm_num) h1 4
  have u3 := pow_le_pow_left₀ hy.le h2 3
  have u4 := pow_le_pow_left₀ hy.le h2 4
  have h := abs_a2SixVac_sub_le' (n := 19) hy (by linarith) (by norm_num at l2 u2 ⊢; linarith)
  obtain ⟨g1, g2⟩ := log_bounds_of_pow (a := 0.96) (c := 0.97) 4 47 hy (by norm_num)
    (by norm_num at l4 ⊢; linarith) (by norm_num at u4 ⊢; linarith)
  have t1 := log_two_gt_d9
  have t2 := log_two_lt_d9
  have p1 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  have p2 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  norm_num at l2 u2 l4 u3 u4 g1 g2 t1 t2 p1 p2 h
  have m1 : 23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300 ≤ -(1.4 : ℝ) := by
    norm_num; linarith
  have m2 : -(1.42 : ℝ) ≤ 23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300 := by
    norm_num; linarith
  generalize 23 / 135 * log y - 2 / 45 * π ^ 2 + 10117 / 24300 = Z at *
  have hb : 0 ≤ y ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_left m1 hb
  have k2 := mul_le_mul_of_nonneg_left m2 hb
  norm_num at k1 k2
  rw [abs_le] at h ⊢
  norm_num
  constructor <;> linarith [h.1, h.2]

/-- **The term with one muon and one tau loop.** -/
theorem a3Six_muon_tau : ∀ y ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181,
    ∀ z ∈ Set.Icc (0.000287566 : ℝ) 0.000287604, 0 ≤ a3Six y z ∧ a3Six y z ≤ 1e-9 := by
  intro y hy z hz
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy.1
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz.1
  obtain ⟨h0, h1⟩ := a3Six_mem hy0 z
  refine ⟨h0, h1.trans ?_⟩
  have : y * z ^ 2 ≤ 0.00483633181 * 0.000287604 ^ 2 :=
    mul_le_mul hy.2 (pow_le_pow_left₀ hz0 hz.2 2) (by positivity) (by norm_num)
  norm_num at this ⊢
  linarith

end QED.TotalProof.VPNum

end
