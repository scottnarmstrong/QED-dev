/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KsRhoFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo
public import QED.Chain.SetASpectral
public import QED.Chain.VPChainSetB
import QED.Chain.HeavyLepton
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity and monotonicity of the vacuum-polarization functions

Facts on the frozen `QED.ThreeLoop.piHatTwo` and `QED.ThreeLoop.piHatFour` for the three-loop terms
with heavy leptons (decision D-72), on spacelike arguments `s ≥ 0`.

## Main statements

* `ksRhoFour_nonneg`: the Källén–Sabry spectral function is nonnegative on `(0, 1)`. Its
  logarithm `log(1-δ)` is collected first; its coefficient is nonnegative because
  `ln((1+δ)³/(8δ²)) ≥ (1-δ)(7-3δ)/(4(1+δ))`, and the rest is bounded below by a polynomial.
* `piHatTwo_nonneg`, `piHatTwo_mono`, `piHatTwo_pos`, `piHatTwo_le_div`, `piHatTwo_le_log`,
  `piHatTwo_mul_le`: elementary bounds for the one-loop function.
* `piHatFour_nonneg`, `piHatFour_mono`, `piHatFour_le_mul`: the same for the two-loop function.
* `piHatTwo_sq_mul_mono`, `piHatFour_sq_mul_mono`: monotonicity in `|y|` at the argument `y² s`.
-/

@[expose] public section

open Real MeasureTheory Set QED.Polylog QED.ThreeLoop

namespace QED.TotalProof.LeptonInt

/-! ### The Källén–Sabry spectral function -/

/-- `2 Li₂(u) + Li₂(-u) ≥ u` on `[0, 1]`. -/
theorem le_two_mul_Li₂_add_Li₂_neg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u ≤ 2 * Li₂ u + Li₂ (-u) := by
  have hu : |u| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hs := (hasSum_Li₂ hu).summable
  have hle : u ≤ Li₂ u := by
    have := hs.le_tsum 0 fun n _ => div_nonneg (pow_nonneg h0 _) (sq_nonneg _)
    simpa [Li₂] using this
  have hneg : |Li₂ (-u)| ≤ Li₂ u := by
    have hn : ∀ n : ℕ, ‖(-u) ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖ = u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
      intro n
      rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (sq_nonneg _)]
    have := norm_tsum_le_tsum_norm (f := fun n : ℕ => (-u) ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (by simp only [hn]; exact hs)
    simp only [hn, Real.norm_eq_abs] at this
    exact this
  have := (abs_le.1 hneg).1
  linarith

/-- `ln((1+δ)³/(8δ²)) ≥ (1-δ)(7-3δ)/(4(1+δ))` on `(0, 1]`. -/
theorem rhoLog_lower {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (1 - δ) * (7 - 3 * δ) / (4 * (1 + δ)) ≤ log ((1 + δ) ^ 3 / (8 * δ ^ 2)) := by
  have hp : 0 < 1 + δ := by linarith
  have hsplit : log ((1 + δ) ^ 3 / (8 * δ ^ 2)) =
      2 * log (1 / δ) - 3 * log (2 / (1 + δ)) := by
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    rw [log_div (pow_ne_zero 3 hp.ne') (by positivity), log_mul (by norm_num)
      (pow_ne_zero 2 h0.ne'), log_pow, log_pow, one_div, log_inv,
      log_div two_ne_zero hp.ne', h8]
    push_cast
    ring
  have ha : 2 * (1 - δ) / (1 + δ) ≤ log (1 / δ) := by
    have hx : 0 ≤ 1 / δ - 1 := by
      have : 1 ≤ 1 / δ := (one_le_div h0).2 h1
      linarith
    have := le_log_one_add_of_nonneg hx
    rw [show 1 + (1 / δ - 1) = 1 / δ by ring] at this
    refine le_trans (le_of_eq ?_) this
    have : 1 / δ - 1 + 2 = (1 + δ) / δ := by field_simp; ring
    rw [this]; field_simp
  have hb : log (2 / (1 + δ)) ≤ (1 - δ) * (3 + δ) / (4 * (1 + δ)) := by
    have hy : 1 ≤ 2 / (1 + δ) := (one_le_div hp).2 (by linarith)
    have := self_le_sinh_iff.2 (log_nonneg hy)
    rw [sinh_log (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have he : (1 - δ) * (7 - 3 * δ) / (4 * (1 + δ)) =
      2 * (2 * (1 - δ) / (1 + δ)) - 3 * ((1 - δ) * (3 + δ) / (4 * (1 + δ))) := by
    field_simp
    ring
  rw [hsplit, he]
  linarith

/-- The coefficient of `-log(1-δ)` in `ρ⁽⁴⁾` is nonnegative. -/
theorem rhoCoef_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    0 ≤ 11 / 16 + 11 / 24 * δ ^ 2 - 7 / 48 * δ ^ 4 +
      (1 / 2 + δ ^ 2 / 3 - δ ^ 4 / 6) * ((1 - δ) * (7 - 3 * δ) / (4 * (1 + δ))) -
      3 * δ * (1 / 2 - δ ^ 2 / 6) := by
  have hp : 0 < 1 + δ := by linarith
  have he : 11 / 16 + 11 / 24 * δ ^ 2 - 7 / 48 * δ ^ 4 +
      (1 / 2 + δ ^ 2 / 3 - δ ^ 4 / 6) * ((1 - δ) * (7 - 3 * δ) / (4 * (1 + δ))) -
      3 * δ * (1 / 2 - δ ^ 2 / 6) =
      (1 - δ) ^ 2 * (75 + 51 * δ + 23 * δ ^ 2 + δ ^ 3 - 6 * δ ^ 4) / (48 * (1 + δ)) := by
    field_simp
    ring
  rw [he]
  have : δ ^ 4 ≤ 1 := pow_le_one₀ h0.le h1
  have : 0 ≤ 75 + 51 * δ + 23 * δ ^ 2 + δ ^ 3 - 6 * δ ^ 4 := by
    have := pow_nonneg h0.le 3
    have := sq_nonneg δ
    linarith
  positivity

/-- The polynomial lower bound of the part of `ρ⁽⁴⁾` without `log(1-δ)`. -/
theorem rhoRest_poly {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    0 ≤ (1 + δ) * δ * (2 / 3 * (11 / 16 + 11 / 24 * δ ^ 2 - 7 / 48 * δ ^ 4) +
        2 * δ * (1 / 2 - δ ^ 2 / 6) + 5 / 8 - 3 / 8 * δ ^ 2 -
        4.1588830848 * (1 / 2 - δ ^ 2 / 6)) +
      2 * (1 / 2 + δ ^ 2 / 3 - δ ^ 4 / 6) * (1 - δ) := by
  norm_num only
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
    sq_nonneg (δ - 1 / 2), sq_nonneg (δ ^ 2 - 1 / 2), mul_nonneg (pow_nonneg h0 3)
    (sub_nonneg.2 h1), pow_le_one₀ h0 h1 (n := 6), pow_le_one₀ h0 h1 (n := 5),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (δ - 1 / 2))]

/-- **The Källén–Sabry spectral function is nonnegative** on `(0, 1)`. -/
theorem ksRhoFour_nonneg {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 ≤ ksRhoFour δ := by
  have hm : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by linarith
  set P : ℝ := 11 / 16 + 11 / 24 * δ ^ 2 - 7 / 48 * δ ^ 4 with hP
  set K : ℝ := 1 / 2 + δ ^ 2 / 3 - δ ^ 4 / 6 with hK
  set M : ℝ := 1 / 2 - δ ^ 2 / 6 with hM
  set l : ℝ := log ((1 + δ) ^ 3 / (8 * δ ^ 2)) with hl
  set u : ℝ := (1 - δ) / (1 + δ) with hu
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1.le
  have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ h0.le h1.le
  have hP0 : 0 ≤ P := by rw [hP]; nlinarith [sq_nonneg δ]
  have hK0 : 0 ≤ K := by rw [hK]; nlinarith [sq_nonneg δ]
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have h64 : log (64 * δ ^ 4 / (1 - δ ^ 2) ^ 3) =
      6 * log 2 + 4 * log δ - 3 * log (1 - δ) - 3 * log (1 + δ) := by
    have h : log 64 = 6 * log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]; norm_num
    rw [show 1 - δ ^ 2 = (1 - δ) * (1 + δ) by ring, mul_pow,
      log_div (by positivity) (mul_pos (pow_pos hm 3) (pow_pos hp 3)).ne',
      log_mul (by norm_num) (pow_ne_zero 4 h0.ne'),
      log_mul (pow_ne_zero 3 hm.ne') (pow_ne_zero 3 hp.ne'), log_pow, log_pow, log_pow, h]
    push_cast
    ring
  have hL : log ((1 + δ) / (1 - δ)) = log (1 + δ) - log (1 - δ) := log_div hp.ne' hm.ne'
  have hrho : ksRhoFour δ = (P + K * l - 3 * δ * M) * (-log (1 - δ)) +
      ((P + K * l) * log (1 + δ) + δ * (5 / 8 - 3 / 8 * δ ^ 2) -
        δ * M * (6 * log 2 + 4 * log δ - 3 * log (1 + δ))) +
      2 * K * (2 * Li₂ u + Li₂ (-u)) := by
    have h : ksRhoFour δ = (P + K * l) * log ((1 + δ) / (1 - δ)) +
        δ * (5 / 8 - 3 / 8 * δ ^ 2 - M * log (64 * δ ^ 4 / (1 - δ ^ 2) ^ 3)) +
        2 * K * (2 * Li₂ u + Li₂ (-u)) := rfl
    rw [h, h64, hL]
    ring
  have hlow := rhoLog_lower h0 h1.le
  have hl0 : 0 ≤ l := by
    refine le_trans (div_nonneg (mul_nonneg hm.le (by linarith)) (by positivity)) hlow
  have hcoef : 0 ≤ P + K * l - 3 * δ * M :=
    (rhoCoef_nonneg h0 h1.le).trans (by
      have := mul_le_mul_of_nonneg_left hlow hK0
      simp only [← hP, ← hK, ← hM]
      linarith)
  have hlm : 0 ≤ -log (1 - δ) := neg_nonneg.2 (log_nonpos hm.le (by linarith))
  have hlp : 2 / 3 * δ ≤ log (1 + δ) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg h0.le)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hld : log δ ≤ 0 := log_nonpos h0.le h1.le
  have hrest : δ * (2 / 3 * P + 2 * δ * M + 5 / 8 - 3 / 8 * δ ^ 2 - 4.1588830848 * M) ≤
      (P + K * l) * log (1 + δ) + δ * (5 / 8 - 3 / 8 * δ ^ 2) -
        δ * M * (6 * log 2 + 4 * log δ - 3 * log (1 + δ)) := by
    have e1 : P * (2 / 3 * δ) ≤ (P + K * l) * log (1 + δ) :=
      mul_le_mul (le_add_of_nonneg_right (mul_nonneg hK0 hl0)) hlp (by positivity)
        (add_nonneg hP0 (mul_nonneg hK0 hl0))
    have e2 : 6 * log 2 + 4 * log δ - 3 * log (1 + δ) ≤ 4.1588830848 - 2 * δ := by
      have := log_two_lt_d9
      norm_num at this ⊢
      linarith
    have e3 := mul_le_mul_of_nonneg_left e2 (mul_nonneg h0.le hM0)
    linarith
  have hu0 : 0 ≤ u := div_nonneg hm.le hp.le
  have hLi := le_two_mul_Li₂_add_Li₂_neg hu0 ((div_le_one hp).2 (by linarith))
  have hLi' : 2 * K * u ≤ 2 * K * (2 * Li₂ u + Li₂ (-u)) :=
    mul_le_mul_of_nonneg_left hLi (by positivity)
  have hfin : 0 ≤ δ * (2 / 3 * P + 2 * δ * M + 5 / 8 - 3 / 8 * δ ^ 2 - 4.1588830848 * M) +
      2 * K * u := by
    have h := rhoRest_poly h0.le h1.le
    simp only [← hP, ← hK, ← hM] at h
    have e : δ * (2 / 3 * P + 2 * δ * M + 5 / 8 - 3 / 8 * δ ^ 2 - 4.1588830848 * M) + 2 * K * u =
        ((1 + δ) * δ * (2 / 3 * P + 2 * δ * M + 5 / 8 - 3 / 8 * δ ^ 2 - 4.1588830848 * M) +
          2 * K * (1 - δ)) / (1 + δ) := by
      rw [hu]; field_simp
    rw [e]
    exact div_nonneg h hp.le
  have hc := mul_nonneg hcoef hlm
  rw [hrho]
  linarith

/-! ### The one-loop function -/

theorem piHatTwo_eq_piHat (s : ℝ) : piHatTwo s = QED.Chain.piHat s := rfl

theorem piHatTwo_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ piHatTwo s := QED.Chain.piHat_nonneg hs

theorem piHatTwo_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : piHatTwo s ≤ piHatTwo s' :=
  QED.Chain.HeavyLepton.piHat_mono hs h

/-- `Π̂⁽²⁾(s) ≤ s/15`. -/
theorem piHatTwo_le_div {s : ℝ} (hs : 0 ≤ s) : piHatTwo s ≤ s / 15 :=
  QED.Chain.HeavyLepton.piHat_le hs

theorem piHatTwo_zero : piHatTwo 0 = 0 := by simp [piHatTwo]

private theorem continuousOn_piHatTwo_integrand {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t => t * (1 - t) * log (1 + t * (1 - t) * s)) (uIcc 0 1) :=
  QED.Chain.HeavyLepton.continuousOn_piHat_integrand hs

theorem piHatTwo_pos {s : ℝ} (hs : 0 < s) : 0 < piHatTwo s := by
  refine mul_pos two_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuousOn_piHatTwo_integrand hs.le).intervalIntegrable (fun t ht => ?_) zero_lt_one)
  have h0 : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
  exact mul_pos h0 (log_pos (lt_add_of_pos_right 1 (mul_pos h0 hs)))

/-- `Π̂⁽²⁾(s) ≤ ln(1+s)/3`. -/
theorem piHatTwo_le_log {s : ℝ} (hs : 0 ≤ s) : piHatTwo s ≤ log (1 + s) / 3 := by
  have hint : ∫ t in (0 : ℝ)..1, t * (1 - t) = 1 / 6 := by
    have e : (fun t : ℝ => t * (1 - t)) = fun t => t ^ 1 - t ^ 2 := by funext t; ring
    rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
    norm_num
  have hle : ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + t * (1 - t) * s) ≤
      ∫ t in (0 : ℝ)..1, t * (1 - t) * log (1 + s) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_piHatTwo_integrand hs).intervalIntegrable
      (by apply Continuous.intervalIntegrable; fun_prop) fun t ht => ?_
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have h1 : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
    refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) h0
    linarith [mul_le_of_le_one_left hs h1]
  rw [intervalIntegral.integral_mul_const, hint] at hle
  unfold piHatTwo
  linarith

/-- `Π̂⁽²⁾(c s) ≤ max(1, c) Π̂⁽²⁾(s)`: concavity of the logarithm. -/
theorem piHatTwo_mul_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    piHatTwo (c * s) ≤ max 1 c * piHatTwo s := by
  have h1 : 1 ≤ max 1 c := le_max_left _ _
  refine (piHatTwo_mono (mul_nonneg hc hs)
    (mul_le_mul_of_nonneg_right (le_max_right 1 c) hs)).trans ?_
  have hcs : 0 ≤ max 1 c * s := mul_nonneg (by linarith) hs
  unfold piHatTwo
  rw [mul_left_comm (max 1 c), ← intervalIntegral.integral_const_mul (max 1 c)]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    (continuousOn_piHatTwo_integrand hcs).intervalIntegrable
    ((continuousOn_piHatTwo_integrand hs).intervalIntegrable.const_mul _) fun t ht => ?_)
    zero_le_two
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have hw : 0 ≤ t * (1 - t) * s := mul_nonneg h0 hs
  have hb := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ t * (1 - t) * s) h1
  have hpos : 0 < 1 + max 1 c * (t * (1 - t) * s) := by
    have := mul_nonneg (zero_le_one.trans h1) hw
    linarith
  have hlog := log_le_log hpos hb
  rw [log_rpow (by linarith)] at hlog
  rw [mul_left_comm (max 1 c), mul_left_comm (t * (1 - t)) (max 1 c) s]
  exact mul_le_mul_of_nonneg_left hlog h0

theorem piHatTwo_sq_mul_mono {y z s : ℝ} (h : |y| ≤ |z|) (hs : 0 ≤ s) :
    piHatTwo (y ^ 2 * s) ≤ piHatTwo (z ^ 2 * s) :=
  piHatTwo_mono (mul_nonneg (sq_nonneg y) hs) (mul_le_mul_of_nonneg_right (sq_le_sq.2 h) hs)

theorem piHatTwo_sq_mul_nonneg (y : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ piHatTwo (y ^ 2 * s) :=
  piHatTwo_nonneg (mul_nonneg (sq_nonneg y) hs)

/-! ### The two-loop function -/

theorem piHatFour_eq_piHat4 (s : ℝ) : piHatFour s = QED.Chain.piHat4 s := rfl

theorem piHatFour_zero : piHatFour 0 = 0 := QED.Chain.piHat4_zero

private theorem piHatFour_integrand_le {s s' δ : ℝ} (hs : 0 ≤ s) (h : s ≤ s')
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    2 * δ / (1 - δ ^ 2) * ksRhoFour δ * (s / (s + 4 / (1 - δ ^ 2))) ≤
      2 * δ / (1 - δ ^ 2) * ksRhoFour δ * (s' / (s' + 4 / (1 - δ ^ 2))) := by
  have hq : 0 < 1 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
  have hc : 0 < 4 / (1 - δ ^ 2) := div_pos (by norm_num) hq
  have hρ := ksRhoFour_nonneg hδ.1 hδ.2
  have hw : 0 ≤ 2 * δ / (1 - δ ^ 2) := div_nonneg (by linarith [hδ.1]) hq.le
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw hρ)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h hc.le]

theorem piHatFour_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : piHatFour s ≤ piHatFour s' := by
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (QED.Chain.intervalIntegrable_piHat4_integrand hs)
    (QED.Chain.intervalIntegrable_piHat4_integrand (hs.trans h)) fun δ hδ => ?_
  exact piHatFour_integrand_le hs h hδ

theorem piHatFour_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ piHatFour s :=
  piHatFour_zero ▸ piHatFour_mono le_rfl hs

/-- `Π̂⁽⁴⁾` grows at most linearly. -/
theorem piHatFour_le_mul :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → piHatFour s ≤ s * C := by
  have hI : IntervalIntegrable (fun δ => |QED.Chain.ksRho δ|) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      QED.Chain.integrableOn_ksRho).abs
  refine ⟨∫ δ in (0 : ℝ)..1, |QED.Chain.ksRho δ| / 2,
    intervalIntegral.integral_nonneg zero_le_one fun δ _ => by positivity, fun s hs => ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (QED.Chain.intervalIntegrable_piHat4_integrand hs) ((hI.div_const 2).const_mul s)
    fun δ hδ => ?_
  obtain ⟨hw0, hw1⟩ := QED.Chain.piHat4_weight_mem hs hδ.1.le hδ.2
  have e : 2 * δ / (1 - δ ^ 2) * ksRhoFour δ * (s / (s + 4 / (1 - δ ^ 2))) =
      (2 * δ / (1 - δ ^ 2) * (s / (s + 4 / (1 - δ ^ 2)))) * QED.Chain.ksRho δ := by
    rw [show ksRhoFour δ = QED.Chain.ksRho δ from rfl]; ring
  refine (le_of_eq e).trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg hw0]
  exact (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)).trans (le_of_eq (by ring))

theorem piHatFour_sq_mul_mono {y z s : ℝ} (h : |y| ≤ |z|) (hs : 0 ≤ s) :
    piHatFour (y ^ 2 * s) ≤ piHatFour (z ^ 2 * s) :=
  piHatFour_mono (mul_nonneg (sq_nonneg y) hs) (mul_le_mul_of_nonneg_right (sq_le_sq.2 h) hs)

theorem piHatFour_sq_mul_nonneg (y : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ piHatFour (y ^ 2 * s) :=
  piHatFour_nonneg (mul_nonneg (sq_nonneg y) hs)

end QED.TotalProof.LeptonInt

end
