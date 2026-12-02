/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (d), master `I₁₂`: `K₂` after an integration by parts

`QED.ThreeLoopD.i12HSQK2_eq_integral` writes `K₂ = ∫₀¹ f₂ dσ`. With `q = ξ² - 1`,
`t = 1 - σ²`, `u = ξ² - σ² = q + t`, `λ = log (u/q)`, `B = u²/t² = Q'`,
`Q = σ + q²σ/(2t) + q(ξ² + 3)/2 · A(σ)` (`A = artanh`, as for `K₁`) and
`M = 18 λ + 36 log q - 24 log t - 24 log 2`, one has
`q f₂ = (B λ - q/t) M + 18 q λ/t + 18 L₀² + 12 (log t - 2 log 2) L₀` (`L₀ = log (q/t)`), and an
integration by parts against `((Q λ - q/2) M)'` gives (`integral_i12HSQKf2_eq`)

  `q ∫₀¹ f₂ = ∫₀¹ e₂ + q(ξ² + 3)/2 ∫₀¹ k + (q/2) M(0)`,

where `e₂` (`i12HSQK2e`) is free of `A` and the weight-3 kernel is
`k = A(σ) σ (-48 λ/t + 72 λ/u + (72 log q - 48 log t - 48 log 2)/u)` (`i12HSQK2k`).
Both boundary terms are finite: `Q λ - q/2 = O(t)` near `σ = 1` (`i12HSQK2_P0_le`). All three
integrands obey log-power bounds on `(0, 1)` (`abs_i12HSQKf2_le`, `abs_i12HSQK2e_le`,
`abs_i12HSQK2k_le`), hence are integrable.

This isolates the weight-3 part of `K₂`: numerically (exact series matching of the large-`q`
expansion), the weight-3 part of `q K₂` is `q(ξ² + 3)` times one weight-3 function of
`x = 1/ξ`, as for the `W`-term of `K₁`.

## Main definitions

* `QED.ThreeLoopD.i12HSQK2lam`, `QED.ThreeLoopD.i12HSQK2M`, `QED.ThreeLoopD.i12HSQK2h`,
  `QED.ThreeLoopD.i12HSQK2e`, `QED.ThreeLoopD.i12HSQK2k`.

## Main results

* `QED.ThreeLoopD.hasDerivAt_i12HSQK2h`: the integration by parts identity.
* `QED.ThreeLoopD.integral_i12HSQKf2_eq`: the reduced form of `K₂`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace QED.ThreeLoopD

open QED.Polylog.ParamHPL

/-- `λ(σ) = log ((ξ² - σ²)/(ξ² - 1))`. -/
noncomputable def i12HSQK2lam (ξ σ : ℝ) : ℝ := log (ξ ^ 2 - σ ^ 2) - log (ξ ^ 2 - 1)

/-- `M(σ) = 18 λ + 36 log q - 24 log t - 24 log 2`. -/
noncomputable def i12HSQK2M (ξ σ : ℝ) : ℝ :=
  18 * i12HSQK2lam ξ σ + 36 * log (ξ ^ 2 - 1) - 24 * log (1 - σ ^ 2) - 24 * log 2

/-- The boundary function `(Q λ - q/2) M` of the integration by parts. -/
noncomputable def i12HSQK2h (ξ σ : ℝ) : ℝ :=
  (i12HSQKh ξ σ - (ξ ^ 2 - 1) / 2) * i12HSQK2M ξ σ

/-- The part of the reduced integrand free of `A(σ)`. -/
noncomputable def i12HSQK2e (ξ σ : ℝ) : ℝ :=
  -((σ * i12HSQK2lam ξ σ + (ξ ^ 2 - 1) ^ 2 * σ * i12HSQK2lam ξ σ / (2 * (1 - σ ^ 2)) -
      (ξ ^ 2 - 1) / 2) * (48 * σ / (1 - σ ^ 2) - 36 * σ / (ξ ^ 2 - σ ^ 2))) -
    ((ξ ^ 2 - 1) * ξ ^ 2 - 2 * σ ^ 2) / (ξ ^ 2 - σ ^ 2) * i12HSQK2M ξ σ +
    18 * (ξ ^ 2 - 1) * i12HSQK2lam ξ σ / (1 - σ ^ 2) +
    18 * (log (ξ ^ 2 - 1) - log (1 - σ ^ 2)) ^ 2 +
    12 * (log (1 - σ ^ 2) - 2 * log 2) * (log (ξ ^ 2 - 1) - log (1 - σ ^ 2))

/-- The weight-3 kernel `A(σ) σ (-48 λ/t + 72 λ/u + (72 log q - 48 log t - 48 log 2)/u)`. -/
noncomputable def i12HSQK2k (ξ σ : ℝ) : ℝ :=
  i12HSQKA σ * σ * (-48 * i12HSQK2lam ξ σ / (1 - σ ^ 2) + 72 * i12HSQK2lam ξ σ / (ξ ^ 2 - σ ^ 2) +
    (72 * log (ξ ^ 2 - 1) - 48 * log (1 - σ ^ 2) - 48 * log 2) / (ξ ^ 2 - σ ^ 2))

theorem hasDerivAt_i12HSQK2M {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSQK2M ξ) (-(36 * σ) / (ξ ^ 2 - σ ^ 2) + 48 * σ / (1 - σ ^ 2)) σ := by
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have du := ((hasDerivAt_pow 2 σ).const_sub (ξ ^ 2)).log hu.ne'
  have dt := ((hasDerivAt_pow 2 σ).const_sub 1).log ht.ne'
  have h := ((((du.sub_const (log (ξ ^ 2 - 1))).const_mul 18).add_const
    (36 * log (ξ ^ 2 - 1))).sub (dt.const_mul 24)).sub_const (24 * log 2)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The integration by parts identity** `q f₂ = e₂ + q(ξ² + 3)/2 · k + ∂_σ h`. -/
theorem hasDerivAt_i12HSQK2h {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSQK2h ξ) ((ξ ^ 2 - 1) * i12HSQKf2 (ξ ^ 2 - 1) (1 - σ ^ 2) -
      i12HSQK2e ξ σ - (ξ ^ 2 - 1) * (ξ ^ 2 + 3) / 2 * i12HSQK2k ξ σ) σ := by
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have h := ((hasDerivAt_i12HSQKh hξ hσ).sub_const ((ξ ^ 2 - 1) / 2)).mul
    (hasDerivAt_i12HSQK2M hξ hσ)
  refine h.congr_deriv ?_
  have e1 : ξ ^ 2 - 1 + (1 - σ ^ 2) = ξ ^ 2 - σ ^ 2 := by ring
  unfold i12HSQKf2 i12HSQKf i12HSQKe i12HSQK2e i12HSQK2k i12HSQK2M i12HSQK2lam i12HSQKh
  rw [e1]
  field_simp
  ring

/-! ### Log-power bounds -/

theorem i12HSQK2_abs_mul_le {x y a b S : ℝ} (hx : |x| ≤ a * S) (hy : |y| ≤ b * S) :
    |x * y| ≤ a * b * S ^ 2 := by
  rw [abs_mul]
  calc |x| * |y| ≤ (a * S) * (b * S) :=
        mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)
    _ = a * b * S ^ 2 := by ring

/-- The elementary facts on `(0, 1)` behind the bounds: `S = C + |log σ| + |log (1 - σ)|` with
`C = |log q| + 3 log 2 + 1` dominates every logarithm, `0 ≤ λ ≤ t/q`, `t/u ≤ λ`. -/
theorem i12HSQK2_facts {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    let S := |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|
    1 ≤ S ∧ |log (ξ ^ 2 - 1)| ≤ S ∧ log 2 ≤ S ∧ |log (1 - σ ^ 2)| ≤ S ∧
      |log (ξ ^ 2 - 1) - log (1 - σ ^ 2)| ≤ S ∧ |log (1 - σ ^ 2) - 2 * log 2| ≤ S ∧
      |i12HSQKA σ| ≤ S ∧ 0 ≤ i12HSQK2lam ξ σ ∧
      i12HSQK2lam ξ σ ≤ (1 - σ ^ 2) / (ξ ^ 2 - 1) ∧
      (1 - σ ^ 2) / (ξ ^ 2 - σ ^ 2) ≤ i12HSQK2lam ξ σ := by
  intro S
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have l2 : 0 ≤ log 2 := i12HSQK_log_two_nonneg
  have e : log (1 - σ ^ 2) = log (1 - σ) + log (1 + σ) := by
    rw [← log_mul (by linarith [hσ.2]) (by linarith [hσ.1])]; ring_nf
  have p1 : 0 ≤ log (1 + σ) := log_nonneg (by linarith [hσ.1])
  have p2 : log (1 + σ) ≤ log 2 := log_le_log (by linarith [hσ.1]) (by linarith [hσ.2])
  have a1 := neg_abs_le (log (1 - σ))
  have a2 := le_abs_self (log (1 - σ))
  have a3 := abs_nonneg (log σ)
  have a4 := abs_nonneg (log (ξ ^ 2 - 1))
  have a5 := neg_abs_le (log (ξ ^ 2 - 1))
  have a6 := le_abs_self (log (ξ ^ 2 - 1))
  have hA := abs_i12HSQKA_le hσ
  rw [pow_one] at hA
  have hx : 0 < (ξ ^ 2 - σ ^ 2) / (ξ ^ 2 - 1) := by positivity
  have up := log_le_sub_one_of_pos hx
  have lo := one_sub_inv_le_log_of_pos hx
  rw [log_div hu.ne' hq.ne'] at up lo
  have e1 : (ξ ^ 2 - σ ^ 2) / (ξ ^ 2 - 1) - 1 = (1 - σ ^ 2) / (ξ ^ 2 - 1) := by
    field_simp; ring
  have e2 : 1 - ((ξ ^ 2 - σ ^ 2) / (ξ ^ 2 - 1))⁻¹ = (1 - σ ^ 2) / (ξ ^ 2 - σ ^ 2) := by
    field_simp; ring
  have h0 : 0 ≤ (1 - σ ^ 2) / (ξ ^ 2 - σ ^ 2) := by positivity
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, ?_, ?_, ?_⟩
  · rw [e, abs_le]; constructor <;> linarith
  · rw [e, abs_le]; constructor <;> linarith
  · rw [e, abs_le]; constructor <;> linarith
  · unfold i12HSQK2lam; linarith
  · unfold i12HSQK2lam; linarith
  · unfold i12HSQK2lam; linarith

/-- The bound `|σλ + q²σλ/(2t) - q/2| ≤ (1/q + (q + 1)/2) t`. -/
theorem i12HSQK2_P0_le {q t σ l : ℝ} (hq : 0 < q) (ht : 0 < t) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (htσ : 1 - σ ≤ t) (hl1 : t ≤ l * (q + t)) (hl2 : l * q ≤ t) :
    |σ * l + q ^ 2 * σ * l / (2 * t) - q / 2| ≤ (1 / q + (q + 1) / 2) * t := by
  have hl0 : 0 ≤ l := by nlinarith
  have e : σ * l + q ^ 2 * σ * l / (2 * t) - q / 2 =
      (2 * t * σ * l + q ^ 2 * σ * l - q * t) / (2 * t) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * t), div_le_iff₀ (by positivity),
    abs_le]
  have h1 : σ * l * q ≤ σ * t := by nlinarith
  have P1 : q * σ * t ≤ q * σ * (l * (q + t)) :=
    mul_le_mul_of_nonneg_left hl1 (by positivity)
  have P2 : t * (σ * l * q) ≤ t * (σ * t) := mul_le_mul_of_nonneg_left h1 ht.le
  have P3 : t * (q * (1 - σ)) ≤ t * (q * t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htσ hq.le) ht.le
  have P4 : 0 ≤ t ^ 2 * (1 - σ) := mul_nonneg (by positivity) (by linarith)
  have P5 : 0 ≤ t * σ * l := by positivity
  have h4 : 1 / q * t * (2 * t) = 2 * t ^ 2 / q := by field_simp
  have h5 : 0 ≤ 2 * t ^ 2 / q := by positivity
  constructor
  · nlinarith
  · have h3 : σ * l ≤ t / q := by rw [le_div_iff₀ hq]; nlinarith
    have h6 : 2 * t * (σ * l) ≤ 2 * t * (t / q) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : 2 * t * (t / q) = 2 * t ^ 2 / q := by ring
    nlinarith

/-- The log-power bound for `e₂`. -/
theorem abs_i12HSQK2e_le {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    |i12HSQK2e ξ σ| ≤ (84 * (1 / (ξ ^ 2 - 1) + ξ ^ 2 / 2) +
      ((ξ ^ 2 - 1) * ξ ^ 2 + 2) / (ξ ^ 2 - 1) * (84 + 18 / (ξ ^ 2 - 1)) + 48) *
      (|log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|) ^ 2 := by
  obtain ⟨hS1, hlq, hl2, hlt, hL0, hlt2, -, hl0, hlu, hll⟩ := i12HSQK2_facts hξ hσ
  set S := |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|
  set q := ξ ^ 2 - 1 with hqd
  set l := i12HSQK2lam ξ σ with hld
  have hq : 0 < q := by rw [hqd]; nlinarith
  clear_value S q l
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have eu : ξ ^ 2 - σ ^ 2 = q + (1 - σ ^ 2) := by rw [hqd]; ring
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by rw [eu]; linarith
  have hS2 : 1 ≤ S ^ 2 := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  -- T1
  have hP := i12HSQK2_P0_le hq ht hσ.1 hσ.2 (by nlinarith [hσ.1, hσ.2])
    (by rw [eu] at hll; rwa [div_le_iff₀ (by linarith)] at hll)
    (by rwa [le_div_iff₀ hq] at hlu)
  have hW : |48 * σ / (1 - σ ^ 2) - 36 * σ / (ξ ^ 2 - σ ^ 2)| ≤ 84 / (1 - σ ^ 2) := by
    have a1 : 0 ≤ 48 * σ / (1 - σ ^ 2) := by have := hσ.1; positivity
    have a2 : 48 * σ / (1 - σ ^ 2) ≤ 48 / (1 - σ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith [hσ.2]) ht.le
    have a3 : 0 ≤ 36 * σ / (ξ ^ 2 - σ ^ 2) := by have := hσ.1; positivity
    have a4 : 36 * σ / (ξ ^ 2 - σ ^ 2) ≤ 36 / (1 - σ ^ 2) := by
      rw [div_le_div_iff₀ hu ht]; nlinarith [hσ.1, hσ.2]
    have a5 : 84 / (1 - σ ^ 2) = 48 / (1 - σ ^ 2) + 36 / (1 - σ ^ 2) := by ring
    rw [abs_le]; constructor <;> linarith
  have hT1 : |(σ * l + q ^ 2 * σ * l / (2 * (1 - σ ^ 2)) - q / 2) *
      (48 * σ / (1 - σ ^ 2) - 36 * σ / (ξ ^ 2 - σ ^ 2))| ≤ 84 * (1 / q + ξ ^ 2 / 2) * S ^ 2 := by
    rw [abs_mul]
    have e1 : (q + 1) / 2 = ξ ^ 2 / 2 := by rw [hqd]; ring
    rw [e1] at hP
    calc _ ≤ ((1 / q + ξ ^ 2 / 2) * (1 - σ ^ 2)) * (84 / (1 - σ ^ 2)) :=
          mul_le_mul hP hW (abs_nonneg _) (by positivity)
      _ = 84 * (1 / q + ξ ^ 2 / 2) := by field_simp
      _ ≤ 84 * (1 / q + ξ ^ 2 / 2) * S ^ 2 := le_mul_of_one_le_right (by positivity) hS2
  -- T2
  have hF : |(q * ξ ^ 2 - 2 * σ ^ 2) / (ξ ^ 2 - σ ^ 2)| ≤ (q * ξ ^ 2 + 2) / q * S := by
    have hqu : q ≤ ξ ^ 2 - σ ^ 2 := by rw [eu]; linarith
    rw [abs_div, abs_of_pos hu]
    calc _ ≤ (q * ξ ^ 2 + 2) / (ξ ^ 2 - σ ^ 2) := by
          gcongr
          rw [abs_le]; constructor <;> nlinarith [hσ.1, hσ.2, sq_nonneg ξ]
      _ ≤ (q * ξ ^ 2 + 2) / q := by gcongr
      _ ≤ (q * ξ ^ 2 + 2) / q * S := le_mul_of_one_le_right (by positivity) hS1
  have hM : |i12HSQK2M ξ σ| ≤ (84 + 18 / q) * S := by
    have hl' : l ≤ 1 / q := hlu.trans (div_le_div_of_nonneg_right (by nlinarith) hq.le)
    have hlS : 18 * l ≤ 18 / q * S := by
      have : 18 / q ≤ 18 / q * S := le_mul_of_one_le_right (by positivity) hS1
      have : 18 * l ≤ 18 / q := by
        have := mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 18)
        rwa [mul_one_div] at this
      linarith
    have b1 := abs_le.mp hlq
    have b2 := abs_le.mp hlt
    have b3 : 0 ≤ 18 / q * S := by positivity
    have b4 := i12HSQK_log_two_nonneg
    unfold i12HSQK2M
    rw [← hld, ← hqd]
    rw [abs_le]; constructor <;> linarith
  have hT2 := i12HSQK2_abs_mul_le hF hM
  -- T3
  have hT3 : |18 * q * l / (1 - σ ^ 2)| ≤ 18 * S ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 18 := by
          rw [div_le_iff₀ ht]
          have := (le_div_iff₀ hq).mp hlu
          nlinarith
      _ ≤ 18 * S ^ 2 := le_mul_of_one_le_right (by norm_num) hS2
  -- T4
  have hL0' : |log q - log (1 - σ ^ 2)| ≤ 1 * S := by rwa [one_mul]
  have hT4a := i12HSQK2_abs_mul_le hL0' hL0'
  have hT4b := i12HSQK2_abs_mul_le (by rwa [one_mul] : |log (1 - σ ^ 2) - 2 * log 2| ≤ 1 * S)
    hL0'
  have c1 := abs_le.mp hT1
  have c2 := abs_le.mp hT2
  have c3 := abs_le.mp hT3
  have c4 := abs_le.mp hT4a
  have c5 := abs_le.mp hT4b
  unfold i12HSQK2e
  rw [← hld, ← hqd, sq (log q - log (1 - σ ^ 2))]
  rw [abs_le]; constructor <;> linarith


/-- The log-power bound for the reduced integrand `f₂` of `K₂`. -/
theorem abs_i12HSQKf2_le {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    |i12HSQKf2 (ξ ^ 2 - 1) (1 - σ ^ 2)| ≤
      (18 / (ξ ^ 2 - 1) * ((2 + 1 / (ξ ^ 2 - 1)) / (ξ ^ 2 - 1) + 1 +
        2 * (2 + 1 / (ξ ^ 2 - 1)) + 1) + 12 / (ξ ^ 2 - 1) * (2 + 1 / (ξ ^ 2 - 1))) *
      (|log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|) ^ 2 := by
  obtain ⟨hS1, hlq, hl2, -, hL0, hlt2, -, hl0, hlu, -⟩ := i12HSQK2_facts hξ hσ
  have hfq := abs_i12HSQKf_le (q := ξ ^ 2 - 1) (by nlinarith) hσ
  set S := |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)| with hSd
  set q := ξ ^ 2 - 1 with hqd
  have hq : 0 < q := by rw [hqd]; nlinarith
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hB := i12HSQK_B_lam_bounds hq ht
  have eu : q + (1 - σ ^ 2) = ξ ^ 2 - σ ^ 2 := by rw [hqd]; ring
  have el : log (q + (1 - σ ^ 2)) - log q = i12HSQK2lam ξ σ := by
    rw [eu]; rfl
  rw [el] at hB
  set l := i12HSQK2lam ξ σ
  set t := 1 - σ ^ 2 with htd
  clear_value S q l t
  have hS2 : 1 ≤ S ^ 2 := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have ht1 : t ≤ 1 := by rw [htd]; nlinarith
  have hl1 : l ≤ 1 / q := hlu.trans (div_le_div_of_nonneg_right ht1 hq.le)
  set X := (q + t) ^ 2 / t ^ 2 * l - q / t with hXd
  have hX : |X| ≤ (2 + 1 / q) * S := by
    have : t / q ≤ 1 / q := div_le_div_of_nonneg_right ht1 hq.le
    rw [abs_of_pos (by linarith [hB.1])]
    calc X ≤ 2 + 1 / q := by linarith [hB.2]
      _ ≤ (2 + 1 / q) * S := le_mul_of_one_le_right (by positivity) hS1
  -- Y1 = (X + q/t) λ
  have hY1 : |(q + t) ^ 2 / t ^ 2 * l ^ 2| ≤ ((2 + 1 / q) / q + 1) * S ^ 2 := by
    have e : (q + t) ^ 2 / t ^ 2 * l ^ 2 = X * l + q / t * l := by
      rw [hXd]; field_simp; ring
    have a1 : X * l ≤ (2 + 1 / q) * (1 / q) :=
      mul_le_mul (by linarith [hB.2, div_le_div_of_nonneg_right ht1 hq.le]) hl1 hl0
        (by positivity)
    have a2 : q / t * l ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one ht]
      have := (le_div_iff₀ hq).mp hlu; linarith
    have a3 : 0 ≤ X * l := mul_nonneg (by linarith [hB.1]) hl0
    have a4 : 0 ≤ q / t * l := by positivity
    rw [e, abs_of_nonneg (by linarith)]
    calc _ ≤ (2 + 1 / q) * (1 / q) + 1 := by linarith
      _ = ((2 + 1 / q) / q + 1) * 1 := by ring
      _ ≤ ((2 + 1 / q) / q + 1) * S ^ 2 := by gcongr
  have hY2 := i12HSQK2_abs_mul_le (a := 1) (by rwa [one_mul]) hX
  have hY3 := i12HSQK2_abs_mul_le (a := 1) (b := 1) (by rwa [one_mul])
    (by rwa [one_mul] : |log q - log t| ≤ 1 * S)
  have hf : |i12HSQKf q t| ≤ (2 + 1 / q) * S := by
    rw [one_mul, pow_one] at hfq
    have : 1 + 1 / q ≤ (1 + 1 / q) * S := le_mul_of_one_le_right (by positivity) hS1
    have : (2 + 1 / q) * S = S + (1 + 1 / q) * S := by ring
    have := i12HSQK_log_two_nonneg
    linarith
  have hZ := i12HSQK2_abs_mul_le (a := 1) (by rwa [one_mul] : |log t - 2 * log 2| ≤ 1 * S) hf
  have k1 : |18 / q * ((q + t) ^ 2 / t ^ 2 * l ^ 2 + 2 * (log q - log t) * X +
      (log q - log t) ^ 2)| ≤ 18 / q * (((2 + 1 / q) / q + 1 + 2 * (2 + 1 / q) + 1) * S ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 18 / q)]
    gcongr
    have b1 := abs_le.mp hY1
    have b2 := abs_le.mp hY2
    have b3 := abs_le.mp hY3
    rw [abs_le, sq (log q - log t)]; constructor <;> linarith
  have k2 : |12 / q * (log t - 2 * log 2) * i12HSQKf q t| ≤ 12 / q * ((2 + 1 / q) * S ^ 2) := by
    rw [mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 / q)]
    gcongr
    simpa using hZ
  unfold i12HSQKf2
  rw [el, ← hXd]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add k1 k2
    _ = _ := by ring

/-- The log-power bound for the weight-3 kernel `k`. -/
theorem abs_i12HSQK2k_le {ξ σ : ℝ} (hξ : 1 < ξ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    |i12HSQK2k ξ σ| ≤ (216 / (ξ ^ 2 - 1) + 72 / (ξ ^ 2 - 1) ^ 2) *
      (|log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|) ^ 2 := by
  obtain ⟨hS1, hlq, hl2, hlt, -, -, hA, hl0, hlu, -⟩ := i12HSQK2_facts hξ hσ
  set S := |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|
  set q := ξ ^ 2 - 1 with hqd
  set l := i12HSQK2lam ξ σ with hld
  have hq : 0 < q := by rw [hqd]; nlinarith
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have eu : ξ ^ 2 - σ ^ 2 = q + (1 - σ ^ 2) := by rw [hqd]; ring
  have hqu : q ≤ ξ ^ 2 - σ ^ 2 := by rw [eu]; linarith
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by linarith
  clear_value S q l
  have hS0 : 0 ≤ S := by linarith
  have hl1 : l ≤ 1 / q := hlu.trans (div_le_div_of_nonneg_right (by nlinarith) hq.le)
  have b1 : |-48 * l / (1 - σ ^ 2)| ≤ 48 / q * S := by
    have : l / (1 - σ ^ 2) ≤ 1 / q := by
      rw [div_le_iff₀ ht]; have := (le_div_iff₀ hq).mp hlu
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]; linarith
    rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    calc 48 * l / (1 - σ ^ 2) = 48 * (l / (1 - σ ^ 2)) := by ring
      _ ≤ 48 * (1 / q) := by gcongr
      _ = 48 / q * 1 := by ring
      _ ≤ 48 / q * S := by gcongr
  have b2 : |72 * l / (ξ ^ 2 - σ ^ 2)| ≤ 72 / q ^ 2 * S := by
    rw [abs_of_nonneg (by positivity)]
    calc 72 * l / (ξ ^ 2 - σ ^ 2) ≤ 72 * (1 / q) / q := by gcongr
      _ = 72 / q ^ 2 * 1 := by field_simp
      _ ≤ 72 / q ^ 2 * S := by gcongr
  have b3 : |(72 * log q - 48 * log (1 - σ ^ 2) - 48 * log 2) / (ξ ^ 2 - σ ^ 2)| ≤
      168 / q * S := by
    rw [abs_div, abs_of_pos hu]
    have c1 := abs_le.mp hlq
    have c2 := abs_le.mp hlt
    have c3 := i12HSQK_log_two_nonneg
    calc _ ≤ 168 * S / (ξ ^ 2 - σ ^ 2) := by
          gcongr; rw [abs_le]; constructor <;> linarith
      _ ≤ 168 * S / q := by gcongr
      _ = 168 / q * S := by ring
  have hbr : |-48 * l / (1 - σ ^ 2) + 72 * l / (ξ ^ 2 - σ ^ 2) +
      (72 * log q - 48 * log (1 - σ ^ 2) - 48 * log 2) / (ξ ^ 2 - σ ^ 2)| ≤
      (216 / q + 72 / q ^ 2) * S := by
    have c1 := abs_le.mp b1
    have c2 := abs_le.mp b2
    have c3 := abs_le.mp b3
    have e : (216 / q + 72 / q ^ 2) * S = 48 / q * S + 72 / q ^ 2 * S + 168 / q * S := by ring
    rw [e, abs_le]; constructor <;> linarith
  have hAs : |i12HSQKA σ * σ| ≤ 1 * S := by
    rw [abs_mul, abs_of_pos hσ.1, one_mul]
    calc _ ≤ |i12HSQKA σ| * 1 := by gcongr; exact hσ.2.le
      _ ≤ S := by rw [mul_one]; exact hA
  have := i12HSQK2_abs_mul_le hAs hbr
  unfold i12HSQK2k
  rw [← hld, ← hqd]
  calc _ ≤ _ := this
    _ = _ := by ring


/-! ### Integrability and the boundary terms -/

theorem i12HSQK2_S_nonneg (ξ : ℝ) : 0 ≤ |log (ξ ^ 2 - 1)| + 3 * log 2 + 1 := by
  have := i12HSQK_log_two_nonneg; positivity

theorem integrableOn_i12HSQKf2 {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (fun σ => i12HSQKf2 (ξ ^ 2 - 1) (1 - σ ^ 2)) (Ioo 0 1) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  refine integrableOn_Ioo_of_abs_le_logs (i12HSQK2_S_nonneg ξ) (by positivity) 2
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) fun σ hσ => abs_i12HSQKf2_le hξ hσ
  have h1 : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h2 : ξ ^ 2 - 1 + (1 - σ ^ 2) ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h3 : ξ ^ 2 - 1 ≠ 0 := hq.ne'
  unfold i12HSQKf2 i12HSQKf
  fun_prop (disch := first | assumption | exact pow_ne_zero 2 h1)

theorem integrableOn_i12HSQK2e {ξ : ℝ} (hξ : 1 < ξ) : IntegrableOn (i12HSQK2e ξ) (Ioo 0 1) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  refine integrableOn_Ioo_of_abs_le_logs (i12HSQK2_S_nonneg ξ) (by positivity) 2
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) fun σ hσ => abs_i12HSQK2e_le hξ hσ
  have h1 : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h2 : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h3 : ξ ^ 2 - 1 ≠ 0 := hq.ne'
  have h4 : 2 * (1 - σ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero h1
  unfold i12HSQK2e i12HSQK2M i12HSQK2lam
  fun_prop (disch := assumption)

theorem integrableOn_i12HSQK2k {ξ : ℝ} (hξ : 1 < ξ) : IntegrableOn (i12HSQK2k ξ) (Ioo 0 1) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  refine integrableOn_Ioo_of_abs_le_logs (i12HSQK2_S_nonneg ξ) (by positivity) 2
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) fun σ hσ => abs_i12HSQK2k_le hξ hσ
  have h1 : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h2 : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  have h3 : ξ ^ 2 - 1 ≠ 0 := hq.ne'
  have hA := continuousAt_i12HSQKA (σ := σ) (by linarith [hσ.1]) hσ.2
  unfold i12HSQK2k i12HSQK2lam
  fun_prop (disch := assumption)

/-- The boundary value at `σ = 0`. -/
theorem tendsto_i12HSQK2h_zero {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (i12HSQK2h ξ) (𝓝[>] 0) (𝓝 (-((ξ ^ 2 - 1) / 2) * i12HSQK2M ξ 0)) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  have hc : ContinuousAt (i12HSQK2h ξ) 0 := by
    have h1 : (2 : ℝ) * (1 - 0 ^ 2) ≠ 0 := by norm_num
    have h1' : (1 : ℝ) - 0 ^ 2 ≠ 0 := by norm_num
    have h2 : ξ ^ 2 - 0 ^ 2 ≠ 0 := by nlinarith
    have h3 : ξ ^ 2 - 1 ≠ 0 := hq.ne'
    have hA := continuousAt_i12HSQKA (σ := 0) (by norm_num) (by norm_num)
    unfold i12HSQK2h i12HSQKh i12HSQK2M i12HSQK2lam
    fun_prop (disch := assumption)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have e : i12HSQK2h ξ 0 = -((ξ ^ 2 - 1) / 2) * i12HSQK2M ξ 0 := by
    simp [i12HSQK2h, i12HSQKh, i12HSQKA_zero]
  rwa [e] at this

/-- The boundary value at `σ = 1`: `(Q λ - q/2) M → 0`. -/
theorem tendsto_i12HSQK2h_one {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (i12HSQK2h ξ) (𝓝[<] 1) (𝓝 0) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  set q := ξ ^ 2 - 1 with hqd
  set D := 2 * ((1 / q + ξ ^ 2 / 2) + (2 * q + q ^ 2 / 2) / q) * (84 + 18 / q) with hDd
  have hD : 0 ≤ D := by positivity
  have hb : ∀ σ ∈ Ioo (0 : ℝ) 1, |i12HSQK2h ξ σ / (1 - σ)| ≤
      D * (|log q| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|) ^ 2 := by
    intro σ hσ
    obtain ⟨hS1, hlq, hl2, hlt, hL0, hlt2, hA, hl0, hlu, hll⟩ := i12HSQK2_facts hξ hσ
    rw [← hqd] at hlu
    set S := |log q| + 3 * log 2 + 1 + |log σ| + |log (1 - σ)|
    set l := i12HSQK2lam ξ σ with hld
    have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    have h1 : 0 < 1 - σ := by linarith [hσ.2]
    have eu : ξ ^ 2 - σ ^ 2 = q + (1 - σ ^ 2) := by rw [hqd]; ring
    clear_value S l
    have hS0 : 0 ≤ S := by linarith
    have hP := i12HSQK2_P0_le hq ht hσ.1 hσ.2 (by nlinarith [hσ.1, hσ.2])
      (by rw [eu] at hll; rwa [div_le_iff₀ (by linarith)] at hll)
      (by rwa [le_div_iff₀ hq] at hlu)
    have hAl : |i12HSQKA σ * l| ≤ S * (1 - σ ^ 2) / q := by
      rw [abs_mul, abs_of_nonneg hl0]
      calc _ ≤ S * ((1 - σ ^ 2) / q) := mul_le_mul hA hlu hl0 hS0
        _ = _ := by ring
    -- the M bound, as in `abs_i12HSQK2e_le`
    have hM : |i12HSQK2M ξ σ| ≤ (84 + 18 / q) * S := by
      have hl' : l ≤ 1 / q := hlu.trans (div_le_div_of_nonneg_right (by nlinarith) hq.le)
      have : 18 * l ≤ 18 / q * S := by
        have a := mul_le_mul_of_nonneg_left hl' (by norm_num : (0 : ℝ) ≤ 18)
        rw [mul_one_div] at a
        have : 18 / q ≤ 18 / q * S := le_mul_of_one_le_right (by positivity) hS1
        linarith
      have b1 := abs_le.mp hlq
      have b2 := abs_le.mp hlt
      have b3 : 0 ≤ 18 / q * S := by positivity
      have b4 := i12HSQK_log_two_nonneg
      unfold i12HSQK2M
      rw [← hld, ← hqd, abs_le]; constructor <;> linarith
    have ehh : i12HSQKh ξ σ - q / 2 = (σ * l + q ^ 2 * σ * l / (2 * (1 - σ ^ 2)) - q / 2) +
        (2 * q + q ^ 2 / 2) * (i12HSQKA σ * l) := by
      rw [hld, hqd]; unfold i12HSQKh i12HSQK2lam; ring
    have hH : |i12HSQKh ξ σ - q / 2| ≤
        ((1 / q + ξ ^ 2 / 2) + (2 * q + q ^ 2 / 2) / q) * S * (1 - σ ^ 2) := by
      rw [ehh]
      have e1 : (q + 1) / 2 = ξ ^ 2 / 2 := by rw [hqd]; ring
      rw [e1] at hP
      have c0 : 0 ≤ 2 * q + q ^ 2 / 2 := by positivity
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ (1 / q + ξ ^ 2 / 2) * (1 - σ ^ 2) + (2 * q + q ^ 2 / 2) * (S * (1 - σ ^ 2) / q) := by
          rw [abs_mul, abs_of_nonneg c0]; gcongr
        _ ≤ (1 / q + ξ ^ 2 / 2) * (1 - σ ^ 2) * S +
            (2 * q + q ^ 2 / 2) * (S * (1 - σ ^ 2) / q) := by
          have := le_mul_of_one_le_right
            (by positivity : (0 : ℝ) ≤ (1 / q + ξ ^ 2 / 2) * (1 - σ ^ 2)) hS1
          linarith
        _ = _ := by field_simp
    have e2 : (1 - σ ^ 2) / (1 - σ) = 1 + σ := by field_simp; ring
    unfold i12HSQK2h
    rw [mul_div_right_comm, abs_mul, abs_div, abs_of_pos h1]
    calc _ ≤ ((1 / q + ξ ^ 2 / 2) + (2 * q + q ^ 2 / 2) / q) * S * (1 - σ ^ 2) / (1 - σ) *
          ((84 + 18 / q) * S) := by gcongr
      _ = ((1 / q + ξ ^ 2 / 2) + (2 * q + q ^ 2 / 2) / q) * (1 + σ) * (84 + 18 / q) * S ^ 2 := by
          rw [mul_div_assoc, e2]; ring
      _ ≤ ((1 / q + ξ ^ 2 / 2) + (2 * q + q ^ 2 / 2) / q) * 2 * (84 + 18 / q) * S ^ 2 := by
          gcongr; linarith [hσ.2]
      _ = D * S ^ 2 := by rw [hDd]; ring
  have := tendsto_one_sub_mul_of_abs_le_logs (i12HSQK2_S_nonneg ξ) hD 2 hb
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
  have h1 : 1 - σ ≠ 0 := by linarith [hσ.2]
  field_simp

/-- **`K₂` after the integration by parts:**
`q ∫₀¹ f₂ = ∫₀¹ e₂ + q(ξ² + 3)/2 ∫₀¹ k + (q/2) M(0)`, `q = ξ² - 1`. -/
theorem integral_i12HSQKf2_eq {ξ : ℝ} (hξ : 1 < ξ) :
    (ξ ^ 2 - 1) * ∫ σ in Ioo (0 : ℝ) 1, i12HSQKf2 (ξ ^ 2 - 1) (1 - σ ^ 2) =
      (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2e ξ σ) +
        (ξ ^ 2 - 1) * (ξ ^ 2 + 3) / 2 * (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2k ξ σ) +
        (ξ ^ 2 - 1) / 2 * i12HSQK2M ξ 0 := by
  set c := (ξ ^ 2 - 1) * (ξ ^ 2 + 3) / 2
  have hfi := (integrableOn_i12HSQKf2 hξ).const_mul (ξ ^ 2 - 1)
  have hki : IntegrableOn (fun σ => i12HSQK2e ξ σ + c * i12HSQK2k ξ σ) (Ioo 0 1) :=
    (integrableOn_i12HSQK2e hξ).add ((integrableOn_i12HSQK2k hξ).const_mul c)
  have key := setIntegral_Ioo_eq_add_of_eq_add_deriv
    (f := fun σ => (ξ ^ 2 - 1) * i12HSQKf2 (ξ ^ 2 - 1) (1 - σ ^ 2))
    (k := fun σ => i12HSQK2e ξ σ + c * i12HSQK2k ξ σ) (h := i12HSQK2h ξ)
    (h' := fun σ => (ξ ^ 2 - 1) * i12HSQKf2 (ξ ^ 2 - 1) (1 - σ ^ 2) -
      (i12HSQK2e ξ σ + c * i12HSQK2k ξ σ)) zero_lt_one (fun σ _ => by ring) hki
    (fun σ hσ => (hasDerivAt_i12HSQK2h hξ hσ).congr_deriv (by ring))
    (by exact hfi.sub hki) (tendsto_i12HSQK2h_zero hξ) (tendsto_i12HSQK2h_one hξ)
  rw [integral_const_mul] at key
  rw [key, integral_add (integrableOn_i12HSQK2e hξ) ((integrableOn_i12HSQK2k hξ).const_mul c),
    integral_const_mul]
  ring

end QED.ThreeLoopD
