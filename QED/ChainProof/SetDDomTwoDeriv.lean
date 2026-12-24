/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomTwoBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Monomials in the derivatives of the two-loop kernel

Cauchy's estimate on the box of `QED/ChainProof/SetDDomTwoBound.lean`, with the powers of the
energy absorbed into half of the exponential.
-/

public section

open Complex

namespace QED.ChainProof.SetDModel

/-- The constant of the derivative bound. -/
@[expose] noncomputable def domTwoConst : ℝ := (288 * 18) ^ 9 * Real.exp 1

/-- The weight of an exponent in the first loop. -/
@[expose] def domFirst (e : Fin 11 → ℕ) : ℕ := 2 * e 0 + (e 2 + e 3)

/-- The weight of an exponent in the second loop. -/
@[expose] def domSecond (e : Fin 11 → ℕ) : ℕ := 2 * e 1 + (e 2 + e 4)

namespace DomShape

variable (p : DomShape)

private theorem power_le : (1 + p.energy) ^ 9 ≤ 18 ^ 9 * Real.exp (p.energy / 2) := by
  have h := p.energy_nonneg
  have h1 : 1 + p.energy ≤ 18 * Real.exp (p.energy / 18) := by
    linarith [Real.add_one_le_exp (p.energy / 18)]
  refine (pow_le_pow_left₀ (by linarith) h1 9).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private theorem ratio_le (h : Fin 5) :
    9 / p.radius h ≤ 288 * p.width ^ 2 * (p.scale h)⁻¹ := by
  have h1 := p.scale_pos h
  have hw := p.one_le_width
  have h0 : 0 < p.width := by linarith
  have h2 : p.width ^ (![2, 2, 2, 1, 1] h : ℕ) ≤ p.width ^ 2 := by
    refine pow_le_pow_right₀ hw ?_
    fin_cases h <;> simp
  have e : 9 / p.radius h = 288 * p.width ^ (![2, 2, 2, 1, 1] h : ℕ) * (p.scale h)⁻¹ := by
    rw [radius]
    field_simp
    ring
  rw [e]
  gcongr

private theorem log_scale : (Real.log (p.scale 0) = Real.log p.a) ∧
    (Real.log (p.scale 1) = Real.log p.s) ∧
    (Real.log (p.scale 2) = (Real.log p.a + Real.log p.s) / 2) ∧
    (Real.log (p.scale 3) = Real.log p.a / 2) ∧ (Real.log (p.scale 4) = Real.log p.s / 2) := by
  have ha := p.ha
  have hs := p.s_pos
  refine ⟨rfl, rfl, ?_, Real.log_sqrt ha.le, Real.log_sqrt hs.le⟩
  change Real.log (√p.a * √p.s) = _
  rw [Real.log_mul (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hs).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hs.le]
  ring

private theorem scale_prod (e : Fin 11 → ℕ) :
    ∏ h : Fin 5, (p.scale h)⁻¹ ^ e (Fin.castAdd 6 h) =
      Real.exp (-(domFirst e / 2 * Real.log p.a) - domSecond e / 2 * Real.log p.s) := by
  have h (k : Fin 5) (n : ℕ) : (p.scale k)⁻¹ ^ n = Real.exp (-(n * Real.log (p.scale k))) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (p.scale_pos k), inv_pow]
  simp only [h]
  rw [← Real.exp_sum, Fin.sum_univ_five]
  obtain ⟨h0, h1, h2, h3, h4⟩ := p.log_scale
  rw [h0, h1, h2, h3, h4]
  congr 1
  simp only [domFirst, domSecond]
  push_cast
  change -((e 0 : ℝ) * _) + -((e 1 : ℝ) * _) + -((e 2 : ℝ) * _) + -((e 3 : ℝ) * _) +
    -((e 4 : ℝ) * _) = _
  ring

/-- The bound for a monomial in the derivatives and coefficients. -/
theorem act_le (H : ℂ) (c : Fin 6 → ℂ) (e : Fin 11 → ℕ)
    (he : ∑ h : Fin 5, e (Fin.castAdd 6 h) ≤ 9) :
    ‖(domAct c (domPower e) (domTwo H)).1 p.point‖ ≤
      (∏ k : Fin 6, ‖c k‖ ^ e (Fin.natAdd 5 k)) * (domTwoConst * Real.exp (6 * ‖H‖) *
        Real.exp (-H.re * (Real.log p.a + Real.log p.s) - domFirst e / 2 * Real.log p.a -
          domSecond e / 2 * Real.log p.s - p.energy / 2)) := by
  have h1 := norm_domAct_power_le (N := 9) (by norm_num) p.radius_pos
    (fun q hq => (p.domTwo_box hq H).1) (domTwo H) (fun q hq => (p.domTwo_box hq H).2) c e
    (by exact_mod_cast he)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hw := p.one_le_width
  have h2 : ∏ h : Fin 5, (9 / p.radius h) ^ e (Fin.castAdd 6 h) ≤
      (288 * p.width ^ 2) ^ 9 *
        Real.exp (-(domFirst e / 2 * Real.log p.a) - domSecond e / 2 * Real.log p.s) := by
    rw [← p.scale_prod e]
    have h0 (h : Fin 5) : 0 ≤ 9 / p.radius h := div_nonneg (by norm_num) (p.radius_pos h).le
    calc ∏ h : Fin 5, (9 / p.radius h) ^ e (Fin.castAdd 6 h)
        ≤ ∏ h : Fin 5, (288 * p.width ^ 2 * (p.scale h)⁻¹) ^ e (Fin.castAdd 6 h) :=
          Finset.prod_le_prod₀ (fun h _ => pow_nonneg (h0 h) _)
            fun h _ => pow_le_pow_left₀ (h0 h) (p.ratio_le h) _
      _ = (288 * p.width ^ 2) ^ (∑ h : Fin 5, e (Fin.castAdd 6 h)) *
          ∏ h : Fin 5, (p.scale h)⁻¹ ^ e (Fin.castAdd 6 h) := by
          simp only [mul_pow (288 * p.width ^ 2)]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by nlinarith) he)
          (Finset.prod_nonneg fun h _ => pow_nonneg (inv_nonneg.mpr (p.scale_pos h).le) _)
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
  have h3 : (288 * p.width ^ 2) ^ 9 ≤ (288 * 18) ^ 9 * Real.exp (p.energy / 2) := by
    rw [mul_pow, p.width_sq, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left p.power_le (by norm_num)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [Real.log_mul p.ha.ne' p.s_pos.ne', domTwoConst]
  have e1 (A B C D K : ℝ) : Real.exp A * (K * Real.exp B * Real.exp C) =
      K * Real.exp (A + B + C) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have e2 (A B C K : ℝ) : K * Real.exp A * Real.exp B * Real.exp C =
      K * Real.exp (A + B + C) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [e1 _ _ _ 0, e2]
  congr 2
  ring

end DomShape

end QED.ChainProof.SetDModel
