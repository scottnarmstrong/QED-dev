/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rational moving letters in the lower angular integral

After mapping the low-branch interval affinely to the unit interval,
three poles move outside the integration interval. The fixed poles
are at zero and one.
-/

public section

open Set Real

namespace QED.ThreeLoopD

/-- Letters for the lower angular hyperlogarithms. -/
inductive I2UlLetter
  | zero
  | one
  | left
  | mid
  | right
  deriving DecidableEq

/-- The pole of the logarithmic differential in the angular coordinate. -/
@[expose] noncomputable def i2P2Ul_letter (a : I2UlLetter) (t : ℝ) : ℝ :=
  match a with
  | .zero => 0
  | .one => 1
  | .left => -t/(1-t)
  | .mid => -t^2/((1+t)*(1-t))
  | .right => 1/(1-t)

/-- Parameter derivative of the moving pole. -/
@[expose] noncomputable def i2P2Ul_letterDeriv (a : I2UlLetter) (t : ℝ) : ℝ :=
  match a with
  | .zero => 0
  | .one => 0
  | .left => -1/(1-t)^2
  | .mid => -2*t/((1+t)*(1-t))^2
  | .right => 1/(1-t)^2

/-- Angular kernel associated with a moving or fixed letter. -/
@[expose] noncomputable def i2P2Ul_moveKer (a : I2UlLetter) (t v : ℝ) : ℝ :=
  (v-i2P2Ul_letter a t)⁻¹

/-- Partial derivative in the rationalizing parameter. -/
@[expose] noncomputable def i2P2Ul_moveKerDeriv (a : I2UlLetter) (t v : ℝ) : ℝ :=
  i2P2Ul_letterDeriv a t*(i2P2Ul_moveKer a t v)^2

/-- The left and middle poles are negative, with the left pole farther away. -/
theorem i2P2Ul_letter_order {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_letter .left t < i2P2Ul_letter .mid t ∧
    i2P2Ul_letter .mid t < 0 ∧ 1 < i2P2Ul_letter .right t := by
  have ht1 := sub_pos.mpr ht.2
  have ht2 : 0 < 1+t := by linarith [ht.1]
  have h := mul_pos ht2 ht1
  simp only [i2P2Ul_letter]
  refine ⟨?_,div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht.1)) h,
    (one_lt_div ht1).2 (by linarith [ht.1])⟩
  apply (lt_div_iff₀ h).2
  rw [show -t/(1-t)*((1+t)*(1-t)) = -t*(1+t) by field_simp]
  nlinarith [ht.1]

theorem i2P2Ul_letter_ne {a b : I2UlLetter} (hab : a ≠ b) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) : i2P2Ul_letter a t ≠ i2P2Ul_letter b t := by
  obtain ⟨hl,hm,hr⟩ := i2P2Ul_letter_order ht
  cases a <;> cases b <;> simp only [i2P2Ul_letter] at hl hm hr ⊢ <;>
    first | exact (hab rfl).elim | intro h; linarith

theorem i2P2Ul_moveKer_ne {a : I2UlLetter} {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) : v-i2P2Ul_letter a t ≠ 0 := by
  obtain ⟨hl,hm,hr⟩ := i2P2Ul_letter_order ht
  cases a <;> simp only [i2P2Ul_letter] at hl hm hr ⊢ <;>
    intro h <;> linarith [hv.1,hv.2]

theorem hasDerivAt_i2P2Ul_letter (a : I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (i2P2Ul_letter a) (i2P2Ul_letterDeriv a t) t := by
  have hp := sub_pos.mpr ht.2
  have hq : 0 < 1+t := by linarith [ht.1]
  have u := hasDerivAt_id' t
  have hd : HasDerivAt (fun x : ℝ => 1-x) (-1) t := u.const_sub 1
  have ha : HasDerivAt (fun x : ℝ => 1+x) 1 t := u.const_add 1
  cases a
  case zero => exact hasDerivAt_const _ _
  case one => exact hasDerivAt_const _ _
  case left =>
    refine (u.neg.div hd hp.ne').congr_deriv ?_
    unfold i2P2Ul_letterDeriv
    simp only [Pi.neg_apply]
    field_simp [hp.ne']
    ring
  case mid =>
    refine ((HasDerivAt.neg (u.pow 2)).div (ha.mul hd) (mul_ne_zero hq.ne' hp.ne')).congr_deriv ?_
    unfold i2P2Ul_letterDeriv
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp [hp.ne',hq.ne']
    ring
  case right =>
    refine ((hasDerivAt_const t (1:ℝ)).div hd hp.ne').congr_deriv ?_
    simp [i2P2Ul_letterDeriv]

theorem hasDerivAt_i2P2Ul_moveKer (a : I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => i2P2Ul_moveKer a x v) (i2P2Ul_moveKerDeriv a t v) t := by
  have hd : HasDerivAt (fun x => v-i2P2Ul_letter a x) (-i2P2Ul_letterDeriv a t) t :=
    (hasDerivAt_i2P2Ul_letter a ht).const_sub v
  have h := hd.inv (i2P2Ul_moveKer_ne ht hv)
  refine h.congr_deriv ?_
  unfold i2P2Ul_moveKerDeriv i2P2Ul_moveKer
  rw [neg_neg, inv_pow, div_eq_mul_inv]

/-- External kernels are uniformly small as the moving poles tend to infinity. -/
theorem i2P2Ul_moveKer_ext_bound {a : I2UlLetter} (h0 : a ≠ .zero) (h1 : a ≠ .one)
    {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    |i2P2Ul_moveKer a t v| ≤ 2*(1-t)/t^2 := by
  have ht0 := ht.1
  have hp := sub_pos.mpr ht.2
  have hq : 0 < 1+t := by linarith
  have he : 0 < 2*(1-t)/t^2 := div_pos (mul_pos two_pos hp) (sq_pos_of_pos ht0)
  have hlo : t^2/(2*(1-t)) ≤ t/(1-t) := by
    rw [div_le_div_iff₀ (mul_pos two_pos hp) hp]
    nlinarith [mul_nonneg (mul_nonneg ht0.le hp.le) hp.le, mul_nonneg ht0.le hp.le]
  have hmi : t^2/(2*(1-t)) ≤ t^2/((1+t)*(1-t)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hq hp)
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hp.le
  have hh : t^2/(2*(1-t)) ≤ |v-i2P2Ul_letter a t| := by
    cases a
    case zero => exact (h0 rfl).elim
    case one => exact (h1 rfl).elim
    case left =>
      simp only [i2P2Ul_letter]
      rw [neg_div,sub_neg_eq_add,abs_of_nonneg (add_nonneg hv.1 (div_nonneg ht0.le hp.le))]
      exact hlo.trans (le_add_of_nonneg_left hv.1)
    case mid =>
      simp only [i2P2Ul_letter]
      rw [neg_div, sub_neg_eq_add,
        abs_of_nonneg (add_nonneg hv.1 (div_nonneg (sq_nonneg t) (mul_pos hq hp).le))]
      exact hmi.trans (le_add_of_nonneg_left hv.1)
    case right =>
      simp only [i2P2Ul_letter]
      have hR : v ≤ 1/(1-t) :=
        hv.2.trans ((one_le_div hp).2 (by linarith))
      rw [abs_of_nonpos (sub_nonpos.mpr hR), neg_sub]
      have hE : t/(1-t) = 1/(1-t)-1 := by field_simp; ring
      rw [hE] at hlo
      exact hlo.trans (sub_le_sub_left hv.2 _)
  unfold i2P2Ul_moveKer
  rw [abs_inv, ← inv_div]
  exact inv_anti₀ (div_pos (sq_pos_of_pos ht0) (mul_pos two_pos hp)) hh

theorem i2P2Ul_moveKer_fixed {t v : ℝ} :
    i2P2Ul_moveKer .zero t v = 1/v ∧
    i2P2Ul_moveKer .one t v = -(1/(1-v)) := by
  simp only [i2P2Ul_moveKer,i2P2Ul_letter,sub_zero,one_div, ← inv_neg,neg_sub,true_and]

end QED.ThreeLoopD
