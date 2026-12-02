/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowAffine
public import QED.ThreeLoopD.SetDMastersI2P2UlMovingSingleton
public import QED.Polylog.HPLBasic
import QED.Polylog.HPLLowWeight

/-!
# Logarithms in the affine lower angular coordinate

The simplex logarithms become linear combinations of the five
single-letter primitives and constants in the angular coordinate.
-/

public section

open Set Real QED.Polylog.HPL

namespace QED.ThreeLoopD

theorem i2P2Ul_low_affine_logs {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    let l := i2P2Ul_lowL t
    let r := i2P2Ul_lowR t
    let q := i2P2Ul_lowQ t
    let d := i2P2Ul_lowWidth t
    let u := i2P2Ul_lowU t v
    let p := i2P2Ul_lowP t v
    log (u*p) = log q ∧
    log (1-u) = log r+i2P2Ul_moveG [.right] t v ∧
    log (1-p) = log l+i2P2Ul_moveG [.mid] t v-i2P2Ul_moveG [.left] t v ∧
    log (i2P2Ul_lowResidual t v) =
      log (d^2/l)+i2P2Ul_moveG [.zero] t v+i2P2Ul_moveG [.one] t v-
        i2P2Ul_moveG [.left] t v := by
  let l := i2P2Ul_lowL t
  let r := i2P2Ul_lowR t
  let d := i2P2Ul_lowWidth t
  have hd : 0 < d := i2P2Ul_lowWidth_pos ht
  obtain ⟨hl,hlr,_,_,_⟩ := i2P2Ul_low_endpoints ht
  have hl' : 0 < l := hl
  have hr : 0 < r := hl.trans hlr
  obtain ⟨hu,_,_⟩ := i2P2Ul_low_affine_positive ht hv
  obtain ⟨_,eB,eP,eR⟩ := i2P2Ul_low_affine_factors ht v hu.ne'
  obtain ⟨hleft,hmid,hright⟩ := i2P2Ul_letter_order ht
  have a : 0 < 1-v/i2P2Ul_letter .left t := by
    linarith [div_neg_of_pos_of_neg hv.1 (hleft.trans hmid)]
  have b : 0 < 1-v/i2P2Ul_letter .mid t := by
    linarith [div_neg_of_pos_of_neg hv.1 hmid]
  have c : 0 < 1-v/i2P2Ul_letter .right t := by
    exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hright)).2 (hv.2.trans hright))
  have p := sub_pos.mpr hv.2
  have hD : 0 < d^2/l := div_pos (sq_pos_of_pos hd) hl'
  have ea := i2P2Ul_moveG_singleton (a := .left) (by decide) ht hv
  have eb := i2P2Ul_moveG_singleton (a := .mid) (by decide) ht hv
  have ec := i2P2Ul_moveG_singleton (a := .right) (by decide) ht hv
  have e1 := i2P2Ul_moveG_singleton (a := .one) (by decide) ht hv
  rw [show i2P2Ul_letter .one t = 1 from rfl,div_one] at e1
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [i2P2Ul_lowP,mul_div_cancel₀ _ hu.ne']
  · rw [eB,ec,log_mul hr.ne' c.ne']
  · rw [eP,ea,eb,log_div (mul_pos hl' b).ne' a.ne',log_mul hl'.ne' b.ne']
  · rw [eR,ea,e1,i2P2Ul_moveG_zero_letter,log_div
      (mul_pos (mul_pos hD hv.1) p).ne' a.ne',log_mul (mul_pos hD hv.1).ne' p.ne',
      log_mul hD.ne' hv.1.ne']

theorem i2P2Ul_low_const_logs {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let h₀ := hpl [.zero] t
    let h₁ := hpl [.one] t
    let hₘ := hpl [.negOne] t
    log (i2P2Ul_lowQ t) = h₀-2*hₘ ∧
    log (i2P2Ul_lowR t) = -hₘ ∧
    log (i2P2Ul_lowL t) = h₀-hₘ ∧
    log (i2P2Ul_lowWidth t^2/i2P2Ul_lowL t) = -2*h₁-h₀-hₘ := by
  have h := sub_pos.mpr ht.2
  have h' : 0 < 1+t := by linarith [ht.1]
  have hD : i2P2Ul_lowWidth t = (1-t)/(1+t) := by
    unfold i2P2Ul_lowWidth i2P2Ul_lowL i2P2Ul_lowR
    rw [sub_div]
  dsimp only
  rw [hpl_zero t,hpl_one ht,hpl_negOne ht,hD]
  simp only [i2P2Ul_lowQ,i2P2Ul_lowR,i2P2Ul_lowL]
  refine ⟨?_,?_,?_,?_⟩
  · rw [log_div ht.1.ne' (pow_ne_zero 2 h'.ne'),log_pow]
    norm_num
  · rw [one_div,log_inv]
  · exact log_div ht.1.ne' h'.ne'
  · rw [show (((1-t)/(1+t))^2)/(t/(1+t)) = (1-t)^2/(t*(1+t)) by
      field_simp [ht.1.ne',h'.ne'], log_div (pow_ne_zero 2 h.ne') (mul_ne_zero ht.1.ne' h'.ne'),
      log_mul ht.1.ne' h'.ne',log_pow]
    push_cast
    ring

end QED.ThreeLoopD
