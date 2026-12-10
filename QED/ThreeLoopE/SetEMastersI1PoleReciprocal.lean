/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reciprocal form of the simple outside photon moment

The real dilogarithm reciprocity identity allows the argument coming
from a vanishing negative root to be written in terms of its reciprocal.
The resulting formula has only one product involving the diverging
logarithm of the root.
-/

public section

open Set Real
open QED.TwoLoop.UnitXClose (dilogI dilogKer hasDerivAt_dilogI hasDerivAt_dilogI_of_ne)

namespace QED.ThreeLoopE

/-- Reciprocity for the real dilogarithm evaluated on the complementary ratio. -/
theorem i1Dilog_one_sub_reciprocal {x : ℝ} (hx : 0 < x) :
    dilogI (1-x) + dilogI (1-1/x) = -(log x)^2/2 := by
  let f (z : ℝ) := dilogI (1-z) + dilogI (1-1/z) + (log z)^2/2
  have hd (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) : HasDerivAt f 0 z := by
    have hz' : 0 < z := hz
    have h₁ : HasDerivAt (fun z : ℝ => 1-z) (-1) z := (hasDerivAt_id' z).const_sub 1
    have h₂ : HasDerivAt (fun z : ℝ => 1-1/z) (1/z^2) z := by
      have H := ((hasDerivAt_const z (1 : ℝ)).fun_div (hasDerivAt_id' z) hz'.ne').const_sub 1
      refine H.congr_deriv ?_
      ring
    have hp : 1-z < 1 := by linarith
    have hq : 1-1/z < 1 := sub_lt_self _ (one_div_pos.mpr hz')
    have hl := ((hasDerivAt_log hz'.ne').pow 2).div_const 2
    by_cases h : z = 1
    · subst z
      refine (((hasDerivAt_dilogI hp).comp 1 h₁).add
        ((hasDerivAt_dilogI hq).comp 1 h₂) |>.add hl).congr_deriv ?_
      simp [dilogKer]
    · have hp' : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hq' : 1-1/z ≠ 0 := by
        intro H
        have E := (div_eq_iff hz'.ne').mp (sub_eq_zero.mp H).symm
        exact h (by linarith)
      refine (((hasDerivAt_dilogI_of_ne hp hp').comp z h₁).add
        ((hasDerivAt_dilogI_of_ne hq hq').comp z h₂) |>.add hl).congr_deriv ?_
      rw [show 1-(1-z) = z by ring, show 1-(1-1/z) = 1/z by ring,
        log_div one_ne_zero hz'.ne', log_one, zero_sub]
      field_simp [hz'.ne', h, hp', hq']
      ring
  have H := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) (show x ∈ Ioi (0 : ℝ) from hx)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) from zero_lt_one)
  change f x = f 1 at H
  simp only [f, sub_self, div_one, QED.TwoLoop.UnitXClose.dilogI_zero, log_one,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at H
  linarith

/-- Simple outside moment written with the product of slope and pole divided by the intercept. -/
theorem i1LastPoleMoment_simple_reciprocal {p s R : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hR : 0 < R) :
    i1LastPoleMoment p s (-R) 1 0 =
      -log s*log R + log (s/p)^2/2 + dilogI (1-p*R/s) := by
  have hd := i1Dilog_one_sub_reciprocal (x := s/(p*R)) (by positivity)
  have he : 1/(s/(p*R)) = p*R/s := by field_simp
  have hf : -((s+p*(-R))/(p*R)) = 1-s/(p*R) := by
    field_simp
    ring
  rw [he] at hd
  simp only [i1LastPoleMoment, hp.ne', ite_false, zero_mul, one_mul, add_zero, zero_sub,
    neg_neg, i1ThirdReciprocalPrim, hf]
  rw [log_div hs.ne' (mul_ne_zero hp.ne' hR.ne'), log_mul hp.ne' hR.ne'] at hd
  rw [log_div hs.ne' hp.ne']
  linarith only [hd]

end QED.ThreeLoopE
