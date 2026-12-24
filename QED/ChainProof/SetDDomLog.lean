/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomFace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The margin on the face

The rows of the margin certificates hold for the logarithms of the face parameters, with
`t = log T` and `T` the quantity in the exponential.
-/

public section

namespace QED.ChainProof.SetDModel

/-- The quantity controlled by the exponential. -/
@[expose] noncomputable def domT (z : Fin 9 → ℝ) : ℝ :=
  3 + domSigma z + z 3 ^ 2 / domA z + z 4 ^ 2 / (domB z + domC z)

/-- The logarithmic ratios in the closed loop. -/
@[expose] noncomputable def domRatio (z : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  Real.log (z i) - Real.log (domSigma z)

/-- The total size of the logarithms. -/
@[expose] noncomputable def domSize (z : Fin 9 → ℝ) : ℝ :=
  |Real.log (z 0)| + |Real.log (z 1)| + |Real.log (z 2)| + |Real.log (z 3)| + |Real.log (z 4)| +
    |Real.log (z 5)| + |Real.log (z 6)| + |Real.log (z 7)|

variable {z : Fin 9 → ℝ} (hz : z ∈ domFace)

theorem domLogSize_eq (z : Fin 9 → ℝ) : domLogSize (domLogs z) (Real.log (domSigma z))
    (domRatio z 5) (domRatio z 6) (domRatio z 7) = domSize z := by
  unfold domLogSize domRatio domSize
  simp only [add_sub_cancel]
  rfl

include hz

theorem domABC_pos : 0 < domA z ∧ 0 < domB z ∧ 0 < domC z := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
  have := domSigma_pos hz
  exact ⟨by unfold domA; positivity, by unfold domB; positivity, by unfold domC; positivity⟩

theorem domT_facts : 3 ≤ domT z ∧ domSigma z ≤ domT z ∧ z 3 ^ 2 / domA z ≤ domT z ∧
    z 4 ^ 2 / (domB z + domC z) ≤ domT z := by
  obtain ⟨hA, hB, hC⟩ := domABC_pos hz
  have hs := domSigma_pos hz
  have h1 : 0 ≤ z 3 ^ 2 / domA z := by positivity
  have h2 : 0 ≤ z 4 ^ 2 / (domB z + domC z) := by positivity
  unfold domT
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem domLogT_pos : 0 ≤ Real.log (domT z) := Real.log_nonneg (by linarith [(domT_facts hz).1])

omit hz in
private theorem ratio_nonpos {i : Fin 9} (hi : 0 < z i) (h : z i ≤ domSigma z) :
    domRatio z i ≤ 0 := sub_nonpos.mpr (Real.log_le_log hi h)

theorem domRatio_nonpos : domRatio z 5 ≤ 0 ∧ domRatio z 6 ≤ 0 ∧ domRatio z 7 ≤ 0 := by
  obtain ⟨-, -, -, -, -, h5, h6, h7⟩ := domFace_pos hz
  have e := domSigma_face hz
  exact ⟨ratio_nonpos h5 (by linarith), ratio_nonpos h6 (by linarith),
    ratio_nonpos h7 (by linarith)⟩

/-- One of the closed-loop ratios is at least one third. -/
theorem domRatio_case : -domRatio z 5 ≤ Real.log (domT z) ∨ -domRatio z 6 ≤ Real.log (domT z) ∨
    -domRatio z 7 ≤ Real.log (domT z) := by
  obtain ⟨-, -, -, -, -, h5, h6, h7⟩ := domFace_pos hz
  have hs := domSigma_pos hz
  have e := domSigma_face hz
  have h3 := (domT_facts hz).1
  have key {i : Fin 9} (hi : 0 < z i) (h : domSigma z ≤ 3 * z i) :
      -domRatio z i ≤ Real.log (domT z) := by
    rw [domRatio, neg_sub, sub_le_iff_le_add, ← Real.log_mul (by linarith) hi.ne']
    exact Real.log_le_log hs (h.trans (mul_le_mul_of_nonneg_right h3 hi.le))
  by_contra hn
  push Not at hn
  obtain ⟨n5, n6, n7⟩ := hn
  have m5 := lt_of_not_ge fun h => absurd (key h5 h) (not_le.mpr n5)
  have m6 := lt_of_not_ge fun h => absurd (key h6 h) (not_le.mpr n6)
  have m7 := lt_of_not_ge fun h => absurd (key h7 h) (not_le.mpr n7)
  linarith

private theorem log_prod_ratio {i j : Fin 9} (hi : 0 < z i) (hj : 0 < z j) :
    Real.log (domSigma z) + domRatio z i + domRatio z j =
      Real.log (z i * z j / domSigma z) := by
  have hs := domSigma_pos hz
  rw [Real.log_div (mul_pos hi hj).ne' hs.ne', Real.log_mul hi.ne' hj.ne', domRatio, domRatio]
  ring

/-- All rows of the certificates hold. -/
theorem domRows_le (hc : domC z ≤ domA z) : ∀ r ∈ domRows, domRowEval r
    (domLogPoint (domLogs z) (Real.log (domA z)) (Real.log (domB z + domC z))
      (Real.log (domSigma z)) (domRatio z 5) (domRatio z 6) (domRatio z 7)) ≤
      Real.log (domT z) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
  have hs := domSigma_pos hz
  obtain ⟨hA, hB, hC⟩ := domABC_pos hz
  obtain ⟨t0, t1, t2, t3⟩ := domT_facts hz
  have ht := domLogT_pos hz
  obtain ⟨n5, n6, n7⟩ := domRatio_nonpos hz
  have p56 : 0 < z 5 * z 6 / domSigma z := by positivity
  have p57 : 0 < z 5 * z 7 / domSigma z := by positivity
  have p67 : 0 < z 6 * z 7 / domSigma z := by positivity
  have hS : 0 < domB z + domC z := by positivity
  have dA : domA z = z 0 + z 3 + z 5 * z 6 / domSigma z := rfl
  have dB : domB z = z 1 + z 6 * z 7 / domSigma z := rfl
  have dC : domC z = z 2 + z 4 + z 5 * z 7 / domSigma z := rfl
  have a0 : domLogs z 0 ≤ Real.log (domA z) :=
    Real.log_le_log h0 (show z 0 ≤ domA z by linarith)
  have a3 : domLogs z 3 ≤ Real.log (domA z) :=
    Real.log_le_log h3 (show z 3 ≤ domA z by linarith)
  have a2 : domLogs z 2 ≤ Real.log (domA z) :=
    Real.log_le_log h2 (show z 2 ≤ domA z by linarith)
  have a4 : domLogs z 4 ≤ Real.log (domA z) :=
    Real.log_le_log h4 (show z 4 ≤ domA z by linarith)
  have s1 : domLogs z 1 ≤ Real.log (domB z + domC z) :=
    Real.log_le_log h1 (show z 1 ≤ domB z + domC z by linarith)
  have s2 : domLogs z 2 ≤ Real.log (domB z + domC z) :=
    Real.log_le_log h2 (show z 2 ≤ domB z + domC z by linarith)
  have s4 : domLogs z 4 ≤ Real.log (domB z + domC z) :=
    Real.log_le_log h4 (show z 4 ≤ domB z + domC z by linarith)
  have b1 := Real.log_le_log p56 (show _ ≤ domA z by linarith)
  have b2 := Real.log_le_log p57 (show _ ≤ domA z by linarith)
  have b3 := Real.log_le_log p67 (show _ ≤ domB z + domC z by linarith)
  have b4 := Real.log_le_log p57 (show _ ≤ domB z + domC z by linarith)
  rw [← log_prod_ratio hz h5 h6] at b1
  rw [← log_prod_ratio hz h5 h7] at b2 b4
  rw [← log_prod_ratio hz h6 h7] at b3
  have q3 : 2 * domLogs z 3 - Real.log (domA z) ≤ Real.log (domT z) := by
    have := Real.log_le_log (by positivity) t2
    rwa [Real.log_div (by positivity) hA.ne', Real.log_pow] at this
  have q4 : 2 * domLogs z 4 - Real.log (domB z + domC z) ≤ Real.log (domT z) := by
    have := Real.log_le_log (by positivity) t3
    rwa [Real.log_div (by positivity) hS.ne', Real.log_pow] at this
  have q5 := Real.log_le_log hs t1
  simp only [domRows, List.forall_mem_cons, domRowEval, domLogPoint, List.not_mem_nil,
    false_implies, implies_true, and_true]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

omit hz in
private theorem log_near {v w N : ℝ} (hw : 0 < w) (h1 : w ≤ v) (h2 : v ≤ 4 * Real.exp N)
    (h3 : |Real.log w| ≤ N) : |Real.log v| ≤ N + 3 := by
  have h4 := Real.log_le_log (hw.trans_le h1) h2
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h4
  have h5 := Real.log_le_log hw h1
  have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1]

/-- The logarithms of the reduced parameters are controlled by those of the parameters. -/
theorem domLog_near : |Real.log (domSigma z)| ≤ domSize z + 3 ∧
    |Real.log (domA z)| ≤ domSize z + 3 ∧ |Real.log (domB z + domC z)| ≤ domSize z + 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := domFace_pos hz
  have hs := domSigma_pos hz
  have e := domSigma_face hz
  have n0 := abs_nonneg (Real.log (z 0))
  have n1 := abs_nonneg (Real.log (z 1))
  have n2 := abs_nonneg (Real.log (z 2))
  have n3 := abs_nonneg (Real.log (z 3))
  have n4 := abs_nonneg (Real.log (z 4))
  have n5 := abs_nonneg (Real.log (z 5))
  have n6 := abs_nonneg (Real.log (z 6))
  have n7 := abs_nonneg (Real.log (z 7))
  have up {i : Fin 9} (hi : 0 < z i) (h : |Real.log (z i)| ≤ domSize z) :
      z i ≤ Real.exp (domSize z) :=
    (Real.log_le_iff_le_exp hi).mp ((le_abs_self _).trans h)
  have l0 : |Real.log (z 0)| ≤ domSize z := by unfold domSize; linarith
  have l1 : |Real.log (z 1)| ≤ domSize z := by unfold domSize; linarith
  have l2 : |Real.log (z 2)| ≤ domSize z := by unfold domSize; linarith
  have l3 : |Real.log (z 3)| ≤ domSize z := by unfold domSize; linarith
  have l4 : |Real.log (z 4)| ≤ domSize z := by unfold domSize; linarith
  have l5 : |Real.log (z 5)| ≤ domSize z := by unfold domSize; linarith
  have l6 : |Real.log (z 6)| ≤ domSize z := by unfold domSize; linarith
  have l7 : |Real.log (z 7)| ≤ domSize z := by unfold domSize; linarith
  have u0 := up h0 l0
  have u1 := up h1 l1
  have u2 := up h2 l2
  have u3 := up h3 l3
  have u4 := up h4 l4
  have u5 := up h5 l5
  have u6 := up h6 l6
  have u7 := up h7 l7
  have hE := Real.exp_pos (domSize z)
  have p56 : z 5 * z 6 / domSigma z ≤ z 5 := by
    rw [div_le_iff₀ hs]; exact mul_le_mul_of_nonneg_left (by linarith) h5.le
  have p7 : z 6 * z 7 / domSigma z + z 5 * z 7 / domSigma z ≤ z 7 := by
    rw [← add_div, div_le_iff₀ hs, ← add_mul, mul_comm (z 7)]
    exact mul_le_mul_of_nonneg_right (by linarith) h7.le
  have q56 : 0 < z 5 * z 6 / domSigma z := by positivity
  have q57 : 0 < z 5 * z 7 / domSigma z := by positivity
  have q67 : 0 < z 6 * z 7 / domSigma z := by positivity
  refine ⟨log_near h5 (by linarith) (by linarith) l5, log_near h0 ?_ ?_ l0,
    log_near h1 ?_ ?_ l1⟩ <;> simp only [domA, domB, domC] <;> linarith

end QED.ChainProof.SetDModel
