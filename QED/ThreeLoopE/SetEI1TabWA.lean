/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordConst5
public import QED.ThreeLoopE.SetEI1PStepFP
public import QED.ThreeLoopE.SetEI1S2Ray
public import QED.ThreeLoopE.SetEI1UStepFamily

/-!
# The tables of side A, and their finite parts

`i1TabWA2 q t` is the table after the `p` step, 201 terms. `i1TabWA3 q` is the table after the `t`
step, 16 terms, and `i1TabS1 q` is the correction for the exchange of `t` and `p` at fixed `q`,
17 terms. Both are sums of words in `q` with the letters `0`, `1`, outermost letter first.
`i1TabWA3_hasFP` and `i1TabS1_hasFP` are their finite parts over `q`.
-/

@[expose] public section

open Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The table after the `p` step. -/
noncomputable def i1TabWA2 (q t : ℝ) : ℝ := s2F t q

/-- A sum of words in `q` with the letters `0`, `1`; the coefficients are those of `1`, `ζ(2)` and
`ζ(3)`. -/
noncomputable def i1TabSumA (L : List (List ℕ × ℤ × ℤ × ℤ)) (q : ℝ) : ℝ :=
  (L.map fun a => (a.2.1 + a.2.2.1 * (π ^ 2 / 6) + a.2.2.2 * zeta3) *
    mword (a.1.map i1uRootT) q).sum

/-- The words of `i1TabWA3`, outermost letter first. -/
def i1TabWords3 : List (List ℕ × ℤ × ℤ × ℤ) :=
  [([0], 0, 0, -2), ([1], 0, 0, 2), ([0, 0], 0, 2, 0), ([0, 1], 0, 3, 0), ([1, 0], 0, -7, 0),
    ([1, 1], 0, 2, 0), ([0, 0, 0, 1], -2, 0, 0), ([0, 0, 1, 1], -2, 0, 0),
    ([0, 1, 0, 0], 2, 0, 0), ([0, 1, 0, 1], -1, 0, 0), ([0, 1, 1, 0], 1, 0, 0),
    ([0, 1, 1, 1], 2, 0, 0), ([1, 0, 0, 1], 4, 0, 0), ([1, 1, 0, 0], -3, 0, 0),
    ([1, 1, 1, 1], -1, 0, 0)]

/-- **The table after the `t` step.** -/
noncomputable def i1TabWA3 (q : ℝ) : ℝ :=
  1 / 2 * (i1TabSumA i1TabWords3 q - 17 / 2 * (π ^ 2 / 6) ^ 2)

/-- The words of `i1TabS1`, outermost letter first. -/
def i1TabWordsS1 : List (List ℕ × ℤ × ℤ × ℤ) :=
  [([0, 0], 0, 4, 0), ([0, 1], 0, -8, 0), ([1, 0], 0, -6, 0), ([1, 1], 0, 10, 0), ([0, 0, 0, 0],
    -2, 0, 0), ([0, 0, 0, 1], -2, 0, 0), ([0, 0, 1, 0], 4, 0, 0), ([0, 1, 0, 0], 2, 0, 0), ([0,
    1, 0, 1], 2, 0, 0), ([0, 1, 1, 0], -4, 0, 0), ([1, 0, 0, 1], 4, 0, 0), ([1, 0, 1, 0], -2, 0,
    0), ([1, 0, 1, 1], -2, 0, 0), ([1, 1, 0, 1], -4, 0, 0), ([1, 1, 1, 0], 2, 0, 0), ([1, 1, 1,
    1], 2, 0, 0)]

/-- **The correction for the exchange of `t` and `p` at fixed `q`.** -/
noncomputable def i1TabS1 (q : ℝ) : ℝ :=
  1 / 4 * (i1TabSumA i1TabWordsS1 q + 31 / 5 * (π ^ 2 / 6) ^ 2)

theorem i1TabSumA_hasFP (L : List (List ℕ × ℤ × ℤ × ℤ)) : HasFP (i1TabSumA L)
    (L.map fun a => (a.2.1 + a.2.2.1 * (π ^ 2 / 6) + a.2.2.2 * zeta3) *
      mwordInf (0 :: a.1.map i1uRootT)).sum :=
  hasFP_list_sum L fun a _ => (hasFP_word_zero (List.forall_mem_map.2 fun k _ => by
    unfold i1uRootT; split_ifs <;> simp)).const_mul _

theorem hasFP_const (c : ℝ) : HasFP (fun _ => c) 0 := by
  have h := (hasFP_word_zero (w := []) (by simp)).const_mul c
  simpa [mword, mwordInf_c0] using h

/-- **The last integral of side A.** -/
theorem i1TabWA3_hasFP : HasFP i1TabWA3 (21 / 2 * zeta5 + 2 * (π ^ 2 / 6) * zeta3) := by
  have h := ((i1TabSumA_hasFP i1TabWords3).sub (hasFP_const (17 / 2 * (π ^ 2 / 6) ^ 2))).const_mul
    (1 / 2)
  refine h.congr_val ?_
  have z2 : mwordInf [0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  have z3 : mwordInf [0, 0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  simp [i1TabWords3, i1uRootT, z2, z3, mwordInf_c01, mwordInf_c001, mwordInf_c010, mwordInf_c011,
    mwordInf_c00001, mwordInf_c00011, mwordInf_c00100, mwordInf_c00101, mwordInf_c00110,
    mwordInf_c00111, mwordInf_c01001, mwordInf_c01100, mwordInf_c01111]
  ring

/-- **The integral of the correction.** -/
theorem i1TabS1_hasFP : HasFP i1TabS1 (11 / 4 * zeta5 + 3 / 2 * (π ^ 2 / 6) * zeta3) := by
  have h := ((i1TabSumA_hasFP i1TabWordsS1).add (hasFP_const (31 / 5 * (π ^ 2 / 6) ^ 2))).const_mul
    (1 / 4)
  refine h.congr_val ?_
  have z3 : mwordInf [0, 0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  have z5 : mwordInf [0, 0, 0, 0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  simp [i1TabWordsS1, i1uRootT, z3, z5, mwordInf_c001, mwordInf_c010, mwordInf_c011,
    mwordInf_c00001, mwordInf_c00010, mwordInf_c00100, mwordInf_c00101, mwordInf_c00110,
    mwordInf_c01001, mwordInf_c01010, mwordInf_c01011, mwordInf_c01101, mwordInf_c01110,
    mwordInf_c01111]
  ring

end QED.ThreeLoopE
