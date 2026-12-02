/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UUPrimitive

/-!
# Lower endpoint of the squared log-𝒰 antiderivative

Every summand contains a harmonic polylogarithm whose word has a
nonzero letter. It tends to zero even when multiplied by powers of
the singular logarithm at zero.
-/

public section

open Real Set Filter Topology QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

private theorem i2P2UU_tendsto_log_hpl_zero (n : ℕ) {w : List Letter} (hw : ¬AllZero w) :
    Tendsto (fun t => log t ^ n * hpl w t) (𝓝[>] 0) (𝓝 0) := by
  have hh : ¬(AllZero (List.replicate n zero) ∧ AllZero w) := fun h => hw h.2
  have h := (tendsto_hpl_mul_hpl_zero hh).const_mul (n.factorial : ℝ)
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  have hzero : AllZero (List.replicate n zero) := by
    intro l hl
    exact (List.eq_of_mem_replicate hl)
  rw [hpl_of_allZero hzero, List.length_replicate]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- The antiderivative vanishes at the lower end of the outer integration interval. -/
theorem tendsto_i2P2UUPrimitive_zero (a b : ℝ) :
    Tendsto (i2P2UUPrimitive a b) (𝓝[>] 0) (𝓝 0) := by
  have hM := tendsto_hpl_zero (w := [one]) (by decide)
  have h1 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [one]) (by decide)
  have h01 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, one]) (by decide)
  have h001 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, one]) (by decide)
  have h011 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, one]) (by decide)
  have h0001 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, zero, one]) (by decide)
  have h0011 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, one, one]) (by decide)
  have h0101 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, zero, one]) (by decide)
  have h0111 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, one, one]) (by decide)
  have h00001 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, zero, zero, one]) (by decide)
  have h00011 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, zero, one, one]) (by decide)
  have h00101 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, one, zero, one]) (by decide)
  have h00111 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, zero, one, one, one]) (by decide)
  have h01001 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, zero, zero, one]) (by decide)
  have h01011 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, zero, one, one]) (by decide)
  have h01101 (n : ℕ) :=
    i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, one, zero, one]) (by decide)
  have h01111 (n : ℕ) := i2P2UU_tendsto_log_hpl_zero n (w := [zero, one, one, one, one]) (by decide)
  have h0_sum :=
    ((((((((((hM.pow 1).mul (h1 3)).const_mul (-3 / 2)).add (((hM.pow 2).mul (h1 2)).const_mul
    (-7))).add (((hM.pow 1).mul (h1 2)).const_mul (-9))).add (((hM.pow 3).mul (h1 1)).const_mul
    (-37 / 4))).add (((hM.pow 2).mul (h1 1)).const_mul (-21))).add (((hM.pow 1).mul (h1
    1)).const_mul ((-21) + ((-12) * a)))).add (((hM.pow 2).mul (h1 0)).const_mul ((-28) * a))).add
    (((hM.pow 1).mul (h1 0)).const_mul (((-36) * a) + (24 * b))))
  have h1_sum :=
    (((((((((((h01 3).const_mul (-3)).add (((hM.pow 1).mul (h01 2)).const_mul (-6))).add ((h01
    2).const_mul (-18))).add (((hM.pow 2).mul (h01 1)).const_mul (-12))).add (((hM.pow 1).mul (h01
    1)).const_mul (-18))).add ((h01 1).const_mul ((-42) + ((-24) * a)))).add (((hM.pow 3).mul (h01
    0)).const_mul 28)).add (((hM.pow 2).mul (h01 0)).const_mul 36)).add (((hM.pow 1).mul (h01
    0)).const_mul ((-24) * a))).add ((h01 0).const_mul (((-72) * a) + (48 * b))))
  have h2_sum :=
    ((((((h001 2).const_mul 3).add (((hM.pow 1).mul (h001 1)).const_mul (-6))).add ((h001
    1).const_mul 18)).add (((hM.pow 2).mul (h001 0)).const_mul 24)).add ((h001 0).const_mul 42))
  have h3_sum :=
    ((((((h011 2).const_mul (-21)).add (((hM.pow 1).mul (h011 1)).const_mul 6)).add ((h011
    1).const_mul (-54))).add (((hM.pow 2).mul (h011 0)).const_mul (-48))).add ((h011 0).const_mul
    (42 + ((-96) * a))))
  have h4_sum :=
    (((h0001 1).const_mul (-12)).add ((h0001 0).const_mul (-18)))
  have h5_sum :=
    ((((h0011 1).const_mul 36).add (((hM.pow 1).mul (h0011 0)).const_mul 96)).add ((h0011
    0).const_mul 234))
  have h6_sum :=
    ((((h0101 1).const_mul (-6)).add (((hM.pow 1).mul (h0101 0)).const_mul 48)).add ((h0101
    0).const_mul 90))
  have h7_sum :=
    (((h0111 1).const_mul (-84)).add ((h0111 0).const_mul (-90)))
  have h8_sum :=
    ((h00001 0).const_mul 12)
  have h9_sum :=
    ((h00011 0).const_mul 168)
  have h10_sum :=
    ((h00101 0).const_mul 108)
  have h11_sum :=
    ((h00111 0).const_mul (-78))
  have h12_sum :=
    ((h01001 0).const_mul 54)
  have h13_sum :=
    ((h01011 0).const_mul (-6))
  have h14_sum :=
    ((h01101 0).const_mul 48)
  have h15_sum :=
    ((h01111 0).const_mul 126)
  have hh :=
    (((((((((((((((h0_sum.add h1_sum).add h2_sum).add h3_sum).add h4_sum).add h5_sum).add
    h6_sum).add h7_sum).add h8_sum).add h9_sum).add h10_sum).add h11_sum).add h12_sum).add
    h13_sum).add h14_sum).add h15_sum)
  simp only [mul_zero, add_zero] at hh
  refine hh.congr fun t => ?_
  unfold i2P2UUPrimitive
  ring

end QED.ThreeLoopD
