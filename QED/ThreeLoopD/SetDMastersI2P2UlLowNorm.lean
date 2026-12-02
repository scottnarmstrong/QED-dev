/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLShuffle
import QED.Polylog.HPLLowWeight

/-!
# Shuffle normalization for the low scalar kernel

Remove trailing zeroes in the kernel and leading ones in the tails
exposed by differentiation of the scalar primitive.
-/

public section

open Set Real QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

theorem i2P2Ul_low_trail_0 {t : ℝ} :
    hpl [zero] t =
      (log t) := by
  rw [hpl_of_allZero (by decide : AllZero [zero])]
  norm_num [Nat.factorial]

theorem i2P2Ul_low_trail_00 {t : ℝ} :
    hpl [zero, zero] t =
      ((1/2)*((log t))^2) := by
  rw [hpl_of_allZero (by decide : AllZero [zero, zero])]
  norm_num [Nat.factorial]
  ring

theorem i2P2Ul_low_trail_0010 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, zero, one, zero] t =
      ((log t))*hpl [zero, zero, one] t + (-3)*hpl [zero, zero, zero, one] t := by
  have h := hpl_mul_hpl [zero] [zero, zero, one] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_00m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, zero, negOne, zero] t =
      ((log t))*hpl [zero, zero, negOne] t + (-3)*hpl [zero, zero, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [zero, zero, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_010 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, one, zero] t =
      ((log t))*hpl [zero, one] t + (-2)*hpl [zero, zero, one] t := by
  have h := hpl_mul_hpl [zero] [zero, one] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_0100 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, one, zero, zero] t =
      (((1/2)*((log t))^2))*hpl [zero, one] t + ((-2*(log t)))*hpl [zero, zero, one] t + (3)*hpl
      [zero, zero, zero, one] t := by
  have h := hpl_mul_hpl [zero] [zero, one, zero] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0, i2P2Ul_low_trail_010 ht, i2P2Ul_low_trail_0010 ht] at h
  linear_combination (-1/2)*h

theorem i2P2Ul_low_trail_0110 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, one, one, zero] t =
      ((log t))*hpl [zero, one, one] t + (-2)*hpl [zero, zero, one, one] t + (-1)*hpl [zero, one,
      zero, one] t := by
  have h := hpl_mul_hpl [zero] [zero, one, one] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_01m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, one, negOne, zero] t =
      ((log t))*hpl [zero, one, negOne] t + (-2)*hpl [zero, zero, one, negOne] t + (-1)*hpl [zero,
      one, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [zero, one, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_0m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, negOne, zero] t =
      ((log t))*hpl [zero, negOne] t + (-2)*hpl [zero, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_0m00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, negOne, zero, zero] t =
      (((1/2)*((log t))^2))*hpl [zero, negOne] t + ((-2*(log t)))*hpl [zero, zero, negOne] t +
      (3)*hpl [zero, zero, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [zero, negOne, zero] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0, i2P2Ul_low_trail_0m0 ht, i2P2Ul_low_trail_00m0 ht] at h
  linear_combination (-1/2)*h

theorem i2P2Ul_low_trail_0m10 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, negOne, one, zero] t =
      ((log t))*hpl [zero, negOne, one] t + (-2)*hpl [zero, zero, negOne, one] t + (-1)*hpl [zero,
      negOne, zero, one] t := by
  have h := hpl_mul_hpl [zero] [zero, negOne, one] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_0mm0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, negOne, negOne, zero] t =
      ((log t))*hpl [zero, negOne, negOne] t + (-2)*hpl [zero, zero, negOne, negOne] t + (-1)*hpl
      [zero, negOne, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [zero, negOne, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, zero] t =
      ((log t))*hpl [negOne] t + (-1)*hpl [zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_m00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, zero, zero] t =
      (((1/2)*((log t))^2))*hpl [negOne] t + ((-1*(log t)))*hpl [zero, negOne] t + (1)*hpl [zero,
      zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0, i2P2Ul_low_trail_m0 ht, i2P2Ul_low_trail_0m0 ht] at h
  linear_combination (-1/2)*h

theorem i2P2Ul_low_trail_m000 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, zero, zero, zero] t =
      (((1/6)*((log t))^3))*hpl [negOne] t + (((-1/2)*((log t))^2))*hpl [zero, negOne] t + ((log
      t))*hpl [zero, zero, negOne] t + (-1)*hpl [zero, zero, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne, zero, zero] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0, i2P2Ul_low_trail_m00 ht, i2P2Ul_low_trail_0m00 ht] at h
  linear_combination (-1/3)*h

theorem i2P2Ul_low_trail_m0m0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, zero, negOne, zero] t =
      ((log t))*hpl [negOne, zero, negOne] t + (-1)*hpl [zero, negOne, zero, negOne] t + (-2)*hpl
      [negOne, zero, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne, zero, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_mm0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, negOne, zero] t =
      ((log t))*hpl [negOne, negOne] t + (-1)*hpl [zero, negOne, negOne] t + (-1)*hpl [negOne,
      zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_trail_mm00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, negOne, zero, zero] t =
      (((1/2)*((log t))^2))*hpl [negOne, negOne] t + ((-1*(log t)))*hpl [zero, negOne, negOne] t +
      ((-1*(log t)))*hpl [negOne, zero, negOne] t + (1)*hpl [zero, zero, negOne, negOne] t +
      (1)*hpl [zero, negOne, zero, negOne] t + (1)*hpl [negOne, zero, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne, negOne, zero] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0, i2P2Ul_low_trail_mm0 ht, i2P2Ul_low_trail_0mm0 ht, i2P2Ul_low_trail_m0m0
  ht] at h
  linear_combination (-1/2)*h

theorem i2P2Ul_low_trail_mmm0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne, negOne, negOne, zero] t =
      ((log t))*hpl [negOne, negOne, negOne] t + (-1)*hpl [zero, negOne, negOne, negOne] t +
      (-1)*hpl [negOne, zero, negOne, negOne] t + (-1)*hpl [negOne, negOne, zero, negOne] t := by
  have h := hpl_mul_hpl [zero] [negOne, negOne, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_trail_0] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_lead_11 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one, one] t =
      ((1/2)*((hpl [one] t))^2) := by
  have h := hpl_mul_hpl [one] [one] ht
  simp [shuffle,shuffleAux] at h
  linear_combination (-1/2)*h

theorem i2P2Ul_low_lead_10m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one, zero, negOne] t =
      ((hpl [one] t))*hpl [zero, negOne] t + (-1)*hpl [zero, one, negOne] t + (-1)*hpl [zero,
      negOne, one] t := by
  have h := hpl_mul_hpl [one] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_lead_1m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one, negOne] t =
      ((hpl [one] t))*hpl [negOne] t + (-1)*hpl [negOne, one] t := by
  have h := hpl_mul_hpl [one] [negOne] ht
  simp [shuffle,shuffleAux] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_lead_1m1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one, negOne, one] t =
      ((hpl [one] t))*hpl [negOne, one] t + (-2)*hpl [negOne, one, one] t := by
  have h := hpl_mul_hpl [one] [negOne, one] ht
  simp [shuffle,shuffleAux] at h
  linear_combination (-1/1)*h

theorem i2P2Ul_low_lead_11m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one, one, negOne] t =
      (((1/2)*((hpl [one] t))^2))*hpl [negOne] t + ((-1*(hpl [one] t)))*hpl [negOne, one] t +
      (1)*hpl [negOne, one, one] t := by
  have h := hpl_mul_hpl [one] [one, negOne] ht
  simp [shuffle,shuffleAux] at h
  rw [i2P2Ul_low_lead_1m ht, i2P2Ul_low_lead_1m1 ht] at h
  linear_combination (-1/2)*h

theorem i2P2Ul_low_lead_1mm {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [one, negOne, negOne] t =
      ((hpl [one] t))*hpl [negOne, negOne] t + (-1)*hpl [negOne, one, negOne] t + (-1)*hpl
      [negOne, negOne, one] t := by
  have h := hpl_mul_hpl [one] [negOne, negOne] ht
  simp [shuffle,shuffleAux] at h
  linear_combination (-1/1)*h

end QED.ThreeLoopD
