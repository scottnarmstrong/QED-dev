/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowOuter
public import QED.ThreeLoopD.SetDMastersI2P2UlLowFAngular
import QED.ThreeLoopD.SetDMastersI2P2UlElectron
import QED.Polylog.HPLLowWeight
import QED.Polylog.HPLShuffle

/-!
# Ordinary words in the rationalized low scalar kernel

Multiplying the two angular moments by their electron weights gives
ordinary HPL products of weight at most four. The shuffle identities
remove the products before taking a primitive.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Expanded numerator with its scalar density. -/
@[expose] noncomputable def i2P2Ul_lowKernelRaw (t : ℝ) : ℝ :=
  (1-t)/(t*(1+t))*(
    ((-1*zeta3) + (4*(π^2/6)) + (-1*t*((π^2/6))^2)) + (((2*(π^2/6)) + (-1*zeta3*t) +
    (3*(π^2/6)*t)))*hpl [zero] t + (((-4*(π^2/6)) + (zeta3*t) + (zeta3*(t)⁻¹) + (-3*(π^2/6)*t) +
    (-3*(π^2/6)*(t)⁻¹)))*hpl [negOne] t + ((3*(π^2/6)*t))*hpl [zero, zero] t + ((8 +
    (-2*(π^2/6)*t)))*hpl [zero, one] t + ((-8 + (-3*(π^2/6)*t) + (-3*(π^2/6)*(t)⁻¹)))*hpl [zero,
    negOne] t + ((16 + (-10*(π^2/6)*t) + (-2*(π^2/6)*(t)⁻¹)))*hpl [negOne, zero] t +
    (((8*(π^2/6)*t) + (8*(π^2/6)*(t)⁻¹)))*hpl [negOne, negOne] t + ((12*t))*hpl [zero, zero, one]
    t + ((-4 + (-12*t)))*hpl [zero, zero, negOne] t + ((6*t))*hpl [zero, one, zero] t + (-4)*hpl
    [zero, one, one] t + ((-4 + (-6*t) + (-6*(t)⁻¹)))*hpl [zero, one, negOne] t + ((6*t))*hpl
    [zero, negOne, zero] t + ((-4 + (-6*t) + (-6*(t)⁻¹)))*hpl [zero, negOne, one] t + ((12 +
    (12*t) + (12*(t)⁻¹)))*hpl [zero, negOne, negOne] t + ((12 + (24*t)))*hpl [negOne, zero, zero]
    t + (((-6*t) + (-6*(t)⁻¹)))*hpl [negOne, zero, one] t + ((-8 + (-6*t) + (-6*(t)⁻¹)))*hpl
    [negOne, zero, negOne] t + ((-16 + (-24*t) + (-24*(t)⁻¹)))*hpl [negOne, negOne, zero] t +
    ((-6*t))*hpl [zero, zero, zero, one] t + ((-6*t))*hpl [zero, zero, zero, negOne] t +
    ((-4*t))*hpl [zero, zero, one, zero] t + ((-8*t))*hpl [zero, zero, one, one] t + (((-4*t) +
    (-4*(t)⁻¹)))*hpl [zero, zero, one, negOne] t + ((-4*t))*hpl [zero, zero, negOne, zero] t +
    (((-4*t) + (-4*(t)⁻¹)))*hpl [zero, zero, negOne, one] t + (((16*(t)⁻¹) + (24*t)))*hpl [zero,
    zero, negOne, negOne] t + ((-2*t))*hpl [zero, one, zero, zero] t + ((-4*t))*hpl [zero, one,
    zero, one] t + (((-2*t) + (-2*(t)⁻¹)))*hpl [zero, one, zero, negOne] t + ((-4*t))*hpl [zero,
    one, one, zero] t + (((4*t) + (4*(t)⁻¹)))*hpl [zero, one, one, negOne] t + ((-4*t))*hpl [zero,
    one, negOne, zero] t + (((4*t) + (4*(t)⁻¹)))*hpl [zero, one, negOne, one] t + (((8*t) +
    (8*(t)⁻¹)))*hpl [zero, one, negOne, negOne] t + ((6*t))*hpl [zero, negOne, zero, zero] t +
    (((-2*t) + (-2*(t)⁻¹)))*hpl [zero, negOne, zero, one] t + (((4*(t)⁻¹) + (8*t)))*hpl [zero,
    negOne, zero, negOne] t + ((-4*t))*hpl [zero, negOne, one, zero] t + (((4*t) + (4*(t)⁻¹)))*hpl
    [zero, negOne, one, one] t + (((8*t) + (8*(t)⁻¹)))*hpl [zero, negOne, one, negOne] t +
    (((-8*(t)⁻¹) + (4*t)))*hpl [zero, negOne, negOne, zero] t + (((8*t) + (8*(t)⁻¹)))*hpl [zero,
    negOne, negOne, one] t + (((-36*t) + (-36*(t)⁻¹)))*hpl [zero, negOne, negOne, negOne] t +
    ((24*t))*hpl [negOne, zero, zero, zero] t + (((-16*t) + (-16*(t)⁻¹)))*hpl [negOne, zero, zero,
    negOne] t + (((4*t) + (4*(t)⁻¹)))*hpl [negOne, zero, one, one] t + (((4*t) + (4*(t)⁻¹)))*hpl
    [negOne, zero, one, negOne] t + (((-32*t) + (-16*(t)⁻¹)))*hpl [negOne, zero, negOne, zero] t +
    (((4*t) + (4*(t)⁻¹)))*hpl [negOne, zero, negOne, one] t + (((4*t) + (4*(t)⁻¹)))*hpl [negOne,
    zero, negOne, negOne] t + (((-56*t) + (-24*(t)⁻¹)))*hpl [negOne, negOne, zero, zero] t +
    (((32*t) + (32*(t)⁻¹)))*hpl [negOne, negOne, zero, negOne] t + (((48*t) + (48*(t)⁻¹)))*hpl
    [negOne, negOne, negOne, zero] t)

private noncomputable def lowLengthHPL (t : ℝ) : ℝ :=
  (-1*(π^2/6)) + (-2)*hpl [zero, one] t + (2)*hpl [zero, negOne] t + (-4)*hpl [negOne, zero] t

private theorem lowShuffleA_0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero] t*lowLengthHPL t =
      ((-1*(π^2/6)))*hpl [zero] t + (-4)*hpl [zero, zero, one] t + (4)*hpl [zero, zero, negOne] t
      + (-2)*hpl [zero, one, zero] t + (-2)*hpl [zero, negOne, zero] t + (-8)*hpl [negOne, zero,
      zero] t := by
  unfold lowLengthHPL
  have h_0_m0 := hpl_mul_hpl [zero] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_0_m0
  have h_0_01 := hpl_mul_hpl [zero] [zero, one] ht
  simp [shuffle,shuffleAux] at h_0_01
  have h_0_0m := hpl_mul_hpl [zero] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h_0_0m
  linear_combination (-4)*h_0_m0 + (-2)*h_0_01 + (2)*h_0_0m

private theorem lowShuffleA_m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne] t*lowLengthHPL t =
      ((-1*(π^2/6)))*hpl [negOne] t + (-2)*hpl [zero, one, negOne] t + (-2)*hpl [zero, negOne,
      one] t + (4)*hpl [zero, negOne, negOne] t + (-2)*hpl [negOne, zero, one] t + (-2)*hpl
      [negOne, zero, negOne] t + (-8)*hpl [negOne, negOne, zero] t := by
  unfold lowLengthHPL
  have h_m_m0 := hpl_mul_hpl [negOne] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_m_m0
  have h_01_m := hpl_mul_hpl [zero, one] [negOne] ht
  simp [shuffle,shuffleAux] at h_01_m
  have h_0m_m := hpl_mul_hpl [zero, negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_0m_m
  linear_combination (-4)*h_m_m0 + (-2)*h_01_m + (2)*h_0m_m

private theorem lowShuffleA_0m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, negOne] t*lowLengthHPL t =
      ((-1*(π^2/6)))*hpl [zero, negOne] t + (-4)*hpl [zero, zero, one, negOne] t + (-4)*hpl [zero,
      zero, negOne, one] t + (8)*hpl [zero, zero, negOne, negOne] t + (-2)*hpl [zero, one, zero,
      negOne] t + (-2)*hpl [zero, negOne, zero, one] t + (-8)*hpl [zero, negOne, negOne, zero] t +
      (-8)*hpl [negOne, zero, zero, negOne] t + (-4)*hpl [negOne, zero, negOne, zero] t := by
  unfold lowLengthHPL
  have h_0m_0m := hpl_mul_hpl [zero, negOne] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h_0m_0m
  have h_0m_m0 := hpl_mul_hpl [zero, negOne] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_0m_m0
  have h_01_0m := hpl_mul_hpl [zero, one] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h_01_0m
  linear_combination (2)*h_0m_0m + (-4)*h_0m_m0 + (-2)*h_01_0m

private theorem lowShuffleA_00 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero, zero] t*lowLengthHPL t =
      ((-1*(π^2/6)))*hpl [zero, zero] t + (-6)*hpl [zero, zero, zero, one] t + (6)*hpl [zero,
      zero, zero, negOne] t + (-4)*hpl [zero, zero, one, zero] t + (-2)*hpl [zero, one, zero,
      zero] t + (-6)*hpl [zero, negOne, zero, zero] t + (-12)*hpl [negOne, zero, zero, zero] t := by
  unfold lowLengthHPL
  have h_00_m0 := hpl_mul_hpl [zero, zero] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_00_m0
  have h_00_01 := hpl_mul_hpl [zero, zero] [zero, one] ht
  simp [shuffle,shuffleAux] at h_00_01
  have h_00_0m := hpl_mul_hpl [zero, zero] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h_00_0m
  linear_combination (-4)*h_00_m0 + (-2)*h_00_01 + (2)*h_00_0m

private theorem lowShuffleF_0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [zero] t*i2P2Ul_lowF_HPL t =
      ((zeta3 + (-2*(π^2/6))))*hpl [zero] t + ((-4*(π^2/6)))*hpl [zero, zero] t +
      ((4*(π^2/6)))*hpl [zero, negOne] t + ((4*(π^2/6)))*hpl [negOne, zero] t + (-8)*hpl [zero,
      zero, one] t + (8)*hpl [zero, zero, negOne] t + (-4)*hpl [zero, one, zero] t + (-4)*hpl
      [zero, negOne, zero] t + (-16)*hpl [negOne, zero, zero] t + (12)*hpl [zero, zero, zero,
      negOne] t + (8)*hpl [zero, zero, one, one] t + (8)*hpl [zero, zero, one, negOne] t + (4)*hpl
      [zero, zero, negOne, zero] t + (8)*hpl [zero, zero, negOne, one] t + (-24)*hpl [zero, zero,
      negOne, negOne] t + (4)*hpl [zero, one, zero, one] t + (4)*hpl [zero, one, zero, negOne] t +
      (4)*hpl [zero, one, one, zero] t + (4)*hpl [zero, one, negOne, zero] t + (-12)*hpl [zero,
      negOne, zero, zero] t + (4)*hpl [zero, negOne, zero, one] t + (-4)*hpl [zero, negOne, zero,
      negOne] t + (4)*hpl [zero, negOne, one, zero] t + (4)*hpl [zero, negOne, negOne, zero] t +
      (-36)*hpl [negOne, zero, zero, zero] t + (16)*hpl [negOne, zero, zero, negOne] t + (24)*hpl
      [negOne, zero, negOne, zero] t + (32)*hpl [negOne, negOne, zero, zero] t := by
  unfold i2P2Ul_lowF_HPL
  have h_0_0mm := hpl_mul_hpl [zero] [zero, negOne, negOne] ht
  simp [shuffle,shuffleAux] at h_0_0mm
  have h_0_m00 := hpl_mul_hpl [zero] [negOne, zero, zero] ht
  simp [shuffle,shuffleAux] at h_0_m00
  have h_0_m0 := hpl_mul_hpl [zero] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_0_m0
  have h_0_01 := hpl_mul_hpl [zero] [zero, one] ht
  simp [shuffle,shuffleAux] at h_0_01
  have h_0_0 := hpl_mul_hpl [zero] [zero] ht
  simp [shuffle,shuffleAux] at h_0_0
  have h_0_00m := hpl_mul_hpl [zero] [zero, zero, negOne] ht
  simp [shuffle,shuffleAux] at h_0_00m
  have h_0_011 := hpl_mul_hpl [zero] [zero, one, one] ht
  simp [shuffle,shuffleAux] at h_0_011
  have h_0_01m := hpl_mul_hpl [zero] [zero, one, negOne] ht
  simp [shuffle,shuffleAux] at h_0_01m
  have h_0_0m := hpl_mul_hpl [zero] [zero, negOne] ht
  simp [shuffle,shuffleAux] at h_0_0m
  have h_0_0m1 := hpl_mul_hpl [zero] [zero, negOne, one] ht
  simp [shuffle,shuffleAux] at h_0_0m1
  have h_0_m0m := hpl_mul_hpl [zero] [negOne, zero, negOne] ht
  simp [shuffle,shuffleAux] at h_0_m0m
  have h_0_mm0 := hpl_mul_hpl [zero] [negOne, negOne, zero] ht
  simp [shuffle,shuffleAux] at h_0_mm0
  have h_0_m := hpl_mul_hpl [zero] [negOne] ht
  simp [shuffle,shuffleAux] at h_0_m
  linear_combination (-12)*h_0_0mm + (-12)*h_0_m00 + (-8)*h_0_m0 + (-4)*h_0_01 +
  ((-2*(π^2/6)))*h_0_0 + (4)*h_0_00m + (4)*h_0_011 + (4)*h_0_01m + (4)*h_0_0m + (4)*h_0_0m1 +
  (8)*h_0_m0m + (16)*h_0_mm0 + ((4*(π^2/6)))*h_0_m

private theorem lowShuffleF_m {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hpl [negOne] t*i2P2Ul_lowF_HPL t =
      ((zeta3 + (-2*(π^2/6))))*hpl [negOne] t + ((-2*(π^2/6)))*hpl [zero, negOne] t +
      ((-2*(π^2/6)))*hpl [negOne, zero] t + ((8*(π^2/6)))*hpl [negOne, negOne] t + (-4)*hpl [zero,
      one, negOne] t + (-4)*hpl [zero, negOne, one] t + (8)*hpl [zero, negOne, negOne] t +
      (-4)*hpl [negOne, zero, one] t + (-4)*hpl [negOne, zero, negOne] t + (-16)*hpl [negOne,
      negOne, zero] t + (8)*hpl [zero, zero, negOne, negOne] t + (4)*hpl [zero, one, one, negOne]
      t + (4)*hpl [zero, one, negOne, one] t + (8)*hpl [zero, one, negOne, negOne] t + (4)*hpl
      [zero, negOne, zero, negOne] t + (4)*hpl [zero, negOne, one, one] t + (8)*hpl [zero, negOne,
      one, negOne] t + (8)*hpl [zero, negOne, negOne, one] t + (-36)*hpl [zero, negOne, negOne,
      negOne] t + (-8)*hpl [negOne, zero, zero, negOne] t + (4)*hpl [negOne, zero, one, one] t +
      (4)*hpl [negOne, zero, one, negOne] t + (-12)*hpl [negOne, zero, negOne, zero] t + (4)*hpl
      [negOne, zero, negOne, one] t + (4)*hpl [negOne, zero, negOne, negOne] t + (-24)*hpl
      [negOne, negOne, zero, zero] t + (32)*hpl [negOne, negOne, zero, negOne] t + (48)*hpl
      [negOne, negOne, negOne, zero] t := by
  unfold i2P2Ul_lowF_HPL
  have h_0mm_m := hpl_mul_hpl [zero, negOne, negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_0mm_m
  have h_m_m00 := hpl_mul_hpl [negOne] [negOne, zero, zero] ht
  simp [shuffle,shuffleAux] at h_m_m00
  have h_m_m0 := hpl_mul_hpl [negOne] [negOne, zero] ht
  simp [shuffle,shuffleAux] at h_m_m0
  have h_01_m := hpl_mul_hpl [zero, one] [negOne] ht
  simp [shuffle,shuffleAux] at h_01_m
  have h_00m_m := hpl_mul_hpl [zero, zero, negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_00m_m
  have h_011_m := hpl_mul_hpl [zero, one, one] [negOne] ht
  simp [shuffle,shuffleAux] at h_011_m
  have h_01m_m := hpl_mul_hpl [zero, one, negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_01m_m
  have h_0m_m := hpl_mul_hpl [zero, negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_0m_m
  have h_0m1_m := hpl_mul_hpl [zero, negOne, one] [negOne] ht
  simp [shuffle,shuffleAux] at h_0m1_m
  have h_m_m := hpl_mul_hpl [negOne] [negOne] ht
  simp [shuffle,shuffleAux] at h_m_m
  have h_m_m0m := hpl_mul_hpl [negOne] [negOne, zero, negOne] ht
  simp [shuffle,shuffleAux] at h_m_m0m
  have h_m_mm0 := hpl_mul_hpl [negOne] [negOne, negOne, zero] ht
  simp [shuffle,shuffleAux] at h_m_mm0
  have h_0_m := hpl_mul_hpl [zero] [negOne] ht
  simp [shuffle,shuffleAux] at h_0_m
  linear_combination (-12)*h_0mm_m + (-12)*h_m_m00 + (-8)*h_m_m0 + (-4)*h_01_m + (4)*h_00m_m +
  (4)*h_011_m + (4)*h_01m_m + (4)*h_0m_m + (4)*h_0m1_m + ((4*(π^2/6)))*h_m_m + (8)*h_m_m0m +
  (16)*h_m_mm0 + ((-2*(π^2/6)))*h_0_m

theorem i2P2Ul_lowKernel_eq_raw {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowKernel t = i2P2Ul_lowKernelRaw t := by
  unfold i2P2Ul_lowKernel i2P2Ul_lowKernelRaw
  rw [i2P2Ul_lowF_eq_hpl ht]
  have e01 : Li₂ t = hpl [zero,one] t := by rw [hpl_zero_one ht,Li_two]
  have e0m : Li₂ (-t) = -hpl [zero,negOne] t := by rw [hpl_zero_negOne ht,Li_two,neg_neg]
  have e00 : t*log t^2/2 = t*hpl [zero,zero] t := by rw [hpl_zero_zero]; ring
  have em0 : log t*log (1+t) = hpl [zero,negOne] t+hpl [negOne,zero] t := by
    have e := hpl_mul_hpl [zero] [negOne] ht
    simpa [shuffle,shuffleAux,hpl_zero,hpl_negOne ht] using e
  have em : log (1+t) = hpl [negOne] t := (hpl_negOne ht).symm
  have e0 : log t = hpl [zero] t := (hpl_zero t).symm
  have eA : -(π^2/6)-2*Li₂ t-6*Li₂ (-t)-4*log t*log (1+t) =
      lowLengthHPL t := by
    rw [e01,e0m,show 4*log t*log (1+t) = 4*(log t*log (1+t)) by ring,em0]
    unfold lowLengthHPL
    ring
  rw [eA,e00,e0m,i2P2Ul_M,e0,em]
  dsimp only
  congr 1
  let A := lowLengthHPL t
  let F := i2P2Ul_lowF_HPL t
  let H₀ := hpl [zero] t
  let Hₘ := hpl [negOne] t
  change (-1+(t+t⁻¹)*Hₘ-t*H₀)*F+
    ((-1+(t+t⁻¹)*Hₘ-t*H₀)-1+(t-t⁻¹)*(-hpl [zero,negOne] t)+
      t*π^2/6+t*hpl [zero,zero] t)*A = _
  calc
    _ = (t+t⁻¹)*(Hₘ*F)-t*(H₀*F)-F+
      ((t+t⁻¹)*(Hₘ*A)-t*(H₀*A)-2*A-(t-t⁻¹)*(hpl [zero,negOne] t*A)+
        (t*π^2/6)*A+t*(hpl [zero,zero] t*A)) := by ring
    _ = _ := by
      dsimp only [A,F,H₀,Hₘ]
      rw [lowShuffleA_0 ht, lowShuffleA_m ht, lowShuffleA_0m ht, lowShuffleA_00 ht, lowShuffleF_0
      ht, lowShuffleF_m ht]
      unfold lowLengthHPL i2P2Ul_lowF_HPL
      ring

end QED.ThreeLoopD
