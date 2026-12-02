/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowOuter
public import QED.Polylog.HPLBasic
import QED.ThreeLoopD.SetDMastersI2P2UlLowKernelRaw
import QED.ThreeLoopD.SetDMastersI2P2UlLowNorm

/-!
# Low scalar kernel with its logarithms collected

The shuffle identities collect trailing zero letters as powers of the
ordinary logarithm. This representation uses only regular HPL words
and gives the integrand for the primitive calculation.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Scalar kernel expressed in HPL words without trailing zero letters. -/
@[expose] noncomputable def i2P2Ul_lowKernelNorm (t : ℝ) : ℝ :=
  (1-t)/(t*(1+t))*(
    ((-1*zeta3) + (4*(π^2/6)) + (-1*t*((π^2/6))^2) + (2*(log t)*(π^2/6)) + (-1*(log t)*zeta3*t) +
    (3*(log t)*(π^2/6)*t) + ((3/2)*(π^2/6)*t*((log t))^2)) + (((-4*(π^2/6)) + (6*((log t))^2) +
    (16*(log t)) + (zeta3*t) + (zeta3*(t)⁻¹) + (-3*(π^2/6)*t) + (-3*(π^2/6)*(t)⁻¹) + (4*t*((log
    t))^3) + (12*t*((log t))^2) + (-10*(log t)*(π^2/6)*t) + (-2*(log t)*(π^2/6)*(t)⁻¹)))*hpl
    [negOne] t + ((8 + (-1*t*((log t))^2) + (-2*(π^2/6)*t) + (6*(log t)*t)))*hpl [zero, one] t +
    ((-24 + (-12*(log t)) + (-1*(π^2/6)*(t)⁻¹) + (-18*(log t)*t) + (-9*t*((log t))^2) +
    (7*(π^2/6)*t)))*hpl [zero, negOne] t + (((-16*(log t)) + (-28*t*((log t))^2) + (-24*(log t)*t)
    + (-24*(log t)*(t)⁻¹) + (-12*((log t))^2*(t)⁻¹) + (8*(π^2/6)*t) + (8*(π^2/6)*(t)⁻¹)))*hpl
    [negOne, negOne] t + ((8 + (8*(log t)*t)))*hpl [zero, zero, negOne] t + ((-4 + (-4*(log
    t)*t)))*hpl [zero, one, one] t + ((-4 + (-6*t) + (-6*(t)⁻¹) + (-4*(log t)*t)))*hpl [zero, one,
    negOne] t + ((-4 + (-6*t) + (-6*(t)⁻¹) + (-4*(log t)*t)))*hpl [zero, negOne, one] t + ((28 +
    (36*t) + (36*(t)⁻¹) + (16*(log t)*(t)⁻¹) + (60*(log t)*t)))*hpl [zero, negOne, negOne] t +
    (((-6*t) + (-6*(t)⁻¹)))*hpl [negOne, zero, one] t + ((8 + (18*t) + (18*(t)⁻¹) + (8*(log
    t)*(t)⁻¹) + (24*(log t)*t)))*hpl [negOne, zero, negOne] t + (((48*(log t)*t) + (48*(log
    t)*(t)⁻¹)))*hpl [negOne, negOne, negOne] t + (((-4*(t)⁻¹) + (4*t)))*hpl [zero, zero, one,
    negOne] t + (((-4*(t)⁻¹) + (4*t)))*hpl [zero, zero, negOne, one] t + (((-40*t) +
    (8*(t)⁻¹)))*hpl [zero, zero, negOne, negOne] t + (((-2*(t)⁻¹) + (2*t)))*hpl [zero, one, zero,
    negOne] t + (((4*t) + (4*(t)⁻¹)))*hpl [zero, one, one, negOne] t + (((4*t) + (4*(t)⁻¹)))*hpl
    [zero, one, negOne, one] t + (((8*t) + (8*(t)⁻¹)))*hpl [zero, one, negOne, negOne] t +
    (((-2*(t)⁻¹) + (2*t)))*hpl [zero, negOne, zero, one] t + (((-20*t) + (4*(t)⁻¹)))*hpl [zero,
    negOne, zero, negOne] t + (((4*t) + (4*(t)⁻¹)))*hpl [zero, negOne, one, one] t + (((8*t) +
    (8*(t)⁻¹)))*hpl [zero, negOne, one, negOne] t + (((8*t) + (8*(t)⁻¹)))*hpl [zero, negOne,
    negOne, one] t + (((-84*t) + (-84*(t)⁻¹)))*hpl [zero, negOne, negOne, negOne] t + (((-8*t) +
    (-8*(t)⁻¹)))*hpl [negOne, zero, zero, negOne] t + (((4*t) + (4*(t)⁻¹)))*hpl [negOne, zero,
    one, one] t + (((4*t) + (4*(t)⁻¹)))*hpl [negOne, zero, one, negOne] t + (((4*t) +
    (4*(t)⁻¹)))*hpl [negOne, zero, negOne, one] t + (((-44*t) + (-44*(t)⁻¹)))*hpl [negOne, zero,
    negOne, negOne] t + (((-16*t) + (-16*(t)⁻¹)))*hpl [negOne, negOne, zero, negOne] t)

/-- The normalized expansion agrees with the low scalar kernel. -/
theorem i2P2Ul_lowKernel_eq_norm {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_lowKernel t = i2P2Ul_lowKernelNorm t := by
  rw [i2P2Ul_lowKernel_eq_raw ht]
  unfold i2P2Ul_lowKernelRaw i2P2Ul_lowKernelNorm
  congr 1
  simp only [i2P2Ul_low_trail_0, i2P2Ul_low_trail_00, i2P2Ul_low_trail_0010 ht,
  i2P2Ul_low_trail_00m0 ht, i2P2Ul_low_trail_010 ht, i2P2Ul_low_trail_0100 ht,
  i2P2Ul_low_trail_0110 ht, i2P2Ul_low_trail_01m0 ht, i2P2Ul_low_trail_0m0 ht,
  i2P2Ul_low_trail_0m00 ht, i2P2Ul_low_trail_0m10 ht, i2P2Ul_low_trail_0mm0 ht,
  i2P2Ul_low_trail_m0 ht, i2P2Ul_low_trail_m00 ht, i2P2Ul_low_trail_m000 ht, i2P2Ul_low_trail_m0m0
  ht, i2P2Ul_low_trail_mm0 ht, i2P2Ul_low_trail_mm00 ht, i2P2Ul_low_trail_mmm0 ht]
  ring

end QED.ThreeLoopD
