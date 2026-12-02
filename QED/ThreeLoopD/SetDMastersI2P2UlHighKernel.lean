/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighAngular
public import QED.Polylog.HPLShuffle
import QED.Polylog.HPLLowWeight

/-!
# Harmonic polylogarithm form of the high-branch integrand

The three angular moments multiply the weighted and unweighted
simplex integrals. Three shuffle identities express the products
as words in the alphabet `{0,1,-1}`.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- Scalar kernel after integrating the affine angular logarithms. -/
@[expose] noncomputable def i2P2Ul_highKernel (t : ℝ) : ℝ :=
  let c := 2 * log (1-t) - log t
  let D := 2 * π^2 / 3 * log t - 8 * Li₃ t + 4 * log t * Li₂ t + log t^3 / 3 + 8 * zeta3
  (1 + t) / (2 * t * (1 - t)) *
    (log t^2 * ((2 * c + 2) * i2P2Ul_highAngularOne t +
      i2P2Ul_highAngularLog t - i2P2Ul_highAngularTwo t / 2) +
      2 * D * i2P2Ul_highAngularOne t)

/-- HPL expansion of the scalar high-branch kernel. -/
@[expose] noncomputable def i2P2Ul_highKernelHPL (a b t : ℝ) : ℝ :=
  let L := log t
  let M := hpl [one] t
  (-1 * 1/12 * (t⁻¹) * ((t + -1)⁻¹) * (t + 1) * ((5 * (L ^ 4) * t) + (24 * (L ^ 3) * M) + (-1 * 22
  * (L ^ 3) * t) + (-1 * 8 * (L ^ 3)) + (-1 * 24 * (L ^ 2) * a * t) + (-1 * 42 * (L ^ 2) * t) +
  (42 * (L ^ 2)) + (-1 * 48 * L * a * t) + (48 * L * a) + (-1 * 96 * L * b * t) + (-1 * 96 * b *
  t) + (96 * b)))
  + (2/3 * (t⁻¹ ^ 2) * ((t + 1) ^ 2) * ((L ^ 3) + (-1 * 3 * (L ^ 2)) + (-1 * 6 * L * a) + (-1 * 12
  * b))) * hpl [negOne] t
  + (2 * L * (t⁻¹) * ((t + -1)⁻¹) * (t + 1) * ((2 * L * t) + L + (2 * t) + -2)) * hpl [zero, one]
  t
  + (1/2 * (L ^ 2) * (t⁻¹ ^ 2) * (t + -3) * (t + 1)) * hpl [zero, negOne] t
  + (-1 * (L ^ 2) * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [negOne, negOne] t
  + (-1 * 8 * (t⁻¹) * ((t + -1)⁻¹) * (t + 1) * ((L * t) + t + -1)) * hpl [zero, zero, one] t
  + (-1 * 4 * L * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [zero, one, negOne] t
  + (-1 * 4 * L * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [zero, negOne, one] t
  + (-1 * 4 * L * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [negOne, zero, one] t
  + (8 * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [zero, zero, one, negOne] t
  + (8 * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [zero, zero, negOne, one] t
  + (8 * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [zero, negOne, zero, one] t
  + (8 * (t⁻¹ ^ 2) * ((t + 1) ^ 2)) * hpl [negOne, zero, zero, one] t

/-- The HPL expansion agrees with the integrated angular expression. -/
theorem i2P2Ul_highKernel_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_highKernel t = i2P2Ul_highKernelHPL (π^2/6) zeta3 t := by
  have h0 := ht.1.ne'
  have h1 := (sub_pos.mpr ht.2).ne'
  have hN : hpl [negOne] t ^ 2 = 2 * hpl [negOne, negOne] t := by
    have hh := hpl_mul_hpl [negOne] [negOne] ht
    simp [shuffle_cons_cons] at hh
    linear_combination hh
  have h2 := hpl_mul_hpl [negOne] [zero, one] ht
  have h3 := hpl_mul_hpl [negOne] [zero, zero, one] ht
  simp [shuffle_cons_cons] at h2 h3
  have h : i2P2Ul_highKernel t - i2P2Ul_highKernelHPL (π^2/6) zeta3 t =
      (t+1)^2 / t^2 *
        ((-log t^2 / 2) * (hpl [negOne] t^2 - 2 * hpl [negOne, negOne] t) +
          (-4 * log t) * (hpl [negOne] t * hpl [zero, one] t -
            (hpl [negOne, zero, one] t + hpl [zero, negOne, one] t +
              hpl [zero, one, negOne] t)) +
          8 * (hpl [negOne] t * hpl [zero, zero, one] t -
            (hpl [negOne, zero, zero, one] t + hpl [zero, negOne, zero, one] t +
              hpl [zero, zero, negOne, one] t + hpl [zero, zero, one, negOne] t))) := by
    have hlog : log (1-t) = -hpl [one] t := by rw [hpl_one ht, neg_neg]
    have hLi : Li₂ (-t) = -hpl [zero, negOne] t := by
      rw [hpl_zero_negOne ht, Li_two, neg_neg]
    unfold i2P2Ul_highKernel i2P2Ul_highKernelHPL i2P2Ul_highAngularOne
      i2P2Ul_highAngularTwo i2P2Ul_highAngularLog
    dsimp only
    rw [← hpl_negOne ht, hLi, ← Li_two, ← Li_three, ← hpl_zero_one ht,
      ← hpl_zero_zero_one ht, hlog]
    have h1' : t + -1 ≠ 0 := by linarith [ht.2]
    field_simp [h0, h1, h1']
    ring
  rw [hN] at h
  have he2 : hpl [negOne] t * hpl [zero, one] t =
      hpl [negOne, zero, one] t + hpl [zero, negOne, one] t +
        hpl [zero, one, negOne] t := by linear_combination h2
  have he3 : hpl [negOne] t * hpl [zero, zero, one] t =
      hpl [negOne, zero, zero, one] t + hpl [zero, negOne, zero, one] t +
        hpl [zero, zero, negOne, one] t + hpl [zero, zero, one, negOne] t := by
    linear_combination h3
  rw [he2, he3] at h
  simp only [sub_self, mul_zero, add_zero] at h
  exact sub_eq_zero.mp h

end QED.ThreeLoopD
