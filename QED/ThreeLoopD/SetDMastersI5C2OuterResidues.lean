/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2OuterAlg
public import QED.ThreeLoopD.SetDMastersI5C2OuterExact
import QED.ThreeLoopD.SetDMastersI5C2OuterFactors

/-!
# Partial fractions for the outer rational prefactors

The thirteen outer terms use five rational prefactors up to scaling.
Only zero, one, and the negative inverse pole occur in their
decompositions.
-/

public section

open Set Real

namespace QED.ThreeLoopD

open I5C2Pole

private theorem outerKernel_zero (s v : ℝ) : kernel s .zero v = ((v⁻¹ : ℝ) : ℂ) := by
  simp [kernel, position]

private theorem outerKernel_one (s v : ℝ) : kernel s .one v = (((v - 1)⁻¹ : ℝ) : ℂ) := by
  simp [kernel, position, Complex.ofReal_sub]

private theorem outerKernel_negInv {s : ℝ} (hs : s ∈ Ioo 0 1) (v : ℝ) :
    kernel s .negInv v = ((s ^ 2 / (1 + s ^ 2 * v) : ℝ) : ℂ) := by
  simp only [kernel, position, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_inj]
  have hs0 := hs.1
  have he : v - (-(s ^ 2)⁻¹) = (1 + s ^ 2 * v) / s ^ 2 := by
    field_simp
    ring
  rw [he, inv_div]

theorem i5C2_outerBase_residues {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2OuterBase s v * (1 - v) : ℝ) = kernel s .negInv v / 2 := by
  rw [outerKernel_negInv hs]
  norm_cast
  have hn : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
  unfold i5C2OuterBase
  field_simp [hn]

theorem i5C2_outerCarrier_residues {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2OuterBase s v * (2 * ((1 + s ^ 2) / s ^ 2)) : ℝ) =
      kernel s .negInv v - kernel s .one v := by
  rw [outerKernel_negInv hs, outerKernel_one]
  norm_cast
  have hs0 := hs.1
  have hn : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
  have hn' : v - 1 ≠ 0 := (sub_lt_zero.mpr hv.2).ne
  have hb : 1 + s ^ 2 * v ≠ 0 := (I5C2OuterFactor.value_pos hs hv .b).ne'
  unfold i5C2OuterBase
  field_simp [hn, hn', hb]
  ring

theorem i5C2_outerDiagonal_residues {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2OuterBase s v * (-2 * v * ((1 + s ^ 2 * v ^ 2) / (s ^ 2 * v ^ 2))) : ℝ) =
      -kernel s .zero v + kernel s .one v + kernel s .negInv v := by
  rw [outerKernel_negInv hs, outerKernel_one, outerKernel_zero]
  norm_cast
  norm_num
  have hs0 := hs.1
  have hv0 := hv.1
  have hn : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
  have hn' : v - 1 ≠ 0 := (sub_lt_zero.mpr hv.2).ne
  have hb : 1 + s ^ 2 * v ≠ 0 := (I5C2OuterFactor.value_pos hs hv .b).ne'
  unfold i5C2OuterBase
  field_simp [hn, hn', hb]
  ring

theorem i5C2_outerImag_residues {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2OuterBase s v * (-4 * (1 / s ^ 2 - 1)) : ℝ) =
      2 * I5C2OuterScalar.value s .residueRatio * (kernel s .one v - kernel s .negInv v) := by
  rw [outerKernel_negInv hs, outerKernel_one, I5C2OuterScalar.value]
  norm_cast
  norm_num
  have hs0 := hs.1
  have hn : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
  have hn' : v - 1 ≠ 0 := (sub_lt_zero.mpr hv.2).ne
  have hb : 1 + s ^ 2 * v ≠ 0 := (I5C2OuterFactor.value_pos hs hv .b).ne'
  have hp : 1 + s ^ 2 ≠ 0 := by positivity
  unfold i5C2OuterBase
  field_simp [hn, hn', hb, hp]
  ring

theorem i5C2_outerDilog_residues {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    (i5C2OuterBase s v * (8 * v * ((1 + s ^ 2 * v ^ 2) / (s ^ 2 * v ^ 2)) -
      4 / (s ^ 2 * v)) : ℝ) =
      2 * kernel s .zero v + (-3 + I5C2OuterScalar.value s .residueRatio) * kernel s .one v +
        (-3 - I5C2OuterScalar.value s .residueRatio) * kernel s .negInv v := by
  rw [outerKernel_negInv hs, outerKernel_one, outerKernel_zero, I5C2OuterScalar.value]
  norm_cast
  norm_num
  have hs0 := hs.1
  have hv0 := hv.1
  have hn : 1 - v ≠ 0 := (sub_pos.mpr hv.2).ne'
  have hn' : v - 1 ≠ 0 := (sub_lt_zero.mpr hv.2).ne
  have hb : 1 + s ^ 2 * v ≠ 0 := (I5C2OuterFactor.value_pos hs hv .b).ne'
  have hp : 1 + s ^ 2 ≠ 0 := by positivity
  unfold i5C2OuterBase
  field_simp [hn, hn', hb, hp]
  ring

end QED.ThreeLoopD
