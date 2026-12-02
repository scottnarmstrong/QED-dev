/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceCoeffs
public import QED.Polylog.HPLLowWeight
import QED.ThreeLoopD.SetDMastersI12RHighSBadOuterCov
import QED.ThreeLoopD.SetDMastersI12RHighTValThree

/-!
# Set (d), master I₁₂: face coefficient in the unit coordinate

The three logarithms in the face density become HPLs of weight one
after the beta-prime scale change.
-/

public section

open Set Real Complex MeasureTheory QED.Polylog.HPL

namespace QED.ThreeLoopD

open Letter

/-- The logarithm of the ratio in the unit coordinate. -/
@[expose] noncomputable def i12HSBadFaceLogR (x : ℝ) : ℝ :=
  Real.log 2 + hpl [zero] x + hpl [one] x

/-- The logarithm of one plus the ratio in the unit coordinate. -/
@[expose] noncomputable def i12HSBadFaceLogS (x : ℝ) : ℝ :=
  hpl [negOne] x + hpl [one] x

private theorem i12HSBadFaceLogR_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (i12Rk x) = i12HSBadFaceLogR x := by
  rw [i12_log_i12Rk hx, i12HSBadFaceLogR, hpl_zero, hpl_one hx]
  ring

private theorem i12HSBadFaceLogS_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (i12Rk x + 1) = i12HSBadFaceLogS x := by
  rw [add_comm _ (1 : ℝ), i12TV_log_one_add_i12Rk hx, i12HSBadFaceLogS,
    hpl_negOne hx, hpl_one hx]
  ring

private theorem i12HSBadFaceLogHalf_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 + i12Rk x / 2) = hpl [one] x := by
  have h₁ := (sub_pos.mpr hx.2).ne'
  have he : 1 + i12Rk x / 2 = (1 - x)⁻¹ := by
    unfold i12Rk
    field_simp [h₁]
    ring
  rw [he, Real.log_inv, hpl_one hx]

/-- Subtracted power coefficient in the unit coordinate. -/
@[expose] noncomputable def i12HSBadFaceScalePhiC (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 0 else
    (1 + x) ^ 2 / (2 * x * (1 - x)) * (-3 * i12HSBadFaceLogS x) ^ n / n.factorial -
      (i12Rk x + 2) * (-3 * i12HSBadFaceLogR x) ^ n / n.factorial +
      3 * (-3 * i12HSBadFaceLogR x) ^ (n - 1) / (n - 1).factorial

/-- Exponential and geometric moment coefficient in the unit coordinate. -/
@[expose] noncomputable def i12HSBadFaceScaleMomentC (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (∑ j ∈ Finset.range (i + 1), i12HSBadFaceLogR x ^ j / j.factorial) *
      hpl [one] x ^ (n - i + 1) / (n - i + 1).factorial

/-- Real density after transporting the nth face Taylor coefficient. -/
@[expose] noncomputable def i12HSBadFaceScaleDensity (n : ℕ) (x : ℝ) : ℝ :=
  2 / (x * (1 - x)) * ∑ i ∈ Finset.range (n + 1),
    i12HSBadFaceScalePhiC i x * i12HSBadFaceScaleMomentC (n - i) x

private theorem i12HSBadFaceScalePhiC_eq (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadFacePhiC (i12Rk x) n = i12HSBadFaceScalePhiC n x := by
  have h₁ := (sub_pos.mpr hx.2).ne'
  have h : (i12Rk x + 1) ^ 2 / i12Rk x = (1 + x) ^ 2 / (2 * x * (1 - x)) := by
    unfold i12Rk
    field_simp [hx.1.ne', h₁]
    ring
  unfold i12HSBadFacePhiC i12HSBadFaceScalePhiC
  rw [i12HSBadFaceLogR_eq hx, i12HSBadFaceLogS_eq hx, h]

private theorem i12HSBadFaceScaleMomentC_eq (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadFaceMomentC (i12Rk x) n = i12HSBadFaceScaleMomentC n x := by
  simp only [i12HSBadFaceMomentC, i12HSBadFaceScaleMomentC, i12HSBadFaceLogR_eq hx,
    i12HSBadFaceLogHalf_eq hx]

private theorem i12HSBadFaceScale_point (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (2 / (1 - x) ^ 2 : ℝ) • i12HSBadCoeff (fun e => i12HSBadFaceOuter e (i12Rk x)) n =
      (i12HSBadFaceScaleDensity n x : ℂ) := by
  rw [i12HSBadFaceOuter_coeff (i12Rk_pos hx), Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  unfold i12HSBadFaceScaleDensity
  simp only [i12HSBadFaceScalePhiC_eq _ hx, i12HSBadFaceScaleMomentC_eq _ hx, ← mul_assoc]
  have h₁ := (sub_pos.mpr hx.2).ne'
  have hh : 2 / (1 - x) ^ 2 * (i12Rk x / 2)⁻¹ = 2 / (x * (1 - x)) := by
    unfold i12Rk
    field_simp [hx.1.ne', h₁]
  rw [hh]

theorem i12HSBadFaceScale_integral (n : ℕ) :
    IntegrableOn (i12HSBadFaceScaleDensity n) (Ioo 0 1) ∧
      i12HSBadCoeff i12HSBadFaceHol n =
        ((∫ x in Ioo (0 : ℝ) 1, i12HSBadFaceScaleDensity n x) : ℂ) := by
  obtain ⟨hi, hv⟩ := i12HSBadFace_outer_jet n
  obtain ⟨hc, hd⟩ := i12HSBad_FaceScale_cov
    (fun r => i12HSBadCoeff (fun e => i12HSBadFaceOuter e r) n)
  have he := fun x hx => i12HSBadFaceScale_point n (x := x) hx
  refine ⟨IntegrableOn.iff_ofReal.mpr ((hc.mp hi).congr_fun he measurableSet_Ioo), ?_⟩
  rw [hv, hd, setIntegral_congr_fun measurableSet_Ioo he, integral_complex_ofReal]

end QED.ThreeLoopD
