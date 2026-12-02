/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFull
public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Fubini
public import QED.ThreeLoopD.SetDMastersI12RHighSBadE3Closed
import QED.ThreeLoopD.SetDMastersI12RHighSGoodAn

/-!
# Set (d), master `I₁₂`: exact bulk split after the truncated cancellation

The weighted main term on the two-sector chart cancels the negative `Φ₀`
term of `R₁`. The unweighted main term on the full chart is the Mellin value.
The remaining chart terms are the two explicit faces.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The extra face on the truncated region, supported on its (s ≥ 1) part. -/
@[expose] noncomputable def i12HSRegFace (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  if p.2.1 < 1 then 0 else
    i12SecWt ε p.1 p.2.1 *
      ((((i12H p.1 : ℝ) : ℂ) ^ (2 * ε - 1) -
        ((1 - p.1 * p.2.1 : ℝ) : ℂ) ^ (-ε) * ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1)) *
        i12HSFt ε p.2.1 p.2.2)

/-- The face remaining from the unweighted integral outside the truncated region. -/
@[expose] noncomputable def i12HSTailFace (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε p.1 p.2.1 *
    (i12HSG1 ε 0 p.2.1 p.2.2 +
      (((i12H p.1 : ℝ) : ℂ) ^ (2 * ε - 1) - ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1)) *
        i12HSFt ε p.2.1 p.2.2)

/-- The Mellin expression for the positive cube term. -/
@[expose] noncomputable def i12HSBadMellinPos (ε : ℂ) : ℂ :=
  ∫ y in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    i12HSR1Mellin ε (y * (1 - y)) z * i12HSUParam ε (i12HSWofZ z)

private theorem i12HSBadW_main_face (ε : ℂ) (p : ℝ × ℝ × ℝ) :
    i12HSBadW ε p.1 p.2.1 p.2.2 =
      (i12HSMainWeighted ε p - i12HSMain ε p) + i12HSRegFace ε p := by
  unfold i12HSBadW i12HSMainWeighted i12HSMain i12HSRegFace
  by_cases hs : p.2.1 < 1 <;> simp only [hs, ite_true, ite_false, sub_zero, add_zero] <;> ring

private theorem i12HSGood_main_tail (ε : ℂ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ i12HSFullRegion \ i12HSReg) :
    i12HSGood ε p.1 p.2.1 p.2.2 = i12HSMain ε p - i12HSTailFace ε p := by
  obtain ⟨⟨hx, hs, hu⟩, hN⟩ := hp
  have hnot : ¬ p.2.1 < 1 := fun h =>
    hN (Or.inl ⟨hx, ⟨hs, h⟩, hu⟩)
  have hH := i12HS_h_pos (hx.2.trans (by norm_num))
  have hH₀ := i12HS_h_pos (x := 0) (by norm_num)
  have hA := i12HS_goodH_eq ε hs hu.1 hu.2 hH
  have hB := i12HS_goodH_eq ε hs hu.1 hu.2 hH₀
  simp only [ite_eq_right hnot] at hA hB
  have hA' : i12HSw ε p.2.2 *
      (((i12H p.1 : ℝ) : ℂ) ^ (-ε - 1) * i12HSD ε p.2.1 (i12HSk p.2.2 / i12H p.1)) =
      i12HSG1 ε p.1 p.2.1 p.2.2 -
        ((i12H p.1 : ℝ) : ℂ) ^ (2 * ε - 1) * i12HSFt ε p.2.1 p.2.2 := hA
  have hB' : i12HSw ε p.2.2 *
      (((i12H 0 : ℝ) : ℂ) ^ (-ε - 1) * i12HSD ε p.2.1 (i12HSk p.2.2 / i12H 0)) =
      i12HSG1 ε 0 p.2.1 p.2.2 -
        ((i12H 0 : ℝ) : ℂ) ^ (2 * ε - 1) * i12HSFt ε p.2.1 p.2.2 := hB
  unfold i12HSGood i12HSMain i12HSTailFace i12SecWt
  linear_combination
    ((p.1 : ℂ) ^ (ε - 1) * (p.2.1 : ℂ) ^ (2 * ε - 1)) * (hA' - hB')

/-- Exact bulk decomposition on the positive strip, after removing the truncated terms. -/
theorem i12HSBadF_eq_mellin_faces {ε : ℂ} (hε : ‖ε‖ < 1 / 200) (h0 : 0 < ε.re) :
    i12HSBadF ε = i12HSBadMellinPos ε + i12HSE1 ε +
      i12HSBeta (1 - ε) (1 - ε) * i12HSE3Closed ε -
      i12HSBeta ε ε * i12HSMphi ε / (1 - ε) +
      (∫ p in i12HSReg, i12HSRegFace ε p) +
      (∫ p in i12HSFullRegion \ i12HSReg, i12HSTailFace ε p) := by
  have hε' : ‖ε‖ < 1 / 100 := hε.trans (by norm_num)
  have h1 : ε.re < 1 / 3 :=
    (le_abs_self _).trans_lt ((abs_re_le_norm ε).trans_lt (hε'.trans (by norm_num)))
  obtain ⟨hW, hbad⟩ := i12HSBadF_eq_badW hε
  obtain ⟨hWmain, hvWmain⟩ := i12HS_main_weighted_integral hε' h0
  obtain ⟨hMain, hvMain⟩ := i12HS_main_full_integral h0 h1
  have hG := integrableOn_i12HSGood hε'
  have hReg : MeasurableSet i12HSReg :=
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).union
      measurableSet_i12HSDom
  have hFull : MeasurableSet i12HSFullRegion :=
    measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo)
  have hTail : MeasurableSet (i12HSFullRegion \ i12HSReg) := hFull.diff hReg
  have hMainR := hMain.mono_set i12HSReg_subset
  have hMainT := hMain.mono_set (sdiff_subset (s := i12HSFullRegion) (t := i12HSReg))
  have hGT := hG.mono_set (sdiff_subset (s := i12HSFullRegion) (t := i12HSReg))
  have hRF : IntegrableOn (i12HSRegFace ε) i12HSReg := by
    refine IntegrableOn.congr_fun ((hW.sub hWmain).add hMainR) ?_ hReg
    intro p _
    change i12HSBadW ε p.1 p.2.1 p.2.2 - i12HSMainWeighted ε p + i12HSMain ε p = _
    rw [i12HSBadW_main_face]
    ring
  have hTF : IntegrableOn (i12HSTailFace ε) (i12HSFullRegion \ i12HSReg) := by
    refine IntegrableOn.congr_fun (hMainT.sub hGT) ?_ hTail
    intro p hp
    change i12HSMain ε p - i12HSGood ε p.1 p.2.1 p.2.2 = _
    rw [i12HSGood_main_tail ε hp]
    ring
  have hRW : (∫ p in i12HSReg, i12HSBadW ε p.1 p.2.1 p.2.2) =
      (∫ p in i12HSReg, i12HSMainWeighted ε p) - (∫ p in i12HSReg, i12HSMain ε p) +
      (∫ p in i12HSReg, i12HSRegFace ε p) := by
    have hWsub : IntegrableOn (fun p => i12HSMainWeighted ε p - i12HSMain ε p) i12HSReg :=
      hWmain.sub hMainR
    rw [setIntegral_congr_fun hReg (fun p _ => i12HSBadW_main_face ε p),
      integral_add hWsub hRF, integral_sub hWmain hMainR]
  have hTG : (∫ p in i12HSFullRegion \ i12HSReg, i12HSGood ε p.1 p.2.1 p.2.2) =
      (∫ p in i12HSFullRegion \ i12HSReg, i12HSMain ε p) -
      (∫ p in i12HSFullRegion \ i12HSReg, i12HSTailFace ε p) := by
    rw [setIntegral_congr_fun hTail (fun _ hp => i12HSGood_main_tail ε hp),
      integral_sub hMainT hTF]
  rw [hbad, i12HS_R1_split hε' h0, hRW, hTG, hvWmain,
    setIntegral_sdiff hReg hMain i12HSReg_subset, hvMain, i12HSE3_closed h0 h1]
  rw [i12HSBadMellinPos, ← integral_i12HSR1_positive hε' h0]
  ring

end QED.ThreeLoopD
