/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceWeight
import QED.ThreeLoopD.SetDMastersI12RHighSGoodAn
import QED.ThreeLoopD.SetDMastersI12RHighSBadDom

/-!
# Set (d), master I₁₂: joining the two bulk faces

The common scale difference is integrated over the whole face \(s>1\).
The truncation weight has support on the reflected sector. The part left
after these two evaluations contains only the fixed scale \(h₀\).
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The fixed-scale main term on the untruncated tail. -/
@[expose] noncomputable def i12HSFaceTailMain (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  i12SecWt ε p.1 p.2.1 * i12HSG1 ε 0 p.2.1 p.2.2

private theorem i12HSFaceJoin_plane_null :
    volume {p : ℝ × ℝ × ℝ | p.2.1 = 1} = 0 := by
  have he : {p : ℝ × ℝ × ℝ | p.2.1 = 1} =
      (univ : Set ℝ) ×ˢ (({1} : Set ℝ) ×ˢ (univ : Set ℝ)) := by ext p; simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    measure_singleton, zero_mul, mul_zero]

/-- The tail is the full face with the reflected sector removed, up to \(s=1\). -/
theorem i12HSFaceTail_region :
    (i12HSFullRegion \ i12HSReg) =ᵐ[(volume : Measure (ℝ × ℝ × ℝ))]
      (i12HSFaceRegion \ i12HSDom) := by
  have hn : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.2.1 ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using i12HSFaceJoin_plane_null
  filter_upwards [hn] with p hp
  apply propext
  constructor
  · intro h
    obtain ⟨⟨hx, hs, hu⟩, hN⟩ := h
    have hlt : ¬ p.2.1 < 1 := fun hh => hN (Or.inl ⟨hx, ⟨hs, hh⟩, hu⟩)
    exact ⟨⟨hx, lt_of_le_of_ne (le_of_not_gt hlt) hp.symm, hu⟩, fun h => hN (Or.inr h)⟩
  · rintro ⟨⟨hx, hs, hu⟩, hN⟩
    have hs' : 1 < p.2.1 := hs
    refine ⟨⟨hx, zero_lt_one.trans hs', hu⟩, ?_⟩
    rintro (hc | hd)
    · exact (not_lt_of_ge hs'.le) hc.2.1.2
    · exact hN hd

private theorem i12HSFaceJoin_dom_subset : i12HSDom ⊆ i12HSFaceRegion := by
  rw [i12HSDom_eq]
  rintro p ⟨hx, hs, hu⟩
  exact ⟨hx, hs.1, hu⟩

private theorem i12HSFaceJoin_reg_eq (ε : ℂ) :
    EqOn (i12HSRegFace ε) (fun p => i12HSFaceDelta ε p + i12HSFaceWeight ε p) i12HSDom := by
  intro p hp
  have hs : ¬ p.2.1 < 1 := not_lt_of_ge (show 1 < p.2.1 from hp.1).le
  simp only [i12HSRegFace, hs, ite_false, i12HSFaceDelta, i12HSFaceWeight]
  ring

private theorem i12HSFaceJoin_tail_eq (ε : ℂ) (p : ℝ × ℝ × ℝ) :
    i12HSTailFace ε p = i12HSFaceDelta ε p + i12HSFaceTailMain ε p := by
  unfold i12HSTailFace i12HSFaceDelta i12HSFaceTailMain
  ring

private theorem i12HSFaceJoin_good_eq (ε : ℂ) {p : ℝ × ℝ × ℝ}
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

/-- The two bulk faces combine into the scale difference, the truncation
weight, and the fixed-scale tail. The latter is absolutely integrable. -/
theorem i12HSFaceJoin {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re) :
    IntegrableOn (i12HSFaceTailMain ε) (i12HSFullRegion \ i12HSReg) ∧
    (∫ p in i12HSReg, i12HSRegFace ε p) +
      (∫ p in i12HSFullRegion \ i12HSReg, i12HSTailFace ε p) =
      (∫ p in i12HSFaceRegion, i12HSFaceDelta ε p) +
        (∫ p in i12HSDom, i12HSFaceWeight ε p) +
        (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) := by
  have h1 : ε.re < 1 / 3 :=
    (le_abs_self _).trans_lt ((abs_re_le_norm ε).trans_lt (hε.trans (by norm_num)))
  have hiD := (integral_i12HSFaceDelta h0 h1).1
  have hiW := (integral_i12HSFaceWeight h0 h1).1
  have hiM := (i12HS_main_full_integral h0 h1).1
  have hiG := integrableOn_i12HSGood hε
  have hReg : MeasurableSet i12HSReg :=
    (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)).union
      measurableSet_i12HSDom
  have hFull : MeasurableSet i12HSFullRegion :=
    measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo)
  have hTail : MeasurableSet (i12HSFullRegion \ i12HSReg) := hFull.diff hReg
  have hRest := Measure.restrict_congr_set i12HSFaceTail_region
  have hiDT : IntegrableOn (i12HSFaceDelta ε) (i12HSFullRegion \ i12HSReg) := by
    unfold IntegrableOn
    rw [hRest]
    exact hiD.mono_set sdiff_subset
  have hiR : IntegrableOn (i12HSRegFace ε) i12HSDom :=
    IntegrableOn.congr_fun ((hiD.mono_set i12HSFaceJoin_dom_subset).add hiW)
      (i12HSFaceJoin_reg_eq ε).symm measurableSet_i12HSDom
  have he0 : EqOn (i12HSRegFace ε) (fun _ => 0) i12Cube := by
    intro p hp
    have hs : p.2.1 < 1 := hp.2.1.2
    simp only [i12HSRegFace, hs, ite_true]
  have hi0 : IntegrableOn (i12HSRegFace ε) i12Cube :=
    IntegrableOn.congr_fun (by exact integrable_zero _ _ _) he0.symm
      (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have hiT : IntegrableOn (i12HSTailFace ε) (i12HSFullRegion \ i12HSReg) := by
    refine IntegrableOn.congr_fun ((hiM.mono_set sdiff_subset).sub (hiG.mono_set sdiff_subset))
      ?_ hTail
    intro p hp
    change i12HSMain ε p - i12HSGood ε p.1 p.2.1 p.2.2 = _
    rw [i12HSFaceJoin_good_eq ε hp]
    ring
  have hiTail : IntegrableOn (i12HSFaceTailMain ε) (i12HSFullRegion \ i12HSReg) := by
    refine IntegrableOn.congr_fun (hiT.sub hiDT) ?_ hTail
    intro p _
    change i12HSTailFace ε p - i12HSFaceDelta ε p = _
    rw [i12HSFaceJoin_tail_eq]
    ring
  refine ⟨hiTail, ?_⟩
  have he1 : (∫ p in i12HSReg, i12HSRegFace ε p) =
      (∫ p in i12HSDom, i12HSFaceDelta ε p) + (∫ p in i12HSDom, i12HSFaceWeight ε p) := by
    rw [setIntegral_union disjoint_i12Cube_i12HSDom measurableSet_i12HSDom hi0 hiR,
      setIntegral_congr_fun
        (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)) he0,
      integral_zero, zero_add, setIntegral_congr_fun measurableSet_i12HSDom
        (i12HSFaceJoin_reg_eq ε), integral_add (hiD.mono_set i12HSFaceJoin_dom_subset) hiW]
  have he2 : (∫ p in i12HSFullRegion \ i12HSReg, i12HSTailFace ε p) =
      (∫ p in i12HSFaceRegion, i12HSFaceDelta ε p) -
        (∫ p in i12HSDom, i12HSFaceDelta ε p) +
        (∫ p in i12HSFullRegion \ i12HSReg, i12HSFaceTailMain ε p) := by
    rw [setIntegral_congr_fun hTail (fun p _ => i12HSFaceJoin_tail_eq ε p),
      integral_add hiDT hiTail, hRest,
      setIntegral_sdiff measurableSet_i12HSDom hiD i12HSFaceJoin_dom_subset]
  rw [he1, he2]
  ring

end QED.ThreeLoopD
