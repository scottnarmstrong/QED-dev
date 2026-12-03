/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6ValueKernel

/-!
# Reduction of the constant coefficient to a two-dimensional integral

The two-photon kernel is positive on the open orthant. The evaluation of
its massive-parameter fiber can therefore be used inside Tonelli's theorem.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace QED.ThreeLoopE

private theorem i6_lintegral_pos_Ioi {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hp : ∀ a : ℝ, 0 < a → 0 < g a) :
    0 < ∫⁻ a in Ioi (0 : ℝ), g a := by
  rw [setLIntegral_pos_iff hg]
  have hs : Ioo (0 : ℝ) 1 ⊆ Function.support g ∩ Ioi 0 :=
    fun a ha => ⟨(hp a ha.1).ne', ha.1⟩
  have hv : 0 < volume (Ioo (0 : ℝ) 1) := by simp
  exact hv.trans_le (measure_mono hs)

private theorem i6_twoPhotonZero_pos {a c n : ℝ} (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) :
    0 < i6TwoPhotonZero a c n := by
  let g (m l : ℝ) := ENNReal.ofReal ((i6U a 1 c l m n * i6F a 1 c l m n)⁻¹)
  have hg : Measurable (fun z : ℝ × ℝ => g z.1 z.2) := by unfold g i6U i6F; fun_prop
  rw [← ENNReal.ofReal_pos, ← i6_lintegral_twoPhotonZero ha hc hn]
  apply i6_lintegral_pos_Ioi (hg.lintegral_prod_right')
  intro m hm
  have hgm : Measurable (g m) := by unfold g i6U i6F; fun_prop
  apply i6_lintegral_pos_Ioi hgm
  intro l hl
  unfold g i6U i6F
  rw [ENNReal.ofReal_pos]
  positivity

private theorem i6_fin_three_split (g : (Fin 3 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w in {w : Fin 3 → ℝ | ∀ i, 0 < w i}, g w) =
      ∫⁻ w in {w : Fin 2 → ℝ | ∀ i, 0 < w i}, ∫⁻ a in Ioi (0 : ℝ), g (Fin.cons a w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm e
  have hes (q : ℝ × (Fin 2 → ℝ)) : e.symm q = Fin.cons q.1 q.2 :=
    @Fin.insertNth_zero' 2 ℝ q.1 q.2
  have hw : e.symm ⁻¹' {w : Fin 3 → ℝ | ∀ i, 0 < w i} =
      Ioi (0 : ℝ) ×ˢ {w : Fin 2 → ℝ | ∀ i, 0 < w i} := by
    ext q
    change (∀ i, 0 < e.symm q i) ↔ 0 < q.1 ∧ ∀ i, 0 < q.2 i
    rw [hes, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding, hw]
  change (∫⁻ q in Ioi (0 : ℝ) ×ˢ {w : Fin 2 → ℝ | ∀ i, 0 < w i},
    g (e.symm q) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod_symm (fun q => g (e.symm q)) (hg.comp e.symm.measurable).aemeasurable]
  simp only [hes]

private theorem i6_fin_two_split (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) :
    (∫⁻ w in {w : Fin 2 → ℝ | ∀ i, 0 < w i}, g (w 0) (w 1)) =
      ∫⁻ n in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ), g n c := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have he := (volume_preserving_finTwoArrow ℝ).symm e
  have hw : e.symm ⁻¹' {w : Fin 2 → ℝ | ∀ i, 0 < w i} = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext q
    change (∀ i : Fin 2, 0 < e.symm q i) ↔ (0 < q.1 ∧ 0 < q.2)
    rw [Fin.forall_fin_two]
    rfl
  rw [← he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding, hw]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), g p.1 p.2 ∂(volume.prod volume)) = _
  rw [setLIntegral_prod (fun p : ℝ × ℝ => g p.1 p.2) hg.aemeasurable]

/-- At zero regulator only the two massive variables remain. -/
theorem setEI6F_zero_eq_aDilog :
    setEI6F 0 = ((∫⁻ n in Ioi (0 : ℝ), ∫⁻ c in Ioi (0 : ℝ),
      ENNReal.ofReal (i6ValueADilog c n)).toReal : ℂ) := by
  rw [setEI6F_zero_eq_twoPhoton]
  let g (w : Fin 3 → ℝ) := ENNReal.ofReal (i6TwoPhotonZero (w 0) (w 2) (w 1))
  have hg : Measurable g := by unfold g i6TwoPhotonZero QED.ThreeLoopD.i3VLI; fun_prop
  congr 2
  change (∫⁻ w in {w : Fin 3 → ℝ | ∀ i, 0 < w i}, g w) = _
  rw [i6_fin_three_split g hg]
  have he (w : Fin 2 → ℝ) : ∀ a : ℝ, g (Fin.cons a w) =
      ENNReal.ofReal (i6TwoPhotonZero a (w 1) (w 0)) := fun _ => rfl
  simp_rw [he]
  let G (n c : ℝ) := ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (i6TwoPhotonZero a c n)
  have hF : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (i6TwoPhotonZero q.2 q.1.2 q.1.1)) := by
    unfold i6TwoPhotonZero QED.ThreeLoopD.i3VLI
    fun_prop
  have hf : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := hF.lintegral_prod_right'
  change (∫⁻ w in {w : Fin 2 → ℝ | ∀ i, 0 < w i}, G (w 0) (w 1)) = _
  rw [i6_fin_two_split G hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun n hn => ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc => ?_
  have hi := i6_integral_aFiber hc hn
  rw [← hi.2, ofReal_integral_eq_lintegral_ofReal hi.1]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => (i6_twoPhotonZero_pos ha hc hn).le

end QED.ThreeLoopE
