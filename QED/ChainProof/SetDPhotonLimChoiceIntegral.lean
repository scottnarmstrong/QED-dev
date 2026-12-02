/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimChoiceBound
public import QED.ChainProof.SetDPhotonLimJoint
import QED.ChainProof.SetDWardParamEuclidean

/-! # Integrability of the actual scalar terms after centered reflection -/

public section

open Complex Matrix MeasureTheory Set
open QED.ChainProof.SetDNest (sdSlots)
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop (mergeWeights)

namespace QED.ChainProof.SetDWard

private theorem sd_softWordConst_measurable (w : SdSoftWord) (i : Fin 7) :
    Measurable (fun z : Fin 8 → ℝ => sdSoftWordConst w z i) := by
  have ht (i : Fin 8) : Measurable (fun z : Fin 8 → ℝ => sdSoftLineShift w.o z i) := by
    simp_rw [sd_softLineShift_eq, sd_softU_eval]
    exact (sd_softEval_continuous _).measurable.div (sd_softEval_continuous _).measurable
  have hC (r s : Fin 4) (m₀ : ℝ) :
      Continuous (fun t : ℝ => sdSoftElectronConst m₀ t r s) := by
    unfold sdSoftElectronConst
    fun_prop
  induction i using Fin.lastCases with
  | last => simpa only [sdSoftWordConst, Fin.snoc_last] using
      (measurable_const : Measurable (fun _ : Fin 8 → ℝ => if w.bump then 0 else (1 : ℂ)))
  | cast i =>
    simp only [sdSoftWordConst, Fin.snoc_castSucc]
    refine Fin.addCases (m := 2) (n := 4) (motive := fun i =>
      Measurable (fun z : Fin 8 → ℝ => (Fin.addCases (sdSoftOpenConst w z)
        (sdSoftClosedConst w z) i : ℂ))) ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left, sdSoftOpenConst]
      exact (hC _ _ _).measurable.comp
        (measurable_const.mul (measurable_const.sub (ht _)))
    · intro k
      simp only [Fin.addCases_right, sdSoftClosedConst]
      split
      · exact measurable_const
      · exact (hC _ _ _).measurable.comp (measurable_const.mul (ht _))

private theorem sd_softWordLinear_continuous (w : SdSoftWord) (i : Fin 7) :
    Continuous (fun ℓ : Fin 3 → Fin 4 → ℝ => sdSoftWordLinear w ℓ i) := by
  have hw (a : Fin 3 → ℝ) (μ : Fin 4) :
      Continuous (fun ℓ : Fin 3 → Fin 4 → ℝ => sdWickLine a ℓ μ) := by
    unfold sdWickLine
    by_cases h : μ = 0 <;> simp only [wickArg, h, ↓reduceIte] <;> fun_prop
  have hl (a : Fin 3 → ℝ) (r s : Fin 4) :
      Continuous (fun ℓ : Fin 3 → Fin 4 → ℝ => sdSoftElectronLinear a r s ℓ) := by
    unfold sdSoftElectronLinear
    fun_prop
  induction i using Fin.lastCases with
  | last =>
    simp only [sdSoftWordLinear, Fin.snoc_last]
    split
    · exact continuous_const.mul (hw _ _)
    · exact continuous_const
  | cast i =>
    simp only [sdSoftWordLinear, Fin.snoc_castSucc]
    refine Fin.addCases (m := 2) (n := 4) (motive := fun i =>
      Continuous (fun ℓ : Fin 3 → Fin 4 → ℝ => (Fin.addCases (sdSoftOpenLinear w ℓ)
        (sdSoftClosedLinear w ℓ) i : ℂ))) ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left, sdSoftOpenLinear]
      exact hl _ _ _
    · intro k
      simp only [Fin.addCases_right, sdSoftClosedLinear]
      split
      · exact continuous_const
      · exact hl _ _ _

private theorem sd_softChoiceKernel_measurable (w : SdSoftWord) (T : Finset (Fin 7))
    (p : ℕ) :
    Measurable (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftChoiceKernel w T p q.1 q.2) := by
  have hV : Measurable (fun z : Fin 8 → ℝ =>
      symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z) := by
    let B (z : Fin 8 → ℝ) := coefVec (sdSoftAlpha w.o) z sdSoftTime
    let A (z : Fin 8 → ℝ) := symanzikMatrix (sdSoftAlpha w.o) z
    let C (z : Fin 8 → ℝ) := z 5 + z 6 + z 7
    have he (z : Fin 8 → ℝ) :
        B z ⬝ᵥ (A z)⁻¹ *ᵥ B z =
          (sdSoftEval (sdSoftFTerms w.o) z - symanzikU (sdSoftAlpha w.o) z * C z) /
            symanzikU (sdSoftAlpha w.o) z := by
      have hh := sd_softF_eval w.o z
      change symanzikU (sdSoftAlpha w.o) z * C z + B z ⬝ᵥ (A z).adjugate *ᵥ B z =
        sdSoftEval (sdSoftFTerms w.o) z at hh
      rw [← hh, add_sub_cancel_left, Matrix.inv_def, Ring.inverse_eq_inv',
        smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
      rfl
    have hv (z : Fin 8 → ℝ) :
        symanzikV (sdSoftAlpha w.o) (sdSoftOffset w.m) (sdSoftMass w.m w.M) z =
          w.M ^ 2 * C z + w.m ^ 2 *
            ((sdSoftEval (sdSoftFTerms w.o) z - symanzikU (sdSoftAlpha w.o) z * C z) /
              symanzikU (sdSoftAlpha w.o) z) := by
      rw [sd_softV_eq]
      change _ + _ * (B z ⬝ᵥ (A z)⁻¹ *ᵥ B z) = _
      rw [he]
    simp_rw [hv, sd_softU_eval]
    have hC : Continuous C := by unfold C; fun_prop
    exact (measurable_const.mul hC.measurable).add (measurable_const.mul
      (((sd_softEval_continuous _).measurable.sub
        ((sd_softEval_continuous _).measurable.mul hC.measurable)).div
          (sd_softEval_continuous _).measurable))
  have hQ : Continuous (fun q : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      euclQuad (symanzikMatrix (sdSoftAlpha w.o) q.1) q.2) := by
    simp_rw [sd_euclQuad_eq_weighted_lineSquares]
    fun_prop
  unfold sdSoftChoiceKernel
  exact ((Finset.measurable_prod _ fun i _ =>
    (sd_softWordLinear_continuous w i).measurable.comp measurable_snd).mul
      (Finset.measurable_prod _ fun i _ =>
        (sd_softWordConst_measurable w i).comp measurable_fst)).mul
      (((continuous_ofReal.measurable.comp
        (hQ.measurable.add (hV.comp measurable_fst))).pow_const
        _).inv)

private theorem sd_softChoiceKernel_extra_zero (w : SdSoftWord) (T : Finset (Fin 7))
    (h : ¬(Fin.last 6 ∈ T ↔ w.bump = true)) (p : ℕ)
    (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdSoftChoiceKernel w T p z ℓ = 0 := by
  by_cases ht : Fin.last 6 ∈ T
  · have hb : w.bump = false := Bool.eq_false_of_not_eq_true (fun hb => h (iff_of_true ht hb))
    have hg : sdSoftWordLinear w ℓ (Fin.last 6) = 0 := by
      simp only [sdSoftWordLinear, Fin.snoc_last, hb, Bool.false_eq_true, ite_false]
    simp only [sdSoftChoiceKernel, Finset.prod_eq_zero ht hg, zero_mul]
  · have hb : w.bump = true := by
      by_contra hb
      exact h (iff_of_false ht hb)
    have hg : sdSoftWordConst w z (Fin.last 6) = 0 := by
      simp only [sdSoftWordConst, Fin.snoc_last, hb, ↓reduceIte]
    have hh := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
    simp only [sdSoftChoiceKernel, Finset.prod_eq_zero hh hg, mul_zero, zero_mul]

private theorem sd_softChoiceKernel_bad_center_zero (w : SdSoftWord) (T : Finset (Fin 7))
    (i : Fin 4) (hi : sdSoftClosedIndex i ∈ T)
    (h : ¬(w.isNumDeriv i = false ∧ w.flip i = true))
    (p : ℕ) (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdSoftChoiceKernel w T p z ℓ = 0 := by
  have hzero : sdSoftWordLinear w ℓ (sdSoftClosedIndex i) = 0 := by
    simp only [sdSoftWordLinear, sdSoftClosedIndex, Fin.snoc_castSucc, Fin.addCases_right,
      sdSoftClosedLinear]
    by_cases hd : w.isNumDeriv i = false
    · have hnot : ¬w.flip i = true := fun hh => h ⟨hd, hh⟩
      have hsame : sdWeylBlock (w.closedPair i).1 = sdWeylBlock (w.closedPair i).2 := by
        by_contra hh
        exact hnot (bne_iff_ne.mpr hh)
      simp only [hd, Bool.false_eq_true, ite_false, sd_softElectronLinear_same_block _ hsame]
    · simp [Bool.eq_true_of_not_eq_false hd]
  simp only [sdSoftChoiceKernel, Finset.prod_eq_zero hi hzero, zero_mul]

theorem sd_softChoiceKernel_bad_diff_zero (w : SdSoftWord) (T : Finset (Fin 7))
    (hb : w.bump = false) (hf : ¬w.flip w.j = true) (p : ℕ)
    (z : Fin 8 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdSoftChoiceKernel w T p z ℓ = 0 := by
  have hd : w.isNumDeriv w.j = true := by simp [SdSoftWord.isNumDeriv, hb]
  by_cases ht : sdSoftClosedIndex w.j ∈ T
  · apply sd_softChoiceKernel_bad_center_zero w T w.j ht
    exact fun h => hf h.2
  · have hsame : sdWeylBlock (w.closedPair w.j).1 = sdWeylBlock (w.closedPair w.j).2 := by
      by_contra hh
      exact hf (bne_iff_ne.mpr hh)
    have hzero : sdSoftWordConst w z (sdSoftClosedIndex w.j) = 0 := by
      simp only [sdSoftWordConst, sdSoftClosedIndex, Fin.snoc_castSucc, Fin.addCases_right,
        sdSoftClosedConst, hd, ↓reduceIte, sd_gamma_entry_eq_zero_of_weylBlock hsame, neg_zero]
    have hh := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩
    simp only [sdSoftChoiceKernel, Finset.prod_eq_zero hh hzero, mul_zero, zero_mul]

private theorem sd_softMerged_pos_ae {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (o : Bool) :
    let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
    ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      (∀ i, 0 < Z x i) ∧ (symanzikMatrix (sdSoftAlpha o) (Z x)).PosDef := by
  intro Z
  have hspan (y : Fin 3 → ℝ) (h : ∀ i, ∑ k, (sdSoftAlpha o ∘ c) i k * y k = 0) :
      y = 0 := by
    have hall (i : Fin 8) : ∑ k, sdSoftAlpha o i k * y k = 0 := by
      obtain ⟨k, rfl⟩ := hc i
      exact h k
    have hz₀ : y 0 = 0 := by
      simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hall 0
    have hz₁ : y 1 = 0 := by
      simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hall 1
    have hz₂ : y 2 = 0 := by
      simpa [sdSoftAlpha, sdSoftRows, Fin.sum_univ_three] using hall 5
    funext k
    fin_cases k <;> assumption
  filter_upwards [sd_simplexPoint_pos_ae hn, ae_posDef_loopParam (sdSoftAlpha o ∘ c) hspan]
    with x hx hA
  refine ⟨fun i => ?_, by rw [← sd_symanzikMatrix_merge]; exact hA.2⟩
  obtain ⟨k, rfl⟩ := hc i
  unfold Z mergeWeights
  exact (hx.2 k).trans_le (Finset.single_le_sum (fun i _ => (hx.2 i).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

private theorem sd_softChoiceKernel_on_simplex_measurable {n : ℕ}
    (c : Fin (n + 1) → Fin 8) (w : SdSoftWord) (T : Finset (Fin 7)) :
    Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftChoiceKernel w T (n + 1) (mergeWeights c (simplexPoint q.1)) q.2) := by
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  let f (q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ)) := (Z q.1, q.2)
  have hZ : Continuous Z := by
    refine continuous_pi fun i => ?_
    unfold Z mergeWeights
    exact continuous_finsetSum _ fun i _ => QED.Integration.TwoLoop.continuous_simplexPoint _
  have hzF : Measurable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) => Z q.1) :=
    hZ.measurable.comp measurable_fst
  have hf : Measurable f := hzF.prodMk measurable_snd
  have hh := (sd_softChoiceKernel_measurable w T (n + 1)).comp hf
  exact hh

private theorem sd_integrable_softChoiceKernel_of_admissible {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (w : SdSoftWord)
    (hm : 0 < w.m) (hM : w.m ≤ w.M) (hslot : (sdSlots w.g w.j).2 = true)
    (hden : List.ofFn c = sdMomentDenom w.g w.j w.bump)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (T : Finset (Fin 7)) (hEven : Even T.card)
    (he : Fin.last 6 ∈ T ↔ w.bump = true)
    (hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T → w.isNumDeriv i = false ∧ w.flip i = true)
    (hd : w.bump = false → w.flip w.j = true) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftChoiceKernel w T (n + 1) (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  let μ := volume.restrict (simplexSet n)
  let Z (x : Fin n → ℝ) := mergeWeights c (simplexPoint x)
  have hme := sd_softChoiceKernel_on_simplex_measurable c w T
  have ha := sd_softChoice_admissible w T hslot hT he hEven hFlip hd
  have hi := sd_integrable_softRadialEnvelope hn c hc w.o hm w.g w.j w.bump
    (sdSoftChoiceState w T) (decide (0 ∈ T)) (decide (1 ∈ T)) ha hden
  obtain ⟨C, hC, hbounds⟩ := sd_softWord_factor_bounds w
  refine (hi.const_mul (C ^ 7)).mono' hme.aestronglyMeasurable ?_
  have hlen : (sdMomentDenom w.g w.j w.bump).length = n + 1 := by rw [← hden, List.length_ofFn]
  have hpa : ∀ᵐ q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) ∂(μ.prod volume),
      (∀ i, 0 < Z q.1 i) ∧ (symanzikMatrix (sdSoftAlpha w.o) (Z q.1)).PosDef :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (sd_softMerged_pos_ae hn c hc w.o)
  filter_upwards [hpa] with q hq
  have hc₂ := (sd_admissible_softMoment_degrees _ _ _ _ _ _ ha).2.2
  have hk := sd_softChoice_center_length w T hT he
  rw [hlen, hk] at hc₂
  have hkp : T.card / 2 ≤ n + 1 := by omega
  obtain ⟨hconst, hlinear⟩ := hbounds (Z q.1) (fun i => (hq.1 i).le) hq.2 q.2
  exact sd_softChoiceKernel_le w hm hM T (n + 1) hEven hkp hT he (Z q.1) hq.1 hq.2 q.2
    (zero_le_one.trans hC) hconst hlinear hlen

/-- Every term of the even reflected scalar word has an absolutely integrable
Euclidean kernel. The Weyl selection rule is supplied by the actual spin coefficient. -/
theorem sd_integrable_softChoiceKernel {n : ℕ} (hn : 0 < n)
    (c : Fin (n + 1) → Fin 8) (hc : Function.Surjective c) (w : SdSoftWord)
    (hm : 0 < w.m) (hM : w.m ≤ w.M) (hslot : (sdSlots w.g w.j).2 = true)
    (hden : List.ofFn c = sdMomentDenom w.g w.j w.bump)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0)
    (T : Finset (Fin 7)) (hEven : Even T.card) :
    Integrable (fun q : (Fin n → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdSoftChoiceKernel w T (n + 1) (mergeWeights c (simplexPoint q.1)) q.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  by_cases he : (Fin.last 6 ∈ T ↔ w.bump = true)
  swap
  · simp_rw [sd_softChoiceKernel_extra_zero w T he]
    exact integrable_zero _ _ _
  by_cases hT : ∀ i : Fin 4, sdSoftClosedIndex i ∈ T →
      w.isNumDeriv i = false ∧ w.flip i = true
  swap
  · push Not at hT
    obtain ⟨i, hi, hbad⟩ := hT
    simp_rw [sd_softChoiceKernel_bad_center_zero w T i hi (fun hh => hbad hh.1 hh.2)]
    exact integrable_zero _ _ _
  by_cases hd : w.bump = false → w.flip w.j = true
  swap
  · push Not at hd
    simp_rw [sd_softChoiceKernel_bad_diff_zero w T hd.1 hd.2]
    exact integrable_zero _ _ _
  exact sd_integrable_softChoiceKernel_of_admissible hn c hc w hm hM hslot hden hFlip T hEven
    he hT hd

end QED.ChainProof.SetDWard

end
