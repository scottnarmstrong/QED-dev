/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I2Family
public import QED.DimReg.ThreeLoopVal8D8ChengWu
import QED.DimReg.CubeSplit

/-!
# The I₂ projective integral in triangle coordinates

Fix the sum of the three triangle parameters and replace the first
triangle coordinate by `(1 - w) x`. The real Jacobian is `1 - w`.
-/

public section

open Complex MeasureTheory Set QED.DimReg QED.Integration.ChengWu
open QED.Integration.Feynman (simplexPoint)

namespace QED.ThreeLoopD

private def i2Free : Finset (Fin 5) := {2, 3, 4}

private theorem i2Free_compl : i2Freeᶜ = {0, 1} := by decide +kernel

private theorem i2Triangle_mem (y : Fin 5 → ℝ) :
    y ∈ subsetChengWuSet i2Free ↔ (∀ i, 0 < y i) ∧ y 0 + y 1 < 1 := by
  unfold subsetChengWuSet
  rw [i2Free_compl]
  simp

private def i2UnitDom : Set (Fin 5 → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ y 0 < 1 ∧ y 1 < 1}

private theorem measurableSet_i2UnitDom : MeasurableSet i2UnitDom := by
  have h : i2UnitDom = posOrthant 5 ∩
      ((fun y : Fin 5 → ℝ => y 0) ⁻¹' Iio (1 : ℝ) ∩
        (fun y : Fin 5 → ℝ => y 1) ⁻¹' Iio (1 : ℝ)) := by
    ext y
    simp [i2UnitDom, mem_posOrthant]
  rw [h]
  exact (measurableSet_posOrthant 5).inter
    (((measurable_pi_apply 0) measurableSet_Iio).inter
      ((measurable_pi_apply 1) measurableSet_Iio))

private def i2Stick (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Function.update y 0 ((1 - y 1) * y 0)

private def i2StickBase (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Function.update (Function.update y 0 (-y 0)) 1 (1 - y 1)

private theorem i2Stick_hasFDerivAt (y : Fin 5 → ℝ) :
    HasFDerivAt i2Stick (splitDeriv 0 1 (i2StickBase y)) y := by
  rw [hasFDerivAt_pi']
  intro k
  by_cases hk : k = 0
  · subst k
    have H := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 5) y).const_sub 1).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) y)
    convert H using 1
    · funext x
      simp [i2Stick]
    · ext v
      simp [i2StickBase, splitDeriv_apply_self]
  · have H := hasFDerivAt_apply (𝕜 := ℝ) k y
    convert H using 1
    · funext x
      simp [i2Stick, Function.update_of_ne hk]
    · ext v
      simp [splitDeriv_apply_ne hk]

private theorem i2Stick_inj : InjOn i2Stick i2UnitDom := by
  intro y hy z _ h
  have he (k : Fin 5) (hk : k ≠ 0) : y k = z k := by
    simpa [i2Stick, Function.update_of_ne hk] using congrFun h k
  have h1 := he 1 (by decide)
  funext k
  by_cases hk : k = 0
  · subst k
    have H := congrFun h 0
    simp only [i2Stick, Function.update_self] at H
    rw [← h1] at H
    exact mul_left_cancel₀ (sub_pos.mpr hy.2.2).ne' H
  · exact he k hk

private theorem i2Stick_image : i2Stick '' i2UnitDom = subsetChengWuSet i2Free := by
  ext y
  rw [i2Triangle_mem]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := sub_pos.mpr hz.2.2
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst i
        exact mul_pos h1 (hz.1 0)
      · simpa [i2Stick, Function.update_of_ne hi] using hz.1 i
    · change (1 - z 1) * z 0 + z 1 < 1
      nlinarith [mul_lt_mul_of_pos_left hz.2.1 h1]
  · rintro ⟨hy, h01⟩
    have h1 : y 1 < 1 := by linarith [hy 0]
    refine ⟨Function.update y 0 (y 0 / (1 - y 1)), ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
    · by_cases hi : i = 0
      · subst i
        exact div_pos (hy 0) (sub_pos.mpr h1)
      · simpa [Function.update_of_ne hi] using hy i
    · change y 0 / (1 - y 1) < 1
      exact (div_lt_one (sub_pos.mpr h1)).2 (by linarith)
    · exact h1
    · funext i
      by_cases hi : i = 0
      · subst i
        change (1 - y 1) * (y 0 / (1 - y 1)) = y 0
        field_simp [(sub_pos.mpr h1).ne']
      · simp [i2Stick, Function.update_of_ne hi]

private theorem i2Stick_integral (f : (Fin 5 → ℝ) → ℂ) :
    (∫ y in subsetChengWuSet i2Free, f y) =
      ∫ y in i2UnitDom, (1 - y 1) • f (i2Stick y) := by
  rw [← i2Stick_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_i2UnitDom
      (fun y _ => (i2Stick_hasFDerivAt y).hasFDerivWithinAt) i2Stick_inj]
  refine setIntegral_congr_fun measurableSet_i2UnitDom fun y hy => ?_
  rw [det_splitDeriv (by decide : (0 : Fin 5) ≠ 1)]
  change |1 - y 1| • _ = _
  rw [abs_of_pos (sub_pos.mpr hy.2.2)]

private noncomputable def i2Tuple : (Fin 5 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))))))

private theorem i2Tuple_apply (y : Fin 5 → ℝ) :
    i2Tuple y = (y 0, y 1, y 2, y 3, y 4) := rfl

private theorem i2Tuple_mp : MeasurePreserving i2Tuple volume volume := by
  unfold i2Tuple
  have hs (n : ℕ) :
      MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
        volume (volume.prod volume) := by
    simpa only [volume_pi] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
  have hid := MeasurePreserving.id (volume : Measure ℝ)
  have h3 := (hid.prod (volume_preserving_finTwoArrow ℝ)).comp (hs 2)
  have h4 := (hid.prod h3).comp (hs 3)
  exact (hid.prod h4).comp (hs 4)

private theorem i2Tuple_preimage : i2Tuple ⁻¹' i2Dom = i2UnitDom := by
  ext y
  rw [mem_preimage, i2Tuple_apply]
  simp only [i2Dom, mem_prod, mem_Ioo, mem_Ioi, i2UnitDom, mem_ofPred_eq, Fin.forall_fin_succ,
    Fin.forall_fin_zero]
  change ((0 < y 0 ∧ y 0 < 1) ∧ (0 < y 1 ∧ y 1 < 1) ∧
    0 < y 2 ∧ 0 < y 3 ∧ 0 < y 4) ↔ _
  tauto

private theorem i2TrianglePoint (y : Fin 5 → ℝ) :
    Fin.snoc (i2Stick y) (1 - ∑ i ∈ i2Freeᶜ, i2Stick y i) =
      ![(1 - y 1) * y 0, y 1, y 2, y 3, y 4, (1 - y 1) * (1 - y 0)] := by
  rw [i2Free_compl, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change 1 - ((1 - y 1) * y 0 + y 1) = (1 - y 1) * (1 - y 0)
    ring

/-- The projective integral over all six lines is the triangle-section integral in I₂. -/
theorem d8I2Projective_integral (ε : ℂ) :
    (∫ x in openSimplex 5, d8I2Projective ε (simplexPoint x)) = i2PInt ε := by
  rw [integral_openSimplex_subsetChengWu i2Free _
    (d8I2Projective_smul ε), i2Stick_integral, i2PInt]
  let f (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
    ((1 - z.2.1 : ℝ) : ℂ) *
      (i2U z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 : ℂ) ^ (-2 + 4 * ε) *
      (i2F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 : ℂ) ^ (-3 * ε)
  change _ = ∫ z in i2Dom, f z
  rw [← i2Tuple_mp.setIntegral_preimage_emb i2Tuple.measurableEmbedding f i2Dom, i2Tuple_preimage]
  apply setIntegral_congr_fun measurableSet_i2UnitDom
  intro y _
  dsimp only
  rw [i2TrianglePoint, d8I2Projective, d8I2Family_evalU_section, d8I2Family_evalF_section,
    Complex.real_smul, i2Tuple_apply]
  unfold f
  ring

end QED.ThreeLoopD
