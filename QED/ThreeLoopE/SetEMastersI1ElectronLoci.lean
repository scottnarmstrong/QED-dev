/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1SecondPeriod
public import QED.ThreeLoopE.SetEMastersI1ThirdAffine
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exceptional loci in the four-dimensional electron chart

Remove the electron slices for which distinct last-photon denominator
factors have the same root. Fubini reduces each exceptional fiber to an
affine equation in the coordinate y₁.
-/

public section

open MeasureTheory Set
open QED.Integration.ChengWu (chengWuSet mem_chengWuSet measurableSet_chengWuSet)

namespace QED.ThreeLoopE

private def i1ElectronSplit : ((Fin 3 → ℝ) × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 1).symm

private theorem i1ElectronSplit_apply (w : Fin 3 → ℝ) (t : ℝ) :
    i1ElectronSplit (w,t) = ![w 0, t, w 1, w 2] := by
  funext i
  fin_cases i <;> rfl

private theorem measurePreserving_i1ElectronSplit : MeasurePreserving i1ElectronSplit :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1).symm _).comp
    Measure.measurePreserving_swap

private theorem measurable_i1ElectronSection (i : Fin 8) :
    Measurable (fun z => i1ElectronSection z i) := by
  fin_cases i <;> simp [i1ElectronSection, i1ElectronGauge] <;> fun_prop

/-- Almost every electron point on the integration section has distinct last-photon poles. -/
theorem ae_i1ElectronCollision_nonzero :
    ∀ᵐ z ∂volume.restrict (chengWuSet (0 : Fin 4)),
      i1LastCollisionA (i1ElectronSection z) ≠ 0 ∧ i1LastCollisionB (i1ElectronSection z) ≠ 0 := by
  classical
  let P (z : Fin 4 → ℝ) :=
    i1LastCollisionA (i1ElectronSection z) ≠ 0 ∧ i1LastCollisionB (i1ElectronSection z) ≠ 0
  have ha : Measurable fun z => i1LastCollisionA (i1ElectronSection z) := by
    exact (((measurable_i1ElectronSection 0).mul (measurable_i1ElectronSection 2)).add
      ((measurable_i1ElectronSection 0).mul (measurable_i1ElectronSection 3))).sub
      ((measurable_i1ElectronSection 1).mul (measurable_i1ElectronSection 4))
      |>.sub ((measurable_i1ElectronSection 2).mul (measurable_i1ElectronSection 4))
  have hb : Measurable fun z => i1LastCollisionB (i1ElectronSection z) := by
    exact ((measurable_i1ElectronSection 0).mul (measurable_i1ElectronSection 4)).sub
      ((measurable_i1ElectronSection 1).mul (measurable_i1ElectronSection 3))
  have hP : MeasurableSet {z | z ∈ chengWuSet (0 : Fin 4) → P z} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_chengWuSet _).compl.union
      ((ha (measurableSet_singleton (0 : ℝ)).compl).inter
        (hb (measurableSet_singleton (0 : ℝ)).compl))
  change ∀ᵐ z ∂volume.restrict (chengWuSet (0 : Fin 4)), P z
  rw [ae_restrict_iff' (measurableSet_chengWuSet _), ← measurePreserving_i1ElectronSplit.map_eq,
    i1ElectronSplit.measurableEmbedding.ae_map_iff, Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (i1ElectronSplit.measurable hP)).2
  filter_upwards with w
  by_cases hw : w 0 < 1 ∧ 0 < w 2
  · let a := (w 0*w 1+w 0*w 2-w 1*(1-w 0))/(1-w 0)
    let b := w 0*(1-w 0)/w 2
    filter_upwards [Measure.ae_ne (μ := (volume : Measure ℝ)) a,
      Measure.ae_ne (μ := (volume : Measure ℝ)) b] with t ha' hb'
    rw [i1ElectronSplit_apply]
    have hden : 0 < 1-w 0 := sub_pos.mpr hw.1
    have hsec : i1ElectronSection (![w 0,t,w 1,w 2] : Fin 4 → ℝ) =
        ![w 0,t,w 1,w 2,1-w 0,0,0,0] := by
      funext i
      fin_cases i <;> rfl
    intro _
    change i1LastCollisionA _ ≠ 0 ∧ i1LastCollisionB _ ≠ 0
    rw [hsec]
    constructor
    · intro he
      simp [i1LastCollisionA] at he
      apply ha'
      exact (eq_div_iff hden.ne').2 (by linarith)
    · intro he
      simp [i1LastCollisionB] at he
      apply hb'
      exact (eq_div_iff hw.2.ne').2 (by linarith)
  · filter_upwards with t ht
    apply (hw ?_).elim
    rw [i1ElectronSplit_apply] at ht
    exact ⟨(mem_chengWuSet.mp ht).2, (mem_chengWuSet.mp ht).1 3⟩

end QED.ThreeLoopE
