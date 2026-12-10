/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SecondPhoton
public import QED.ThreeLoopE.SetEMastersI1UnitChart
public import QED.ThreeLoopE.SetEMastersI1SecondPeriod
public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Electron period with the middle electron coordinate fixed

The radial variables for the remaining electron integrations are adapted
to the section y₂ = 1. This module transfers the photon evaluation to
that section directly from the projective simplex integral.
-/

public section

open MeasureTheory Set
open QED.Integration.Feynman (simplexSet simplexPoint)
open QED.Integration.SimplexMerge (integral_simplex_comp_perm integrableOn_simplex_comp_perm_iff)

namespace QED.ThreeLoopE

private def i1UnitElectronPerm : Fin 8 ≃ Fin 8 where
  toFun := ![0,1,7,2,3,5,6,4]
  invFun := ![0,1,3,4,7,5,6,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Electron coordinates on the projective section y₂ = 1. -/
@[expose] def i1UnitElectronSection (z : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![z 0, z 1, 1, z 2, z 3, 0, 0, 0]

private theorem i1UnitElectronSection_update (z : Fin 4 → ℝ) (x u t : ℝ) :
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc z x) u) t) 1 ∘ i1UnitElectronPerm =
      Function.update (Function.update (Function.update
        (i1UnitElectronSection z) 7 x) 5 u) 6 t := by
  funext i
  fin_cases i <;> rfl

private theorem i1PositiveFubini {n : ℕ} (f : (Fin (n+2) → ℝ) → ℝ)
    (hf : IntegrableOn f (i1PositiveOrthant (n+2))) :
    (∀ᵐ z ∂volume.restrict (i1PositiveOrthant (n+1)),
      IntegrableOn (fun t => f (Fin.snoc z t)) (Ioi (0 : ℝ))) ∧
    IntegrableOn (fun z => ∫ t in Ioi (0 : ℝ), f (Fin.snoc z t)) (i1PositiveOrthant (n+1)) ∧
    (∫ z in i1PositiveOrthant (n+2), f z) =
      ∫ z in i1PositiveOrthant (n+1), ∫ t in Ioi (0 : ℝ), f (Fin.snoc z t) := by
  have hp := measurePreserving_i1SplitLast n
  have hpre : i1SplitLast n ⁻¹' i1PositiveOrthant (n+2) =
      i1PositiveOrthant (n+1) ×ˢ Ioi (0 : ℝ) := by
    ext z
    simp only [mem_preimage, i1SplitLast_apply, i1PositiveOrthant, mem_ofPred_eq, mem_prod, mem_Ioi,
      Fin.forall_iff_succAbove (Fin.last (n+1)), Fin.succAbove_last, Fin.snoc_castSucc,
      Fin.snoc_last]
    exact and_comm
  have hprod := (hp.integrableOn_comp_preimage (i1SplitLast n).measurableEmbedding).mpr hf
  have hchange := hp.setIntegral_preimage_emb (i1SplitLast n).measurableEmbedding f
    (i1PositiveOrthant (n+2))
  rw [hpre, Measure.volume_eq_prod] at hprod hchange
  have hg := hprod
  rw [IntegrableOn, ← Measure.prod_restrict] at hg
  refine ⟨?_, ?_, hchange.symm.trans ((setIntegral_prod _ hprod).trans ?_)⟩
  · simpa only [i1SplitLast_apply, Function.comp_apply, IntegrableOn] using hg.prod_right_ae
  · simpa only [i1SplitLast_apply, Function.comp_apply, IntegrableOn] using hg.integral_prod_left
  · simp only [i1SplitLast_apply, Function.comp_apply]

private theorem i1UnitElectron_twoPhoton :
    IntegrableOn (fun w : Fin 5 → ℝ => i1TwoPhotonKernel (Function.update
      (i1UnitElectronSection (fun i => w i.castSucc)) 7 (w 4))) (i1PositiveOrthant 5) ∧
    (∫ z in simplexSet 7, i1ProjectedZeroDensity (simplexPoint z)) =
      ∫ w in i1PositiveOrthant 5, i1TwoPhotonKernel
        (Function.update (i1UnitElectronSection (fun i => w i.castSucc)) 7 (w 4)) := by
  let F : (Fin 8 → ℝ) → ℝ := fun y => i1ProjectedZeroDensity (y ∘ i1UnitElectronPerm)
  have hF (y : Fin 8 → ℝ) (hy : ∀ i, 0 < y i) (t : ℝ) (ht : 0 < t) :
      F (t • y) = (t^8)⁻¹ * F y :=
    i1ProjectedZeroDensity_smul (y ∘ i1UnitElectronPerm) (fun i => hy (i1UnitElectronPerm i)) t ht
  have hi : IntegrableOn (fun x => F (simplexPoint x)) (simplexSet 7) :=
    (integrableOn_simplex_comp_perm_iff i1UnitElectronPerm i1ProjectedZeroDensity).mpr
      i1ProjectedZeroDensity_integrable
  have he := integral_simplex_comp_perm i1UnitElectronPerm i1ProjectedZeroDensity
  obtain ⟨h7,K7⟩ := i1UnitChart_integral (0 : Fin 7) F hF hi
  obtain ⟨_,h6,K6⟩ := i1PositiveFubini (n := 5) _ h7
  obtain ⟨_,h5,K5⟩ := i1PositiveFubini (n := 4) _ h6
  have hfun (w : Fin 5 → ℝ) (hw : w ∈ i1PositiveOrthant 5) :
      (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F (Fin.snoc (Fin.snoc (Fin.snoc w u) t) 1)) =
        i1TwoPhotonKernel
          (Function.update (i1UnitElectronSection (fun i => w i.castSucc)) 7 (w 4)) := by
    have H : Fin.snoc (fun i : Fin 4 => w i.castSucc) (w 4) = w := by
      funext i
      fin_cases i <;> rfl
    conv_lhs => rw [← H]
    simp only [F, i1UnitElectronSection_update]
    exact integral_Ioi_i1TwoPhoton (hw 0) (hw 1) zero_lt_one (hw 2) (hw 3) (hw 4)
  refine ⟨h5.congr_fun hfun (measurableSet_i1PositiveOrthant 5), ?_⟩
  exact he.symm.trans (K7.trans (K6.trans (K5.trans
    (setIntegral_congr_fun (measurableSet_i1PositiveOrthant 5) hfun))))

/-- The projective integral on y₂ = 1 after the first two photon integrations. -/
theorem i1PInt_zero_eq_unitPhotonIntegral :
    i1PInt 0 =
      -((∫ z in i1PositiveOrthant 4, ∫ t in Ioi (0 : ℝ),
        i1TwoPhotonKernel (Function.update (i1UnitElectronSection z) 7 t) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_projectedReal, i1UnitElectron_twoPhoton.2]
  have h := (i1PositiveFubini (n := 3) _ i1UnitElectron_twoPhoton.1).2.2
  simpa only [Fin.snoc_castSucc, Fin.snoc_last, show (4 : Fin 5) = Fin.last 4 from rfl]
    using congrArg (fun r : ℝ => -(r : ℂ)) h

private def i1UnitElectronSplit : ((Fin 3 → ℝ) × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 1).symm

private theorem i1UnitElectronSplit_apply (w : Fin 3 → ℝ) (t : ℝ) :
    i1UnitElectronSplit (w,t) = ![w 0, t, w 1, w 2] := by
  funext i
  fin_cases i <;> rfl

private theorem ae_i1UnitCollision_nonzero :
    ∀ᵐ z ∂volume.restrict (i1PositiveOrthant 4),
      i1LastCollisionA (i1UnitElectronSection z) ≠ 0 ∧
        i1LastCollisionB (i1UnitElectronSection z) ≠ 0 := by
  classical
  let P (z : Fin 4 → ℝ) := i1LastCollisionA (i1UnitElectronSection z) ≠ 0 ∧
    i1LastCollisionB (i1UnitElectronSection z) ≠ 0
  have hm (i : Fin 8) : Measurable (fun z => i1UnitElectronSection z i) := by
    fin_cases i <;> simp [i1UnitElectronSection] <;> fun_prop
  have ma : Measurable (fun z => i1LastCollisionA (i1UnitElectronSection z)) :=
    (((hm 0).mul (hm 2)).add ((hm 0).mul (hm 3))).sub ((hm 1).mul (hm 4))
      |>.sub ((hm 2).mul (hm 4))
  have mb : Measurable (fun z => i1LastCollisionB (i1UnitElectronSection z)) :=
    ((hm 0).mul (hm 4)).sub ((hm 1).mul (hm 3))
  have hs : MeasurableSet {z | z ∈ i1PositiveOrthant 4 → P z} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_i1PositiveOrthant 4).compl.union
      ((ma (measurableSet_singleton (0 : ℝ)).compl).inter
        (mb (measurableSet_singleton (0 : ℝ)).compl))
  have hp : MeasurePreserving i1UnitElectronSplit :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1).symm _).comp
      Measure.measurePreserving_swap
  change ∀ᵐ z ∂volume.restrict (i1PositiveOrthant 4), P z
  rw [ae_restrict_iff' (measurableSet_i1PositiveOrthant 4), ← hp.map_eq,
    i1UnitElectronSplit.measurableEmbedding.ae_map_iff, Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (i1UnitElectronSplit.measurable hs)).2
  filter_upwards with w
  let a := (w 0+w 0*w 1-w 2)/w 2
  let b := w 0*w 2/w 1
  filter_upwards [Measure.ae_ne (μ := (volume : Measure ℝ)) a,
    Measure.ae_ne (μ := (volume : Measure ℝ)) b] with t ha hb
  rw [i1UnitElectronSplit_apply]
  intro hw
  have h1 : 0 < w 1 := hw 2
  have h2 : 0 < w 2 := hw 3
  have hsec : i1UnitElectronSection (![w 0,t,w 1,w 2] : Fin 4 → ℝ) =
      ![w 0,t,1,w 1,w 2,0,0,0] := by rfl
  change i1LastCollisionA _ ≠ 0 ∧ i1LastCollisionB _ ≠ 0
  rw [hsec]
  constructor
  · intro he
    simp [i1LastCollisionA] at he
    exact ha ((eq_div_iff h2.ne').2 (by linarith))
  · intro he
    simp [i1LastCollisionB] at he
    exact hb ((eq_div_iff h1.ne').2 (by linarith))

/-- Almost every physical photon slice is integrable and has distinct affine roots. -/
theorem ae_i1UnitPhotonSlice :
    ∀ᵐ z ∂volume.restrict (i1PositiveOrthant 4),
      IntegrableOn (fun t => i1TwoPhotonKernel (Function.update (i1UnitElectronSection z) 7 t))
        (Ioi (0 : ℝ)) ∧
      (i1LastCollisionA (i1UnitElectronSection z) ≠ 0 ∧
        i1LastCollisionB (i1UnitElectronSection z) ≠ 0) := by
  have h := (i1PositiveFubini (n := 3) _ i1UnitElectron_twoPhoton.1).1
  have hint : ∀ᵐ z ∂volume.restrict (i1PositiveOrthant 4),
      IntegrableOn (fun t => i1TwoPhotonKernel (Function.update (i1UnitElectronSection z) 7 t))
      (Ioi (0 : ℝ)) := by
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, show (4 : Fin 5) = Fin.last 4 from rfl] using h
  exact hint.and ae_i1UnitCollision_nonzero

private theorem i1UnitElectronSlice_ae :
    (fun z => ∫ t in Ioi (0 : ℝ),
      i1TwoPhotonKernel (Function.update (i1UnitElectronSection z) 7 t)) =ᵐ[
        volume.restrict (i1PositiveOrthant 4)]
      fun z => i1LastPhotonGrouped (i1UnitElectronSection z) := by
  filter_upwards [ae_i1UnitPhotonSlice, ae_restrict_mem (measurableSet_i1PositiveOrthant 4)]
    with z h hz
  obtain ⟨hi,hn⟩ := h
  have h1 : 0 < (i1UnitElectronSection z) 1 := hz 1
  have h2 : 0 < (i1UnitElectronSection z) 2 := zero_lt_one
  have h3 : 0 < (i1UnitElectronSection z) 3 := hz 2
  have h4 : 0 < (i1UnitElectronSection z) 4 := hz 3
  have h0 : 0 < (i1UnitElectronSection z) 0 := hz 0
  have hj := i1LastRoot_injective h0 h1 h2 h3 h4 hn.1 hn.2
  exact (integral_Ioi_i1LastPhoton h0 h1 h2 h3 h4 hn.1 hn.2 hi).trans
    (i1LastPhotonClosed_eq_grouped h0 h1 h2 h3 h4 hj)

/-- The explicitly evaluated photon density is integrable on the section y₂ = 1. -/
theorem integrableOn_i1UnitElectronPeriod :
    IntegrableOn (fun z => i1LastPhotonGrouped (i1UnitElectronSection z))
      (i1PositiveOrthant 4) := by
  have h := (i1PositiveFubini (n := 3) _ i1UnitElectron_twoPhoton.1).2.1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, show (4 : Fin 5) = Fin.last 4 from rfl] at h
  exact h.congr i1UnitElectronSlice_ae

/-- All three photons evaluated on the single-coordinate projective chart. -/
theorem i1PInt_zero_eq_unitElectronPeriod :
    i1PInt 0 =
      -((∫ z in i1PositiveOrthant 4, i1LastPhotonGrouped (i1UnitElectronSection z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_unitPhotonIntegral, integral_congr_ae i1UnitElectronSlice_ae]

end QED.ThreeLoopE
