/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimKernelExpansion
public import QED.ChainProof.SetDPhotonLimChoice
public import QED.ChainProof.SetDWardParamGap
import QED.ChainProof.SetDPhotonLimChoiceIntegral

/-!
# The on-shell domains of the set (d) model words

Positive barycentric weights give a positive-definite loop matrix and a
strictly positive mass remainder. The centered-even integrability estimate
uses the photon-limit choice expansion and its certified power bounds in
`QED/ChainProof/SetDPhotonLimChoiceIntegral.lean`.
-/

public section

open Complex Filter MeasureTheory Matrix
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

private theorem remainder_pos_of_trial_zero {L m : ℕ}
    (a : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M z : Fin (m + 1) → ℝ) (hz : ∀ i, 0 < z i) (hs : ∑ i, z i = 1)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ k, a i k * y k = 0) → y = 0)
    (hM : ∀ i, p i 0 ^ 2 ≤ M i ^ 2) (j : Fin (m + 1)) (hj : p j 0 ^ 2 < M j ^ 2) :
    0 < symanzikV a p M z := by
  have hA := posDef_symanzikMatrix a hz hspan
  have h := sd_symanzikV_ge_trialEnergy a p M z (fun i => (hz i).le) hs hA.det_pos.ne'
    (fun _ => 0)
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at h
  exact lt_of_lt_of_le (Finset.sum_pos'
    (fun i _ => mul_nonneg (hz i).le (sub_nonneg.mpr (hM i)))
    ⟨j, Finset.mem_univ _, mul_pos (hz j) (sub_pos.mpr hj)⟩) h

private theorem unit_mass_residual_nonneg (g : Fin 3) (i : Fin 9) :
    sdParamOffsets g (restMomentum 1) 0 i 0 ^ 2 ≤ sdParamMasses 0 1 1 i ^ 2 := by
  fin_cases i <;>
    simp [sdParamOffsets, sdParamMasses, restMomentum, Fin.addCases, Fin.isValue]

/-- Pointwise positivity of the massless-photon nine-line remainder on the open simplex. -/
theorem sdModel_nine_remainder_pos (o : Bool) (g : Fin 3) (x : Fin 8 → ℝ)
    (hx : ∀ i, 0 < simplexPoint x i) :
    0 < symanzikV (sdParamAlpha o g) (sdParamOffsets g (restMomentum 1) 0)
      (sdParamMasses 0 1 1) (simplexPoint x) := by
  refine remainder_pos_of_trial_zero _ _ _ _ hx (QED.Integration.TwoLoop.sum_simplexPoint x)
    (sd_paramAlpha_span o g) (unit_mass_residual_nonneg g) 5 ?_
  simp [sdParamOffsets, sdParamMasses, Fin.addCases, Fin.isValue]

/-- Pointwise positivity persists when a tenth line repeats the differentiated closed line. -/
theorem sdModel_ten_remainder_pos (o : Bool) (g : Fin 3) (j : Fin 4) (x : Fin 9 → ℝ)
    (hx : ∀ i, 0 < simplexPoint x i) :
    0 < symanzikV (sdParamRepeat (sdParamAlpha o g) j)
      (sdParamRepeat (sdParamOffsets g (restMomentum 1) 0) j)
      (sdParamRepeat (sdParamMasses 0 1 1) j) (simplexPoint x) := by
  refine remainder_pos_of_trial_zero _ _ _ _ hx (QED.Integration.TwoLoop.sum_simplexPoint x)
    ?_ ?_ (5 : Fin 9).castSucc ?_
  · intro y hy
    refine sd_paramAlpha_span o g y fun i => ?_
    simpa only [sdParamRepeat, Fin.snoc_castSucc] using hy i.castSucc
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [sdParamRepeat, Fin.snoc_last] using
        unit_mass_residual_nonneg g (j.natAdd 5)
    | cast i => simpa only [sdParamRepeat, Fin.snoc_castSucc] using
        unit_mass_residual_nonneg g i
  · rw [sdParamRepeat, sdParamRepeat, Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp [sdParamOffsets, sdParamMasses, Fin.addCases, Fin.isValue]

/-- Joint absolute integrability of the nine-line centered-even kernel. -/
theorem sdModel_integrable_soft_nine (w : SdSoftWord) (hb : w.bump = false)
    (hm : 0 < w.m) (hM : w.m ≤ w.M) (hρ : w.ρ ≠ 0) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    Integrable (fun z : (Fin 8 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdEvenWickKernel (sdParamAlpha w.o w.g) (sdParamOffsets w.g (restMomentum w.m) 0)
        (sdParamMasses 0 w.m w.M)
        (sdProductPoly (sdParamAlpha w.o w.g) (sdParamOffsets w.g (restMomentum w.m) 0)
          (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g (some false) w.j w.rs) K)
        z.1 z.2) ((volume.restrict (simplexSet 8)).prod volume) := by
  let c := sdSoftClass w.g
  let terms := (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card)
  have hc : List.ofFn c = sdMomentDenom w.g w.j w.bump := by
    simpa only [hb] using sd_softClass_rows w.g w.j
  have hh (T : Finset (Fin 7)) (hT : T ∈ terms) :=
    sd_integrable_softChoiceKernel (by decide : 0 < 8) c (sd_softClass_surjective w.g)
      w hm hM hslot hc hFlip T (Finset.mem_filter.mp hT).2
  exact ((integrable_finsetSum terms hh).const_mul K).congr
    (Eventually.of_forall fun z => (sd_evenWickKernel_nine_expand w hb hρ K z.1 z.2).symm)

/-- Joint absolute integrability of the ten-line centered-even kernel. -/
theorem sdModel_integrable_soft_ten (w : SdSoftWord) (hb : w.bump = true)
    (hm : 0 < w.m) (hM : w.m ≤ w.M) (hρ : w.ρ ≠ 0) (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    Integrable (fun z : (Fin 9 → ℝ) × (Fin 3 → Fin 4 → ℝ) =>
      sdEvenWickKernel (sdParamRepeat (sdParamAlpha w.o w.g) w.j)
        (sdParamRepeat (sdParamOffsets w.g (restMomentum w.m) 0) w.j)
        (sdParamRepeat (sdParamMasses 0 w.m w.M) w.j)
        (sdProductPoly (sdParamRepeat (sdParamAlpha w.o w.g) w.j)
          (sdParamRepeat (sdParamOffsets w.g (restMomentum w.m) 0) w.j)
          (Fin.snoc (sdParamWordPoly w.m w.M (sdRaisedDirection w.ρ) false w.g
            (some true) w.j w.rs) 1) K) z.1 z.2)
      ((volume.restrict (simplexSet 9)).prod volume) := by
  let c := sdSoftRepeatClass w.g w.j
  let terms := (Finset.univ : Finset (Fin 7)).powerset.filter (fun T => Even T.card)
  have hc : List.ofFn c = sdMomentDenom w.g w.j w.bump := by
    simpa only [hb] using sd_softRepeatClass_rows w.g w.j
  have hh (T : Finset (Fin 7)) (hT : T ∈ terms) :=
    sd_integrable_softChoiceKernel (by decide : 0 < 9) c (sd_softRepeatClass_surjective w.g w.j)
      w hm hM hslot hc hFlip T (Finset.mem_filter.mp hT).2
  exact ((integrable_finsetSum terms hh).const_mul K).congr
    (Eventually.of_forall fun z => (sd_evenWickKernel_ten_expand w hb hρ K z.1 z.2).symm)

end QED.ChainProof.SetDModel
