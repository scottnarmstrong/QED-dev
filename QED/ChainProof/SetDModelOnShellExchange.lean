/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelParamLaplace
public import QED.ChainProof.SetDModelOnShellDomain
import QED.ChainProof.SetDWardParamWordBounds

/-!
# On-shell Schwinger exchange for a resolved soft word

Positivity of the completed-square remainder and absolute integrability of
the centered-even kernel furnish the analytic hypotheses of the exchange.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Set
open QED.ChainProof.SetDWard
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexSet)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

/-- Apply the centered exchange to an active nine-line word at equal unit masses. -/
theorem sdModel_nine_eq_normalizedRayMoment (w : SdSoftWord)
    (hb : w.bump = false) (hm : w.m = 1) (hM : w.M = 1) (hρ : w.ρ ≠ 0)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    let a := sdParamAlpha w.o w.g
    let p := sdParamOffsets w.g (restMomentum 1) 0
    let M := sdParamMasses 0 1 1
    let P := sdProductPoly a p
      (sdParamWordPoly 1 1 (sdRaisedDirection w.ρ) false w.g (some false) w.j w.rs) K
    pvL a p M P = (I ^ 3 * (Real.pi : ℂ) ^ 6) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 8 *
        ∫ x in simplexSet 8, sdModelNormalizedRayMoment 3 volume
          (sdModelParamDenominator a p M) (sdEvenWickNumerator a p P) x t := by
  intro a p M P
  have hd : P.totalDegree + 4 * 3 < 2 * (8 + 1) :=
    (Nat.add_le_add_right
      (sd_productPoly_degree_le a p _ K _ fun i =>
        sd_paramWordPoly_degree 1 1 (sdRaisedDirection w.ρ) false w.g
          (some false) w.j w.rs i) _).trans_lt
      (sd_paramWordDegree_num_total false w.g w.j)
  have hi := sdModel_integrable_soft_nine w hb (by rw [hm]; norm_num)
    (by rw [hm, hM]) hρ hslot hFlip K
  exact sdModel_pvL_eq_normalizedRayMoment_of_pos a p M P (sd_paramAlpha_span w.o w.g)
    (sdModel_nine_remainder_pos w.o w.g) hd (by simpa only [hm, hM] using hi)

/-- Apply the centered exchange to an active ten-line word at equal unit masses. -/
theorem sdModel_ten_eq_normalizedRayMoment (w : SdSoftWord)
    (hb : w.bump = true) (hm : w.m = 1) (hM : w.M = 1) (hρ : w.ρ ≠ 0)
    (hslot : (sdSlots w.g w.j).2 = true)
    (hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0) (K : ℂ) :
    let a := sdParamRepeat (sdParamAlpha w.o w.g) w.j
    let p := sdParamRepeat (sdParamOffsets w.g (restMomentum 1) 0) w.j
    let M := sdParamRepeat (sdParamMasses 0 1 1) w.j
    let R : Fin 10 → MvPolynomial (Fin 4) ℂ := Fin.snoc
      (sdParamWordPoly 1 1 (sdRaisedDirection w.ρ) false w.g (some true) w.j w.rs) 1
    let P := sdProductPoly a p R K
    pvL a p M P = (I ^ 3 * (Real.pi : ℂ) ^ 6) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 9 *
        ∫ x in simplexSet 9, sdModelNormalizedRayMoment 3 volume
          (sdModelParamDenominator a p M) (sdEvenWickNumerator a p P) x t := by
  intro a p M R P
  let d : Fin 10 → ℕ := Fin.snoc (sdParamWordDegree false w.g (some true) w.j) 0
  have hD (i : Fin 10) : (R i).totalDegree ≤ d i := by
    induction i using Fin.lastCases with
    | last => simp only [R, d, Fin.snoc_last, totalDegree_one, le_refl]
    | cast i =>
      simpa only [R, d, Fin.snoc_castSucc] using
        sd_paramWordPoly_degree 1 1 (sdRaisedDirection w.ρ) false w.g
          (some true) w.j w.rs i
  have hd : P.totalDegree + 4 * 3 < 2 * (9 + 1) :=
    (Nat.add_le_add_right (sd_productPoly_degree_le a p R K d hD) _).trans_lt
      (sd_paramWordDegree_den_total false w.g w.j)
  have hspan (y : Fin 3 → ℝ) (h : ∀ i, ∑ k, a i k * y k = 0) : y = 0 :=
    sd_paramAlpha_span w.o w.g y fun i => by
      simpa only [a, sdParamRepeat, Fin.snoc_castSucc] using h i.castSucc
  have hi := sdModel_integrable_soft_ten w hb (by rw [hm]; norm_num)
    (by rw [hm, hM]) hρ hslot hFlip K
  exact sdModel_pvL_eq_normalizedRayMoment_of_pos a p M P hspan
    (sdModel_ten_remainder_pos w.o w.g w.j) hd (by simpa only [hm, hM] using hi)

end QED.ChainProof.SetDModel
