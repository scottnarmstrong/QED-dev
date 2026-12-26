/-
Portions adapted for a signed insertion from QED/ChainProof/
SetCRegBndLadderFrame.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisInnerSum
public import QED.FourLoop.SetTwo.CenterAxisOuter
public import QED.FourLoop.SetTwo.CenterAxisLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all QED.FourLoop.SetOne.CubicLadPair
import Mathlib.Tactic.FinCases

/-!
# Cancel the two ladder logarithms for a signed insertion
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open QED.ChainProof.SetCUnitM
open Cubic (ladderDressedRadial_outer_eq integral_add_add_sub)

private theorem ladderOuter_slice_eq {p q T Y x : ℝ}
    (hrd : Ready T ψ) (hp : 0 < p) (hpq : p ≤ q) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := ψ
    let J := fun la => ∫ a in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x a
    let H := Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log q)
    (∫ z in Ioi (0 : ℝ), ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =
      (ladderOuterLeadingCentered ψ p q Y x + H + J p) - J q := by
  intro R J H
  let s := shellArg 1 x
  let c := Y * (1 - Y)
  let A := ladderOuterShift p Y x
  let B := ladderOuterShift q Y x
  let L := fun z => (R (s + A / (z + c)) - R (s + B / (z + c))) / (z + c)
  let W := Y * x ^ 2 / 2
  let E := fun la z => ladderOuterRemainder R la Y x (c + z)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hs : 0 < s := by
    simpa only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hA : 0 < A := by unfold A ladderOuterShift; positivity [hY.1, hx.1, hY.2, hx.2]
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    · exact (sub_pos.mpr hx.2).le
    · exact hx.1.le
    · exact (sub_pos.mpr hY.2).le
  have hL : IntegrableOn (fun z => W * L z) (Ioi 0) :=
    (integral_ladderOuterLeading_log hrd hs hc hA hAB).1.const_mul W
  have hE (la : ℝ) : IntegrableOn (E la) (Ioi 0) := by
    have h := (measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c)
      (s := Ioi c) (f := ladderOuterRemainder R la Y x)
    have hpre : (fun z => c + z) ⁻¹' Ioi c = Ioi 0 := by ext z; simp
    rw [hpre] at h
    exact h.mpr (abs_integral_ladderOuterRemainder_le la hrd hY hx).1
  have hJ (la : ℝ) : ∫ z in Ioi (0 : ℝ), E la z = J la :=
    photonTail_eq_Ioi (ladderOuterRemainder R la Y x) c
  have ee : (fun z => ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =ᵐ[volume.restrict (Ioi 0)]
      fun z => (W * L z + E p z) - E q z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have ha : 0 < z + c := add_pos hz hc
    rw [ladderDressedRadial_outer_eq R p hx ha, ladderDressedRadial_outer_eq R q hx ha]
    simp only [W, L, E, add_comm c z, s, A, B]
    ring
  rw [integral_congr_ae ee]
  have he : (∫ z in Ioi (0 : ℝ), (W * L z + E p z) - E q z) =
      ((∫ z in Ioi (0 : ℝ), W * L z) + ∫ z in Ioi (0 : ℝ), E p z) - ∫ z in Ioi (0 : ℝ), E q z :=
    (integral_sub (hL.add (hE p)) (hE q)).trans
      (congrArg (· - ∫ z in Ioi (0 : ℝ), E q z) (integral_add hL (hE p)))
  rw [he, hJ, hJ, integral_const_mul]
  unfold ladderOuterLeadingCentered H L W
  ring

/-- Keep the heavy logarithm until the two placements are added. -/
theorem outer (hrd : Ready T R) (hT : 1 ≤ T) (ha : 0 < a) (hpa : a ≤ 1) (hqb : 1 ≤ b) :
    |Cubic.lad R a b true - Real.log b / 2 * val R| ≤ 167 / √T := by
  let F := val R
  unfold Cubic.lad
  have hab : a ≤ b := hpa.trans hqb
  have hpos := zero_lt_one.trans_le hT
  let L := ladderOuterLeadingCentered R a b
  let H := fun Y x => Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log b)
  let J := fun la Y x => ∫ z in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x z
  obtain ⟨hLx, hLy, hL⟩ := abs_integral_ladderOuterLeadingCentered_le hrd ha hpa hqb hT
  obtain ⟨hAx, hAy, hA⟩ := abs_integral_integral_ladderOuterRemainder_le a hrd
  obtain ⟨hBx, hBy, hB⟩ := abs_integral_integral_ladderOuterRemainder_le b hrd
  let K := fun x => x ^ 2 * R (shellArg 1 x) * Real.log b
  have hK : IntegrableOn K (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (val_int hrd)).mul_const _
  have eh (Y x : ℝ) : H Y x = Y * K x := by unfold H K; ring
  have hHx (Y : ℝ) : IntegrableOn (H Y) (Ioo 0 1) := by
    rw [show H Y = fun x => Y * K x from funext (eh Y)]
    exact hK.const_mul Y
  have hHy : IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, H Y x) (Ioo 0 1) := by
    simp_rw [eh, integral_const_mul]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  let I := fun f : ℝ → ℝ → ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x
  have eH : I H = Real.log b / 2 * F := by
    simpa only [I, H, F, val, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] using integral_ladderOuter_log_coefficient R b
  have eI : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) =
      (I L + I H + I (J a)) - I (J b) := by
    have e : (fun Y => ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) =ᵐ[
          volume.restrict (Ioo 0 1)] fun Y =>
          ((∫ x in Ioo (0 : ℝ) 1, L Y x) + (∫ x in Ioo (0 : ℝ) 1, H Y x) +
            ∫ x in Ioo (0 : ℝ) 1, J a Y x) - ∫ x in Ioo (0 : ℝ) 1, J b Y x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
      calc
        _ = ∫ x in Ioo (0 : ℝ) 1, (L Y x + H Y x + J a Y x) - J b Y x :=
          setIntegral_congr_fun measurableSet_Ioo fun x hx => ladderOuter_slice_eq hrd ha hab hY hx
        _ = _ := integral_add_add_sub (hLx Y hY) (hHx Y) (hAx Y hY) (hBx Y hY)
    rw [integral_congr_ae e]
    exact integral_add_add_sub hLy hHy hAy hBy
  rw [eI, eH, show I L + Real.log b / 2 * F + I (J a) - I (J b) - Real.log b / 2 * F =
    I L + (I (J a) - I (J b)) by ring]
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right (Real.sqrt_nonneg _) h
      _ = T := Real.mul_self_sqrt hpos.le
  have h81 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 81 by norm_num) (Real.sqrt_pos.2 hpos) hST
  refine (abs_add_le _ _).trans
    ((add_le_add hL ((abs_sub _ _).trans (add_le_add (hA.trans h81) (hB.trans h81)))).trans_eq ?_)
  ring

/-- Both ladder placements plus charge and leading self-energy subtractions. -/
theorem ladder (hrd : Ready T R) (hT : 1 ≤ T) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    |Cubic.lad R a b true + Cubic.lad R a b false + ladderDeltaOne 1 a b * val R -
      (oneLoopF2 1 a - oneLoopF2 1 b) / 4 * photonTail R 0| ≤ 234 / √T := by
  have h := add_le_add (outer hrd hT ha ha1 hb) (inner hrd hT ha ha1 hb)
  convert (abs_add_le _ _).trans h using 1
  · congr 1
    ring
  · ring
end
end QED.ChainPilot.Centered
end
