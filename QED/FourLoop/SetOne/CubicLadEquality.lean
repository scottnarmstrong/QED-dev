/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderLimOut.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadPair
public import QED.ChainProof.SetCRegBndLadderLimOut
import all QED.ChainProof.SetCRegBndLadderLimOut
import all QED.FourLoop.SetOne.CubicLadPair
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact centered form for the outer placement
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink
open QED.ChainProof.SetCUnitM (ladderDressedRadial)

theorem main3_ladder_outer_eq_centered (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let F := ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x
    let R := line3 1 a b T
    let L := ladderOuterLeadingCentered a b T
    let J := fun la Y x => ∫ z in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x z
    let K := fun f : ℝ → ℝ → ℝ => ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P 0 p q T).re -
      Real.log b / 2 * F = K L + (K (J a) - K (J b)) := by
  intro a b F R L J K
  have ha : 0 < a := div_pos hp hm
  have hab : a ≤ b := hpa.trans hqb
  have hpos := zero_lt_one.trans_le hT
  let H := fun Y x => Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log b)
  have hEq := main3_ladder_eq_integral_ladderDressedRadial P he hm true hp hpq hpos hpT hqT
  change _ = (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) at hEq
  simp only [↓reduceIte] at hEq
  rw [hEq]
  obtain ⟨hLx, hLy, _⟩ := abs_integral_ladderOuterLeadingCentered_le ha hpa hqb hT
  obtain ⟨hAx, hAy, _⟩ := abs_integral_integral_ladderOuterRemainder_le a ha hab hpos
  obtain ⟨hBx, hBy, _⟩ := abs_integral_integral_ladderOuterRemainder_le b ha hab hpos
  let K := fun x => x ^ 2 * R (shellArg 1 x) * Real.log b
  have hK : IntegrableOn K (Ioo 0 1) := by
    have hmR : Measurable R := (measurable_line3 1 a b).comp
      (measurable_const.prodMk measurable_id)
    have hKmeas : Measurable K := by
      unfold K
      exact ((measurable_id.pow_const (2 : ℕ)).mul (hmR.comp (measurable_shellArg 1))).mul_const _
    refine Measure.integrableOn_of_bounded (M := |Real.log b| / T) (by simp)
      hKmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := shellArg_nonneg 1 (Ioo_subset_Icc_self hx)
    have hR := line3_nonneg ha (ha.trans_le hab) hpos one_pos hs
    have hR' := line3_le_single one_pos ha hab hpos hs
    change 0 ≤ R (shellArg 1 x) at hR
    change R (shellArg 1 x) ≤ _ at hR'
    rw [one_pow, mul_one] at hR'
    unfold K
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    have ht := hR'.trans (one_div_le_one_div_of_le hpos (le_add_of_nonneg_left hs))
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hR (pow_le_one₀ hx.1.le hx.2.le)).trans ht)
      (abs_nonneg _)).trans_eq (by ring)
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
    simpa only [I, H, F, R, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] using integral_ladderOuter_log_coefficient a b T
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
          setIntegral_congr_fun measurableSet_Ioo fun x hx => ladderOuter_slice_eq ha hab hpos hY hx
        _ = _ := integral_add_add_sub (hLx Y hY) (hHx Y) (hAx Y hY) (hBx Y hY)
    rw [integral_congr_ae e]
    exact integral_add_add_sub hLy hHy hAy hBy
  rw [eI, eH, show I L + Real.log b / 2 * F + I (J a) - I (J b) - Real.log b / 2 * F =
    I L + (I (J a) - I (J b)) by ring]

end
end QED.ChainPilot.Cubic
end
