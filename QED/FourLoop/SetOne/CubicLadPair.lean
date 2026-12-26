/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderFrame.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicPlacements
public import QED.FourLoop.SetOne.CubicCenter
public import QED.FourLoop.SetOne.CubicLadInner
public import QED.FourLoop.SetOne.CubicLadLog
public import QED.FourLoop.SetOne.CubicLadOuter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite ladder pair with charge subtraction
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

private theorem ladderDressedRadial_outer_eq (R : ℝ → ℝ) (la : ℝ) {Y x z : ℝ}
    (hx : x ∈ Ioo 0 1) (ha : 0 < z + Y * (1 - Y)) :
    let a := z + Y * (1 - Y)
    ladderDressedRadial R true (la ^ 2) Y x z =
      Y * x ^ 2 / 2 * (R (shellArg 1 x + ladderOuterShift la Y x / a) / a) +
        ladderOuterRemainder R la Y x a := by
  intro a
  let v := a * (1 - x) / x
  let s := shellArg 1 x + ladderOuterShift la Y x / a
  let P := Y * x * (1 - x) / 2
  have hn := (sub_pos.mpr hx.2).ne'
  have han : a ≠ 0 := ha.ne'
  have es : (Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v = s := by
    simp only [s, shellArg, QED.TwoLoop.UnitVPLink.photonVar, one_pow, one_mul,
      ladderOuterShift, v]
    field_simp [hn, hx.1.ne', han]
    ring
  have e₁ : P / v = Y * x ^ 2 / (2 * a) := by
    unfold P v
    field_simp [hn, hx.1.ne', han]
  have e₂ : P / v ^ 2 = Y * x ^ 3 / (2 * (1 - x) * a ^ 2) := by
    unfold P v
    field_simp [hn, hx.1.ne', han]
  let r := Y * (1 - Y) / a
  let Q := x * (3 * Y - 2) + (1 - x) * (4 * Y - Y ^ 2 - 2) -
    2 * (Y * (1 - Y)) * (1 - x) ^ 2 / x
  change P / v * (1 + 8 * r - 9 * r ^ 2) *
      R ((Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v) -
      P / v ^ 2 * (Q * (1 - r)) * deriv R ((Y ^ 2 + a * x + la ^ 2 * (1 - Y)) / v) =
    Y * x ^ 2 / 2 * (R s / a) +
      (Y * x ^ 2 / (2 * a) * (8 * r - 9 * r ^ 2) * R s -
        Y * x ^ 3 / (2 * (1 - x) * a ^ 2) * (Q * (1 - r)) * deriv R s)
  rw [es, e₁, e₂]
  ring_nf

private theorem ladderOuter_slice_eq {p q T Y x : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := line3 1 p q T
    let J := fun la => ∫ a in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x a
    let H := Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log q)
    (∫ z in Ioi (0 : ℝ), ladderDressedRadial R true (p ^ 2) Y x z -
      ladderDressedRadial R true (q ^ 2) Y x z) =
      (ladderOuterLeadingCentered p q T Y x + H + J p) - J q := by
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
    (integral_ladderOuterLeading_log hp hpq hT hs hc hA hAB).1.const_mul W
  have hE (la : ℝ) : IntegrableOn (E la) (Ioi 0) := by
    have h := (measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c)
      (s := Ioi c) (f := ladderOuterRemainder R la Y x)
    have hpre : (fun z => c + z) ⁻¹' Ioi c = Ioi 0 := by ext z; simp
    rw [hpre] at h
    exact h.mpr (abs_integral_ladderOuterRemainder_le la hp hpq hT hY hx).1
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

private theorem integral_add_add_sub {f g h k : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hh : IntegrableOn h s) (hk : IntegrableOn k s) :
    (∫ x in s, f x + g x + h x - k x) =
      (∫ x in s, f x) + (∫ x in s, g x) + (∫ x in s, h x) - ∫ x in s, k x :=
  (integral_sub ((hf.add hg).add hh) hk).trans
    (congrArg (· - ∫ x in s, k x) ((integral_add (hf.add hg) hh).trans
      (congrArg (· + ∫ x in s, h x) (integral_add hf hg))))

/-- The normalized outer placement minus its heavy logarithm is uniformly
bounded by `167 / sqrt T` with the dressed Pauli coefficient. -/
theorem abs_main3_ladder_outer_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let F := ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P 0 p q T).re -
      Real.log b / 2 * F| ≤ 167 / √T := by
  intro a b F
  have ha : 0 < a := div_pos hp hm
  have hab : a ≤ b := hpa.trans hqb
  have hpos := zero_lt_one.trans_le hT
  let R := line3 1 a b T
  let L := ladderOuterLeadingCentered a b T
  let H := fun Y x => Y * x ^ 2 / 2 * R (shellArg 1 x) * (2 * Real.log b)
  let J := fun la Y x => ∫ z in Ioi (Y * (1 - Y)), ladderOuterRemainder R la Y x z
  have hEq := main3_ladder_eq_integral_ladderDressedRadial P he hm true hp hpq hpos hpT hqT
  change _ = (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    ladderDressedRadial R true (a ^ 2) Y x z - ladderDressedRadial R true (b ^ 2) Y x z) at hEq
  simp only [↓reduceIte] at hEq
  rw [hEq]
  obtain ⟨hLx, hLy, hL⟩ := abs_integral_ladderOuterLeadingCentered_le ha hpa hqb hT
  obtain ⟨hAx, hAy, hA⟩ := abs_integral_integral_ladderOuterRemainder_le a ha hab hpos
  obtain ⟨hBx, hBy, hB⟩ := abs_integral_integral_ladderOuterRemainder_le b ha hab hpos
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
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right (Real.sqrt_nonneg _) h
      _ = T := Real.mul_self_sqrt hpos.le
  have h81 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 81 by norm_num) (Real.sqrt_pos.2 hpos) hST
  refine (abs_add_le _ _).trans
    ((add_le_add hL ((abs_sub _ _).trans (add_le_add (hA.trans h81) (hB.trans h81)))).trans_eq ?_)
  ring
/-- Both radial ladder placements and the fixed vertex counterterm, with the common tail removed. -/
theorem abs_main3_ladder_pair_charge_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    |64 * π ^ 6 / P.e ^ 6 *
        ((1 / Complex.I) * (main3 P 0 p q T + main3 P 1 p q T + vertex3 P p q T)).re -
      (oneLoopF2 1 a - oneLoopF2 1 b) / 4 * photonTail (line3 1 a b T) 0| ≤ 234 / √T := by
  intro a b
  have h₀ := abs_main3_ladder_outer_centered_le P he hm hp hpq hT hpa hqb hpT hqT
  have h₁ := abs_main3_ladder_inner_centered_le P he hm hp hpq hT hpa hqb hpT hqT
  dsimp only at h₀ h₁
  simp only [mul_add, Complex.add_re]
  rw [normalized_vertex3_eq_ladderDeltaOne he hm hp hpq (zero_lt_one.trans_le hT) hpT hqT]
  refine (le_of_eq (congrArg abs (by ring))).trans
    ((abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring)))

end
end QED.ChainPilot.Cubic
end
