/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderFrame.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicPlacements
public import QED.FourLoop.SetOne.CubicCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inner ladder split and charge estimate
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

private theorem ladderInnerMass_div_ge (la : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    x ≤ ladderInnerMass 1 la x / x := by
  rw [le_div_iff₀ hx.1, ladderInnerMass]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg la)]

private theorem ladderInner_integral_radial {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := line3 1 p q T
    let L := ladderLeadingWeight la Y x * photonTail R (ladderLeadingShift la Y x)
    let S := Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) * R (shellArg 1 Y)
    let f := ladderDressedRadial R false (la ^ 2) Y x
    IntegrableOn f (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), f z) = L + ladderInnerCenteredRemainder p q T la Y x - S := by
  intro R L S f
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let A := ladderLeadingShift la Y x
  let Co := (Y * x * (1 - x) / 2) / d
  let l := fun z : ℝ => Co * R ((Y ^ 2 + (z + c) * h) / d)
  let r := ladderInnerRadialRemainder p q T la Y x
  have hd := sub_pos.mpr hY.2
  have hh := hx.1.trans_le (ladderInnerMass_div_ge la hx)
  have hA : 0 ≤ A := add_nonneg (shellArg_nonneg 1 (Ioo_subset_Icc_self hY))
    (mul_nonneg hY.1.le hh.le)
  have e (z : ℝ) : (Y ^ 2 + (z + c) * h) / d = A + (h / d) * z := by
    dsimp only [A, ladderLeadingShift, c, shellArg, QED.TwoLoop.UnitVPLink.photonVar]
    rw [one_pow, one_mul]
    change (Y ^ 2 + (z + Y * d) * h) / d = Y ^ 2 / d + Y * h + h / d * z
    field_simp [show d ≠ 0 from hd.ne']
    ring
  have hl : IntegrableOn l (Ioi 0) := by
    refine Integrable.const_mul ?_ Co
    simp only [e]
    exact (integrableOn_Ioi_comp_mul_left_iff (fun z => R (A + z)) 0 (div_pos hh hd)).2
      (by simpa only [mul_zero] using
        integrableOn_line3_shift hp (hp.trans_le hpq) hT one_pos hA)
  have hr := (abs_integral_ladderInnerRadialRemainder_add_shell_le la hp hpq hT hY hx).1
  have eF (z : ℝ) : f z = l z + r z := by
    have es : Y ^ 2 + (z + c) * x + la ^ 2 * ((z + c) * (1 - x) / x) =
        Y ^ 2 + (z + c) * h := by
      dsimp only [h, ladderInnerMass]
      rw [one_pow, mul_one]
      field_simp [hx.1.ne']
      ring
    simp only [f, l, r, ladderDressedRadial, ladderInnerRadialRemainder,
      Bool.false_eq_true, ↓reduceIte]
    rw [es]
    dsimp only [Co, d, c]
    ring
  have ef : f = fun z => l z + r z := funext eF
  rw [ef]
  refine ⟨hl.add hr, ?_⟩
  rw [integral_add hl hr, integral_ladderLeading_radial R la hY hx]
  change L + (∫ z in Ioi (0 : ℝ), r z) = L + ((_ : ℝ) + S) - S
  ring

private theorem integrableOn_ladderInnerCentered_slice {p q T Y : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) :
    IntegrableOn (ladderInnerCenteredRemainder p q T la Y) (Ioo 0 1) := by
  let C := 17 / (2 * √T) + 6 / (√(1 - Y) * √T) +
    3 / T * (1 + Y * (1 - Y) * (-Real.log (1 - Y)))
  let b := 3 / T * (Y * (1 - Y))
  let f := ladderInnerCenteredRemainder p q T la Y
  let g := fun x : ℝ => C + b * (-Real.log x)
  have hlog : IntegrableOn (fun x : ℝ => -Real.log x) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      intervalIntegral.intervalIntegrable_log'.neg
  have hg : IntegrableOn g (Ioo 0 1) :=
    (integrableOn_const (by simp)).add (hlog.const_mul b)
  have hR : Measurable (line3 1 p q T) := (measurable_line3 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv (line3 1 p q T)
  have hRad : Measurable (fun u : ℝ × ℝ => ladderInnerRadialRemainder p q T la Y u.1 u.2) := by
    unfold ladderInnerRadialRemainder ladderInnerMass
    dsimp only
    fun_prop
  have hf : Measurable f := by
    unfold f ladderInnerCenteredRemainder ladderInnerMass
    exact (hRad.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable.add (by fun_prop)
  refine hg.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  refine (abs_integral_ladderInnerRadialRemainder_add_shell_le la hp hpq hT hY hx).2.trans_eq ?_
  dsimp only [C, b, g]
  ring

private theorem ladderInner_leading_integrable {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    let f := fun Y x => ladderLeadingWeight la Y x *
      photonTail (line3 1 p q T) (ladderLeadingShift la Y x)
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (f Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) := by
  intro f
  let B := photonK p q / T * π / 2
  have hm : Measurable fun u : ℝ × ℝ => f u.1 u.2 := by
    have hW : Measurable (fun u : ℝ × ℝ => ladderLeadingWeight la u.1 u.2) := by
      unfold ladderLeadingWeight ladderInnerMass
      fun_prop
    exact hW.mul (measurable_ladderLeadingTail p q T la)
  have hb {Y x : ℝ} (hY : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ‖f Y x‖ ≤ B := by
    have hh := ladderInnerMass_div_ge la hx
    have hM : 0 < ladderInnerMass 1 la x := by
      simpa using (lt_div_iff₀ hx.1).1 (hx.1.trans_le hh)
    have hW₀ : 0 ≤ ladderLeadingWeight la Y x := by
      unfold ladderLeadingWeight
      positivity [hY.1, sub_nonneg.mpr hx.2.le]
    have hW₁ : ladderLeadingWeight la Y x ≤ 1 / 2 := by
      have hM' : x ^ 2 ≤ ladderInnerMass 1 la x := by
        simpa only [pow_two] using (le_div_iff₀ hx.1).1 hh
      have hW : x ^ 2 * (1 - x) ≤ ladderInnerMass 1 la x :=
        (mul_le_of_le_one_right (sq_nonneg x) (sub_le_self 1 hx.1.le)).trans hM'
      unfold ladderLeadingWeight
      calc
        _ ≤ Y / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM).2 hW)
          (by positivity [hY.1])
        _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right hY.2.le (by norm_num)
    have hA : 0 ≤ ladderLeadingShift la Y x :=
      add_nonneg (shellArg_nonneg 1 (Ioo_subset_Icc_self hY))
        (mul_nonneg hY.1.le (hx.1.le.trans hh))
    have hTail := tail3_nonneg hp (hp.trans_le hpq) hT one_pos hA
    have hTail' : photonTail (line3 1 p q T) (ladderLeadingShift la Y x) ≤
        photonK p q / T * π := by
      simpa only [one_pow, mul_one] using tail3_le hp (hp.trans_le hpq) hT one_pos hA
    change ‖ladderLeadingWeight la Y x * _‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hW₀ hTail)]
    exact (mul_le_mul hW₁ hTail' hTail (by norm_num)).trans_eq (by unfold B; ring)
  have hI (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) : IntegrableOn (f Y) (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := B) (by simp)
      (hm.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hb hY hx
  refine ⟨hI, Measure.integrableOn_of_bounded (M := B) (by simp)
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo 0 1))).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
  refine (norm_integral_le_of_norm_le (g := fun _ : ℝ => B)
    (integrableOn_const (by simp)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hb hY hx
  · simp

private theorem ladderInner_shell_integrable {p q T : ℝ} {la : ℝ} (hla : 0 < la)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) :
    let f := fun Y x => Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
      line3 1 p q T (shellArg 1 Y)
    (∀ Y, IntegrableOn (f Y) (Ioo (0 : ℝ) 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) := by
  intro f
  let A := fun Y => Y ^ 2 * line3 1 p q T (shellArg 1 Y)
  let B := fun x => x * (1 - x) ^ 3 / ladderInnerMass 1 la x
  have e (Y x : ℝ) : f Y x = A Y * B x := by
    simp only [f, A, B, div_div_eq_mul_div]
    ring
  have hB : IntegrableOn B (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    have hNum : ContinuousOn (fun x : ℝ => x * (1 - x) ^ 3) (Icc 0 1) := by fun_prop
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (hNum.div (continuousOn_ladderInnerMass la) fun x hx =>
        (ladderInnerMass_pos one_pos hla hx).ne')
  have hA : IntegrableOn A (Ioo 0 1) := by
    have hm : Measurable A := (measurable_id.pow_const (2 : ℕ)).mul
      ((measurable_line3 1 p q).comp (measurable_const.prodMk (measurable_shellArg 1)))
    refine Measure.integrableOn_of_bounded (M := 1 / T) (by simp) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    have hArg := shellArg_nonneg 1 (Ioo_subset_Icc_self hY)
    have hR := line3_nonneg hp (hp.trans_le hpq) hT one_pos hArg
    have hR' := line3_le_single one_pos hp hpq hT hArg
    rw [one_pow, mul_one] at hR'
    rw [show A Y = Y ^ 2 * _ by rfl, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hR)]
    exact (mul_le_of_le_one_left hR (pow_le_one₀ hY.1.le hY.2.le)).trans
      (hR'.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hArg)))
  have ef : f = fun Y x => A Y * B x := funext fun Y => funext (e Y)
  rw [ef]
  refine ⟨fun Y => hB.const_mul (A Y), ?_⟩
  simp_rw [integral_const_mul]
  exact hA.mul_const _

private theorem ladderInner_integral_split {p q T : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 1 ≤ T) {la : ℝ} (hla : 0 < la) :
    let R := line3 1 p q T
    let J := fun Y x => ∫ z in Ioi (0 : ℝ), ladderDressedRadial R false (la ^ 2) Y x z
    let E := fun Y => ∫ x in Ioo (0 : ℝ) 1, ladderInnerCenteredRemainder p q T la Y x
    let F := ∫ x in (0 : ℝ)..1, reg3 T (p ^ 2) (q ^ 2) x
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (J Y) (Ioo 0 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, J Y x) (Ioo 0 1) ∧
      (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, J Y x) =
        ladderInnerLeading R la + (∫ Y in Ioo (0 : ℝ) 1, E Y) - outerSoftJ la * F := by
  intro R J E F
  let L := fun Y x => ladderLeadingWeight la Y x * photonTail R (ladderLeadingShift la Y x)
  let S := fun Y x => Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) * R (shellArg 1 Y)
  let C := ladderInnerCenteredRemainder p q T la
  have hpos := zero_lt_one.trans_le hT
  obtain ⟨hLi, hL⟩ := ladderInner_leading_integrable la hp hpq hpos
  obtain ⟨hSi, hS⟩ := ladderInner_shell_integrable hla hp hpq hpos
  have hCi Y hY := integrableOn_ladderInnerCentered_slice la hp hpq hpos (Y := Y) hY
  have hC := (abs_integral_ladderInnerCenteredRemainder_le la hp hpq hT).1
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, L Y x) (Ioo 0 1) at hL
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, S Y x) (Ioo 0 1) at hS
  change IntegrableOn E (Ioo 0 1) at hC
  have hX (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      J Y =ᵐ[volume.restrict (Ioo 0 1)] fun x => L Y x + C Y x - S Y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ladderInner_integral_radial la hp hpq hpos hY hx).2
  have hY : (fun Y => ∫ x in Ioo (0 : ℝ) 1, J Y x) =ᵐ[volume.restrict (Ioo 0 1)]
      fun Y => (∫ x in Ioo (0 : ℝ) 1, L Y x) + E Y - ∫ x in Ioo (0 : ℝ) 1, S Y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [integral_congr_ae (hX Y hY)]
    exact (integral_sub ((hLi Y hY).add (hCi Y hY)) (hSi Y)).trans
      (congrArg (· - ∫ x in Ioo (0 : ℝ) 1, S Y x) (integral_add (hLi Y hY) (hCi Y hY)))
  refine ⟨fun Y hY => (((hLi Y hY).add (hCi Y hY)).sub (hSi Y)).congr (hX Y hY).symm,
    ((hL.add hC).sub hS).congr hY.symm, ?_⟩
  rw [integral_congr_ae hY]
  have eI : (∫ Y in Ioo (0 : ℝ) 1,
      (∫ x in Ioo (0 : ℝ) 1, L Y x) + E Y - ∫ x in Ioo (0 : ℝ) 1, S Y x) =
      ((∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, L Y x) + ∫ Y in Ioo (0 : ℝ) 1, E Y) -
        ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, S Y x :=
    (integral_sub (hL.add hC) hS).trans
      (congrArg (· - ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, S Y x) (integral_add hL hC))
  rw [eI]
  have eL : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, L Y x) =
      ladderInnerLeading R la := by
    unfold ladderInnerLeading
    simp only [L, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have eS : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, S Y x) = outerSoftJ la * F := by
    simpa only [S, F, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      using integral_integral_ladderInnerShell p q T la
  rw [eL, eS]

/-- The radial inner ladder placement splits into its first radial master,
its shell-centered remainder, and the common dressed Pauli integral. -/
theorem main3_ladder_inner_eq_centered (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    let E := fun la =>
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderInnerCenteredRemainder a b T la Y x
    let F := ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P 1 p q T).re =
      ladderInnerLeading R a - ladderInnerLeading R b + (E a - E b) -
        (outerSoftJ a - outerSoftJ b) * F := by
  intro a b R E F
  have ha := div_pos hp hm
  have hab := div_lt_div_of_pos_right hpq hm
  have hb := ha.trans hab
  have hpos := zero_lt_one.trans_le hT
  let J := fun la Y x => ∫ z in Ioi (0 : ℝ), ladderDressedRadial R false (la ^ 2) Y x z
  have hEq := main3_ladder_eq_integral_ladderDressedRadial P he hm false hp hpq hpos hpT hqT
  change _ =
    (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R false (a ^ 2) Y x z - ladderDressedRadial R false (b ^ 2) Y x z) at hEq
  simp only [Bool.false_eq_true, ↓reduceIte] at hEq
  rw [hEq]
  obtain ⟨haXi, haYi, ea⟩ := ladderInner_integral_split ha hab.le hT ha
  obtain ⟨hbXi, hbYi, eb⟩ := ladderInner_integral_split ha hab.le hT hb
  have e : (fun Y => ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      ladderDressedRadial R false (a ^ 2) Y x z - ladderDressedRadial R false (b ^ 2) Y x z) =ᵐ[
        volume.restrict (Ioo 0 1)] fun Y =>
          (∫ x in Ioo (0 : ℝ) 1, J a Y x) - ∫ x in Ioo (0 : ℝ) 1, J b Y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with Y hY
    rw [← integral_sub (haXi Y hY) (hbXi Y hY)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact integral_sub (ladderInner_integral_radial a ha hab.le hpos hY hx).1
      (ladderInner_integral_radial b ha hab.le hpos hY hx).1
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, J a Y x) (Ioo 0 1) at haYi
  change IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, J b Y x) (Ioo 0 1) at hbYi
  rw [integral_congr_ae e, integral_sub haYi hbYi]
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, J a Y x) = _ at ea
  change (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, J b Y x) = _ at eb
  rw [ea, eb]
  ring

/-- The inner placement and fixed charge term, centered by the
dressed-photon tail and the heavy logarithm. -/
theorem abs_main3_ladder_inner_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    let F := ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P 1 p q T).re -
      (oneLoopF2 1 a - oneLoopF2 1 b) / 4 * photonTail R 0 +
      (ladderDeltaOne 1 a b + Real.log b / 2) * F| ≤ 67 / √T := by
  intro a b R F
  rw [main3_ladder_inner_eq_centered P he hm hp hpq hT hpT hqT]
  convert abs_ladderInner_centered_onShell_le (div_pos hp hm) hpa hqb hT using 1
  congr 1
  ring

end
end QED.ChainPilot.Cubic
end
