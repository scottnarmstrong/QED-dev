/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Bubble
public import QED.FourLoop.SetOneC.DecoupleDensity
public import QED.FourLoop.SetOneC.FlavourSum
public import QED.FourLoop.SetOneC.Pairing

/-!
# Group I(c): removal of the fermion regulators

`decoupling_of` proves that `FlavourStatement` (F), `UnitBoundStatement` (G) and `BubbleStatement`
(B) imply `DecouplingStatement` (H). The difference between
`decoupledPol X s` and `dressedPol s` is at most `s` times a quantity that depends on `X` only and
tends to zero (`decoupled_le`), so both parts of `DecouplingStatement` hold, with growth of first
order in `s`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set QED.WickModel QED.OrderNine
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density weight_int)
open QED.ChainPilot.Same.Folded

namespace QED.FourLoop.DressedLoop

noncomputable section

variable {X : Params} {F G : ℝ → ℝ} {A C β s T : ℝ}

/-! ### Integrals over the squared photon mass -/

theorem tail_integrable (hβ : 0 < β) (hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hF : ∀ u, 0 < u → |F u| ≤ A * u ^ (-1 - β)) (hT : 0 < T) : IntegrableOn F (Ioi T) :=
  (power_integrable hβ hT A).mono' (hm.mono_set (Ioi_subset_Ioi hT.le)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hF u (hT.trans hu))

theorem abs_tail_le (hβ : 0 < β) (hF : ∀ u, 0 < u → |F u| ≤ A * u ^ (-1 - β)) (hT : 0 < T) :
    |∫ u in Ioi T, F u| ≤ A / β * T ^ (-β) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (power_integrable hβ hT A) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      using hF u (hT.trans hu))).trans_eq ?_
  exact power_integral hβ hT A

theorem tail_measurable (hF : IntegrableOn F (Ioi 4)) :
    AEStronglyMeasurable (fun v => ∫ u in Ioi (mass v), F u) QFT.Corner.μ := by
  have hQ : Integrable ((Ioi (4 : ℝ)).indicator F) := hF.integrable_indicator measurableSet_Ioi
  have hc := intervalIntegral.continuous_primitive
    (fun a b => hQ.intervalIntegrable (a := a) (b := b)) 4
  have hm : Measurable mass := by unfold mass; fun_prop
  refine ((hc.measurable.comp hm).const_sub
    (∫ u in Ioi 4, (Ioi (4 : ℝ)).indicator F u)).aestronglyMeasurable.congr ?_
  filter_upwards [QFT.Corner.inside] with v hv
  have h := intervalIntegral.integral_interval_add_Ioi (hQ.integrableOn (s := Ioi 4))
    (hQ.integrableOn (s := Ioi (mass v)))
  have e : ∫ u in Ioi (mass v), (Ioi (4 : ℝ)).indicator F u = ∫ u in Ioi (mass v), F u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu =>
      indicator_of_mem (show u ∈ Ioi (4 : ℝ) from (supported hv).trans_lt hu) F
  simp only [Function.comp]
  rw [← e, ← h, add_sub_cancel_left]

/-! ### The weight without regulators -/

/-- The weight of the inner bubble without regulators. -/
def plainWeight (v : ℝ) : ℝ := 4 / v * profile 1 v

theorem plainWeight_measurable : Measurable plainWeight := by
  unfold plainWeight profile slow speed
  fun_prop

theorem massPower_measurable (β : ℝ) : Measurable fun v => mass v ^ (-β) := by
  unfold mass
  fun_prop

theorem plainWeight_integrable (hβ : 0 < β) :
    Integrable (fun v => |plainWeight v| * mass v ^ (-β)) QFT.Corner.μ := by
  have hi : Integrable (fun v : ℝ => 4 * v ^ (4 * β - 1)) QFT.Corner.μ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul 4
  refine hi.mono' ((plainWeight_measurable.norm.mul
    (massPower_measurable β)).aestronglyMeasurable) ?_
  filter_upwards [QFT.Corner.inside] with v hv
  have hv0 := hv.1
  have hM : mass v ^ (-β) ≤ v ^ (4 * β) := by
    unfold mass
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by norm_num) (by positivity), inv_div,
      ← Real.rpow_natCast v 4, ← Real.rpow_mul hv0.le]
    push_cast
    exact div_le_self (by positivity) (Real.one_le_rpow (by norm_num) hβ.le)
  have hM0 : 0 ≤ mass v ^ (-β) := Real.rpow_nonneg (mass_pos hv).le _
  have hp : |profile 1 v| ≤ 1 := (QED.ChainPilot.Same.Folded.profile_suitable le_rfl).bound v hv0
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hM0), plainWeight, abs_mul,
    abs_of_pos (by positivity : 0 < 4 / v), Real.rpow_sub hv0, Real.rpow_one]
  calc _ ≤ 4 / v * 1 * v ^ (4 * β) := by gcongr
    _ = _ := by ring

theorem weightDiff_integrable (hX : Regulated X) (hβ : 0 < β) :
    Integrable (fun v => |density X v - plainWeight v| * mass v ^ (-β)) QFT.Corner.μ := by
  have hd := weight_int hX
  refine (hd.abs.add (plainWeight_integrable hβ)).mono'
    ((hd.aestronglyMeasurable.sub plainWeight_measurable.aestronglyMeasurable).norm.mul
      (massPower_measurable β).aestronglyMeasurable) ?_
  filter_upwards [QFT.Corner.inside] with v hv
  have hM0 : 0 ≤ mass v ^ (-β) := Real.rpow_nonneg (mass_pos hv).le _
  have hM1 : mass v ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [supported hv]) (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hM0)]
  simp only [Pi.add_apply]
  nlinarith [abs_sub (density X v) (plainWeight v), abs_nonneg (density X v),
    abs_nonneg (plainWeight v)]

/-! ### The comparison -/

/-- The weighted distance of the bubble weights. -/
def bubbleGap (X : Params) (β : ℝ) : ℝ :=
  ∫ v, |density X v - 4 / v * profile 1 v| * mass v ^ (-β) ∂QFT.Corner.μ

/-- The weighted size of the bubble weight without regulators. -/
def bubbleSize (β : ℝ) : ℝ := ∫ v, |plainWeight v| * mass v ^ (-β) ∂QFT.Corner.μ

theorem plain_integrable (hβ : 0 < β) (hF : IntegrableOn F (Ioi 4))
    (hb : ∀ T, 0 < T → |∫ u in Ioi T, F u| ≤ A * T ^ (-β)) :
    Integrable (fun v => plainWeight v * ∫ u in Ioi (mass v), F u) QFT.Corner.μ := by
  refine ((plainWeight_integrable hβ).mul_const A).mono'
    (plainWeight_measurable.aestronglyMeasurable.mul (tail_measurable hF)) ?_
  filter_upwards [QFT.Corner.inside] with v hv
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hb _ (mass_pos hv)) (abs_nonneg _)).trans_eq (by ring)

theorem dressed_le (h : TameDensity unitDensity C β) (hs : 0 ≤ s) :
    |dressedPol s| ≤ s * (C / β * bubbleSize β) := by
  have hb (T : ℝ) (hT : 0 < T) := abs_tail_le h.pos (fun u hu => h.le hs hu) hT
  rw [← Real.norm_eq_abs, dressedPol]
  refine (norm_integral_le_of_norm_le ((plainWeight_integrable h.pos).mul_const (C * s / β))
    ?_).trans_eq ?_
  · filter_upwards [QFT.Corner.inside] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hb _ (mass_pos hv)) (abs_nonneg _)).trans_eq
      (by rw [plainWeight]; ring)
  · rw [integral_mul_const, bubbleSize]
    ring

/-- The constant in the bound of the contribution of the copies. -/
def copyConst (C β : ℝ) : ℝ := 21 * C + 6 / (1 - β)

/-- What bounds the effect of the fermion regulators, up to the factor `s`. -/
def removalError (C β : ℝ) (X : Params) : ℝ :=
  bubbleGap X β * ((C + copyConst C β) / β) +
    bubbleSize β * (copyConst C β / β * (lightest X ^ β / lightest X))

/-- **The effect of the fermion regulators on the dressed polarization.** -/
theorem decoupled_le (hF : FlavourStatement) (h : TameDensity unitDensity C β) (hX : Regulated X)
    (hs : 0 ≤ s) : |decoupledPol X s - dressedPol s| ≤ s * removalError C β X := by
  have hβ := h.pos
  have hβ1 := h.lt_one
  have hC := h.nonneg
  have hn1 := one_le_lightest hX
  have hn := one_pos.trans_le hn1
  have hE : 0 ≤ copyConst C β := by
    have : 0 < 1 - β := by linarith
    unfold copyConst; positivity
  set δ := lightest X ^ β / lightest X
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ 1 := by
    have := ratio_le hβ1.le one_pos hn1
    simpa using this
  have hq (u : ℝ) (hu : 0 < u) := h.le hs hu
  have hr (u : ℝ) (hu : 0 < u) := density_remainder hF h hX hs hu
  have hd (u : ℝ) (hu : 0 < u) :
      |twoLoopDensity X s u| ≤ (C + copyConst C β) * s * u ^ (-1 - β) := by
    have h1 : |twoLoopDensity X s u| ≤
        |twoLoopDensity X s u - unitDensity s u| + |unitDensity s u| := by
      simpa using abs_add_le (twoLoopDensity X s u - unitDensity s u) (unitDensity s u)
    have h2 : copyConst C β * s * δ * u ^ (-1 - β) ≤ copyConst C β * s * u ^ (-1 - β) := by
      have h3 : 0 ≤ copyConst C β * s := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h3 hδ) (by positivity)
    have h3 := hr u hu
    have h4 := hq u hu
    change _ ≤ copyConst C β * s * δ * u ^ (-1 - β) at h3
    linarith
  have mq := (h.continuousOn hs).aestronglyMeasurable measurableSet_Ioi (μ := volume)
  have md := density_measurable hF h hX hs
  have iq {T : ℝ} (hT : 0 < T) := tail_integrable hβ mq hq hT
  have id {T : ℝ} (hT : 0 < T) := tail_integrable hβ md hd hT
  have bq (T : ℝ) (hT : 0 < T) := abs_tail_le hβ hq hT
  have bd (T : ℝ) (hT : 0 < T) := abs_tail_le hβ hd hT
  have br (T : ℝ) (hT : 0 < T) : |(∫ u in Ioi T, twoLoopDensity X s u) -
      ∫ u in Ioi T, unitDensity s u| ≤ copyConst C β * s * δ / β * T ^ (-β) := by
    rw [← integral_sub (id hT) (iq hT)]
    exact abs_tail_le hβ hr hT
  have i1 : Integrable (fun v => density X v * ∫ u in Ioi (mass v), twoLoopDensity X s u)
      QFT.Corner.μ := by
    refine ((weight_int hX).abs.mul_const ((C + copyConst C β) * s / β)).mono'
      ((weight_int hX).aestronglyMeasurable.mul (tail_measurable (id four_pos))) ?_
    filter_upwards [QFT.Corner.inside] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((bd _ (mass_pos hv)).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [supported hv]) (by linarith))
  have i2 := plain_integrable hβ (iq four_pos) bq
  have b1 := (weightDiff_integrable hX hβ).mul_const ((C + copyConst C β) * s / β)
  have b2 := (plainWeight_integrable hβ).mul_const (copyConst C β * s * δ / β)
  have e : decoupledPol X s - dressedPol s =
      ∫ v, (density X v * (∫ u in Ioi (mass v), twoLoopDensity X s u) -
        plainWeight v * ∫ u in Ioi (mass v), unitDensity s u) ∂QFT.Corner.μ :=
    (integral_sub i1 i2).symm
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (b1.add b2) ?_).trans_eq ?_
  · filter_upwards [QFT.Corner.inside] with v hv
    have hT := mass_pos hv
    have h1 := mul_le_mul_of_nonneg_left (bd _ hT) (abs_nonneg (density X v - plainWeight v))
    have h2 := mul_le_mul_of_nonneg_left (br _ hT) (abs_nonneg (plainWeight v))
    set P := ∫ u in Ioi (mass v), twoLoopDensity X s u
    set Q := ∫ u in Ioi (mass v), unitDensity s u
    rw [show density X v * P - plainWeight v * Q =
      (density X v - plainWeight v) * P + plainWeight v * (P - Q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add h1 h2).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  · simp only [Pi.add_apply]
    rw [integral_add b1 b2, integral_mul_const, integral_mul_const]
    unfold removalError bubbleGap bubbleSize plainWeight
    ring

theorem removalError_lim (hB : BubbleStatement) (hβ : 0 < β) (hβ1 : β < 1) (C : ℝ) :
    Tendsto (removalError C β) fermionRemoval (𝓝 0) := by
  have h1 : Tendsto (fun X => bubbleGap X β) fermionRemoval (𝓝 0) := hB β hβ hβ1
  have h2 : Tendsto (fun X => lightest X ^ β / lightest X) fermionRemoval (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)).comp lightest_atTop).congr' ?_
    filter_upwards [regulated_eventually] with X hX
    have hn := one_pos.trans_le (one_le_lightest hX)
    simp only [Function.comp]
    rw [neg_sub, Real.rpow_sub hn, Real.rpow_one]
  have h := (h1.mul_const ((C + copyConst C β) / β)).add
    ((h2.const_mul (copyConst C β / β)).const_mul (bubbleSize β))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at h
  exact h

/-- **`DecouplingStatement` from `FlavourStatement`, `UnitBoundStatement` and
`BubbleStatement`.** -/
theorem decoupling_of (hF : FlavourStatement) (hG : UnitBoundStatement) (hB : BubbleStatement) :
    DecouplingStatement := by
  obtain ⟨C, β, h⟩ := exists_tameDensity hG
  have hE := removalError_lim hB h.pos h.lt_one C
  refine ⟨⟨C / β * bubbleSize β + 1, 1, by norm_num, ?_⟩, fun s hs => ?_⟩
  · filter_upwards [regulated_eventually, hE.eventually_le_const one_pos] with X hX h1 s hs
    have h2 := decoupled_le hF h hX hs
    have h3 := dressed_le h hs
    have h4 := mul_le_mul_of_nonneg_left h1 hs
    have h5 : |decoupledPol X s| ≤ |decoupledPol X s - dressedPol s| + |dressedPol s| := by
      simpa using abs_add_le (decoupledPol X s - dressedPol s) (dressedPol s)
    have h6 : 0 ≤ bubbleSize β := integral_nonneg_of_ae (by
      filter_upwards [QFT.Corner.inside] with v hv
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mass_pos hv).le _))
    have h7 : 0 ≤ C / β * bubbleSize β := mul_nonneg (div_nonneg h.nonneg h.pos.le) h6
    rw [Real.rpow_one]
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz := hE.const_mul s
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [regulated_eventually] with X hX using decoupled_le hF h hX hs

/-- **`DecouplingStatement` from `UnitBoundStatement`**, with `FlavourStatement` and
`BubbleStatement` proved in `Flavour.flavourStatement` and `bubble_statement`. -/
theorem decoupling_statement_of (hG : UnitBoundStatement) : DecouplingStatement :=
  decoupling_of Flavour.flavourStatement hG bubble_statement

end

end QED.FourLoop.DressedLoop

end
