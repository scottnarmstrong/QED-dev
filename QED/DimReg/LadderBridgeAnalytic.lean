/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeBound
import QED.DimReg.CubeMellin
import QED.DimReg.TwoLoopBridgeLP
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Holomorphy and dominated convergence of the ladder remainder

The product measure is over the two unit intervals and the positive radial
axis from \`QED/DimReg/LadderBridgeSubtractions.lean\`. The bound in
\`QED/DimReg/LadderBridgeBound.lean\` applies to this whole domain.
It gives both the continuation in the auxiliary line parameter and continuity
at four dimensions when that parameter is zero.
-/

public section

open MeasureTheory Set Complex Filter Topology Metric

namespace QED.DimReg.LadderBridge

/-- Two open unit intervals and the positive radial axis. -/
@[expose] noncomputable def ladderRadialMeasure : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioo 0 1)).prod ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioi 0)))

/-- The absolutely convergent radial remainder on the auxiliary line. -/
@[expose] noncomputable def ladderRadialIntegral (d l : ℂ) : ℂ :=
  ∫ p, ladderRadialRemainder d l p.1 p.2.1 p.2.2 ∂ladderRadialMeasure

theorem ae_ladderRadialMeasure :
    ∀ᵐ p ∂ladderRadialMeasure, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < p.2.2 := by
  simp only [ladderRadialMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioi))

private theorem ladderEdgePower_integrable :
    IntegrableOn (fun x : ℝ => x ^ (-4 / 5 : ℝ) * (1 - x) ^ (-4 / 5 : ℝ)) (Ioo 0 1) := by
  have h := betaIntegral_convergent (u := (1 / 5 : ℂ)) (v := (1 / 5 : ℂ))
    (by norm_num [div_re]) (by norm_num [div_re])
  have hi := h.1.mono_set Ioo_subset_Ioc_self
  refine IntegrableOn.congr_fun hi.norm (fun x hx => ?_) measurableSet_Ioo
  rw [norm_mul, ← ofReal_one, ← ofReal_sub, norm_cpow_eq_rpow_re_of_pos hx.1,
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
  norm_num [sub_re, div_re]

private theorem ladderAxisDom_integrable : IntegrableOn ladderAxisDom (Ioi (0 : ℝ)) := by
  have hs := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num : (-1 : ℝ) < -1 / 3)).1
  have hb := integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 / 5 : ℝ) < -1) zero_lt_one
  have hS : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (ha | ha) <;> linarith
    · intro ha
      rcases le_or_gt x 1 with hp | hp
      · exact Or.inl ⟨ha,hp⟩
      · exact Or.inr hp
  rw [← hS]
  exact (hs.congr_fun (fun _ hx => (ite_eq_left hx.2).symm) measurableSet_Ioc).union
    (hb.congr_fun (fun _ hx => (ite_eq_right (not_le.mpr hx)).symm) measurableSet_Ioi)

theorem integrable_ladderRadialDom :
    Integrable (fun p : ℝ × ℝ × ℝ => ladderRadialDom p.1 p.2.1 p.2.2) ladderRadialMeasure := by
  have h := ladderEdgePower_integrable.mul_prod
    (ladderEdgePower_integrable.mul_prod ladderAxisDom_integrable)
  rw [ladderRadialMeasure]
  convert h using 1
  funext p
  simp only [ladderRadialDom, ladderEdgeDom]
  ring

private theorem ladderMeasurable_cpow {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : Measurable f) (c : ℂ) : Measurable fun x => f x ^ c := by
  simp_rw [cpow_def]
  exact Measurable.ite (measurableSet_eq_fun hf measurable_const) measurable_const
    (continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul_const c))

theorem measurable_ladderRadialRemainder (d l : ℂ) :
    Measurable (fun p : ℝ × ℝ × ℝ => ladderRadialRemainder d l p.1 p.2.1 p.2.2) := by
  let Y : ℝ × ℝ × ℝ → ℝ := Prod.fst
  let x : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1
  let u : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2
  let r := fun p => x p * (1 - Y p) / Y p
  have hy : Measurable Y := measurable_fst
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hu : Measurable u := measurable_snd.comp measurable_snd
  have hr : Measurable r := (hx.mul (measurable_const.sub hy)).div hy
  have hgate : Measurable (fun p => ladderRadialGate l (r p) (u p)) := by
    unfold ladderRadialGate
    exact Measurable.ite (measurableSet_lt hr hu)
      (ladderMeasurable_cpow (continuous_ofReal.measurable.comp
        (measurable_const.sub (hr.div hu))) _) measurable_const
  have hn : Measurable (fun p => ladderNumeratorNoPair d (Y p + (1 - Y p) * x p) (x p)) := by
    unfold ladderNumeratorNoPair
    dsimp only
    fun_prop
  have ht : Measurable (fun p => ladderOuterSoftCoeff d (Y p) (x p)) := by
    unfold ladderOuterSoftCoeff
    fun_prop
  have hp : Measurable (fun p => ladderUVPoly d (x p)) := by
    unfold ladderUVPoly
    fun_prop
  have hq : Measurable (fun p => ladderInverseRadialPoly d (Y p) (x p)) := by
    unfold ladderInverseRadialPoly
    dsimp only
    fun_prop
  let ε := ladderEpsilon d
  let k := fun p => ladderRadialGate l (r p) (u p)
  let t := fun p => ladderOuterSoftCoeff d (Y p) (x p)
  let n := fun p => ladderNumeratorNoPair d (Y p + (1 - Y p) * x p) (x p)
  let v := fun p => ladderUVPoly d (x p)
  let q := fun p => ladderInverseRadialPoly d (Y p) (x p)
  have CX := continuous_ofReal.measurable.comp hx
  have CY := continuous_ofReal.measurable.comp hy
  have CU := continuous_ofReal.measurable.comp hu
  have m1 := ladderMeasurable_cpow CX (-2 * ε + 8 * l)
  have m2 := ladderMeasurable_cpow CY (-2 * ε - l)
  have m3 := ladderMeasurable_cpow (continuous_ofReal.measurable.comp (hy.const_sub 1))
    (6 * l)
  have m4 := ladderMeasurable_cpow (continuous_ofReal.measurable.comp (hx.const_sub 1))
    (3 * l)
  have m5 := ladderMeasurable_cpow CU ε
  have j1 := ladderMeasurable_cpow (CU.const_add 1) (-1 - 2 * ε - 6 * l)
  have j2 := ladderMeasurable_cpow (CU.const_add 1) (-2 - 2 * ε - 6 * l)
  have kd : Measurable (fun p => k p - 1) := hgate.sub_const 1
  have l0 : Measurable (fun p => Gamma (2 + 2 * ε + 6 * l) *
      (1 + (u p : ℂ)) ^ (-2 - 2 * ε - 6 * l) *
      (k p * (n p - t p) + (k p - 1) * t p) / ((x p : ℂ) * Y p)) :=
    ((j2.const_mul _).mul ((hgate.mul (hn.sub ht)).add (kd.mul ht))).div (CX.mul CY)
  have l1 : Measurable (fun p => Gamma (1 + 2 * ε + 6 * l) *
      (1 + (u p : ℂ)) ^ (-1 - 2 * ε - 6 * l) * (Y p : ℂ) / 2 *
      ((k p - 1) * v p + k p * (x p : ℂ) * q p / ((Y p : ℂ) ^ 2 * u p))) :=
    ((((j1.const_mul _).mul CY).div_const 2).mul
      ((kd.mul hp).add (((hgate.mul CX).mul hq).div ((CY.pow_const 2).mul CU))))
  exact ((((m1.mul m2).mul m3).mul m4).mul m5).mul (l0.add l1)

theorem integrable_ladderRadialRemainder {d l : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hl : ‖l‖ ≤ 1 / 1000) :
    Integrable (fun p : ℝ × ℝ × ℝ => ladderRadialRemainder d l p.1 p.2.1 p.2.2)
      ladderRadialMeasure := by
  obtain ⟨C, _, hC⟩ := exists_ladderRadialDom
  refine (integrable_ladderRadialDom.const_mul C).mono'
    (measurable_ladderRadialRemainder d l).aestronglyMeasurable ?_
  filter_upwards [ae_ladderRadialMeasure] with p hp
  exact hC hd hl hp.1 hp.2.1 hp.2.2

private theorem ladderGamma_differentiableAt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gamma z := by
  apply differentiableAt_Gamma
  intro m hm
  have h := congrArg re hm
  simp only [neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem ladderRadialRemainder_differentiableAt_line {d l : ℂ}
    (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) (hl : ‖l‖ ≤ 1 / 1000)
    {Y x u : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hu : 0 < u) :
    DifferentiableAt ℂ (fun l => ladderRadialRemainder d l Y x u) l := by
  have hX := hx.1
  have hY0 := hY.1
  have hx1 := sub_pos.mpr hx.2
  have hy1 := sub_pos.mpr hY.2
  have hu1 : 0 < 1 + u := by positivity
  have hU : 1 + (u : ℂ) = ((1 + u : ℝ) : ℂ) := by push_cast; rfl
  have he := (abs_re_le_norm (ladderEpsilon d)).trans hd
  have hl' := (abs_re_le_norm l).trans hl
  have hpos (j : ℕ) (hj : 0 < j) : 0 < ((j : ℂ) + 2 * ladderEpsilon d + 6 * l).re := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simp only [add_re, natCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).1, (abs_le.mp hl').1]
  have hg1 : DifferentiableAt ℂ
      (fun z => Gamma (1 + 2 * ladderEpsilon d + 6 * z)) l :=
    (ladderGamma_differentiableAt (by exact_mod_cast hpos 1 (by decide))).comp _ (by fun_prop)
  have hg2 : DifferentiableAt ℂ
      (fun z => Gamma (2 + 2 * ladderEpsilon d + 6 * z)) l :=
    (ladderGamma_differentiableAt (by exact_mod_cast hpos 2 (by decide))).comp _ (by fun_prop)
  have hGate : DifferentiableAt ℂ
      (fun z => ladderRadialGate z (x * (1 - Y) / Y) u) l := by
    unfold ladderRadialGate
    split_ifs with h
    · have hgu : 0 < 1 - (x * (1 - Y) / Y) / u := sub_pos.mpr ((div_lt_one hu).mpr h)
      simp_rw [LPChange.cpow_ofReal_pos hgu]
      fun_prop
    · exact differentiableAt_const _
  unfold ladderRadialRemainder
  dsimp only
  simp_rw [hU, LPChange.cpow_ofReal_pos hX, LPChange.cpow_ofReal_pos hY0,
    LPChange.cpow_ofReal_pos hx1, LPChange.cpow_ofReal_pos hy1, LPChange.cpow_ofReal_pos hu1]
  fun_prop

theorem differentiableOn_ladderRadialIntegral {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) :
    DifferentiableOn ℂ (ladderRadialIntegral d) (ball 0 (1 / 1000)) := by
  obtain ⟨C, _, hC⟩ := exists_ladderRadialDom
  intro l hl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball l hl
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_integral_of_holomorphic hr (integrable_ladderRadialDom.const_mul C)
    (fun z _ => (measurable_ladderRadialRemainder d z).aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_ladderRadialMeasure] with p hp z hz
    have hz' : ‖z‖ ≤ 1 / 1000 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hsub hz)
    exact hC hd hz' hp.1 hp.2.1 hp.2.2
  · filter_upwards [ae_ladderRadialMeasure] with p hp z hz
    have hz' : ‖z‖ ≤ 1 / 1000 := le_of_lt (by simpa [mem_ball, dist_zero_right] using hsub hz)
    exact (ladderRadialRemainder_differentiableAt_line hd hz' hp.1 hp.2.1
      hp.2.2).differentiableWithinAt

private theorem continuousAt_ladderRadialRemainder_four {Y x u : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (hu : 0 < u) :
    ContinuousAt (fun d => ladderRadialRemainder d 0 Y x u) 4 := by
  have hX := hx.1
  have hY0 := hY.1
  have hx1 := sub_pos.mpr hx.2
  have hy1 := sub_pos.mpr hY.2
  have hu1 : 0 < 1 + u := by positivity
  have hU : 1 + (u : ℂ) = ((1 + u : ℝ) : ℂ) := by push_cast; rfl
  have hε : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]
  have hεc : Continuous ladderEpsilon := by unfold ladderEpsilon; fun_prop
  have hg1 : ContinuousAt (fun z => Gamma (1 + 2 * ladderEpsilon z)) 4 :=
    continuousAt_Gamma_one.comp_of_eq (by fun_prop) (by simp [hε])
  have hg2 : ContinuousAt (fun z => Gamma (2 + 2 * ladderEpsilon z)) 4 := by
    refine (ladderGamma_differentiableAt (z := 2) (by norm_num)).continuousAt.comp_of_eq
      (by fun_prop) (by simp [hε])
  unfold ladderRadialRemainder ladderUVPoly ladderInverseRadialPoly ladderOuterSoftCoeff
    ladderNumeratorNoPair
  dsimp only
  simp_rw [mul_zero, sub_zero, add_zero, hU, LPChange.cpow_ofReal_pos hX,
    LPChange.cpow_ofReal_pos hY0, LPChange.cpow_ofReal_pos hx1, LPChange.cpow_ofReal_pos hy1,
    LPChange.cpow_ofReal_pos hu, LPChange.cpow_ofReal_pos hu1]
  fun_prop

/-- Dominated convergence on the full hierarchical domain. -/
theorem tendsto_ladderRadialIntegral :
    Tendsto (fun d => ladderRadialIntegral d 0) (𝓝 4) (𝓝 (ladderRadialIntegral 4 0)) := by
  obtain ⟨C, _, hC⟩ := exists_ladderRadialDom
  have he : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
  have h0 : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]
  have hnear : ∀ᶠ d : ℂ in 𝓝 4, ‖ladderEpsilon d‖ ≤ 1 / 100 := by
    have h := he.norm.tendsto
    rw [h0, norm_zero] at h
    exact h.eventually (Iic_mem_nhds (by norm_num))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ × ℝ => C * ladderRadialDom p.1 p.2.1 p.2.2)
    (Eventually.of_forall fun d => (measurable_ladderRadialRemainder d 0).aestronglyMeasurable)
  · filter_upwards [hnear] with d hd
    filter_upwards [ae_ladderRadialMeasure] with p hp
    exact hC hd (by simp) hp.1 hp.2.1 hp.2.2
  · exact integrable_ladderRadialDom.const_mul C
  · filter_upwards [ae_ladderRadialMeasure] with p hp
    exact (continuousAt_ladderRadialRemainder_four hp.1 hp.2.1 hp.2.2).tendsto

/-- Dominated convergence along the radial axis at each interior pair of bounded coordinates. -/
theorem tendsto_ladderIntegratedRadial {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun d => ∫ u in Ioi (0 : ℝ), ladderRadialRemainder d 0 Y x u) (𝓝 4)
      (𝓝 (∫ u in Ioi (0 : ℝ), ladderRadialRemainder 4 0 Y x u)) := by
  obtain ⟨C, _, hC⟩ := exists_ladderRadialDom
  have he : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
  have h0 : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]
  have hnear : ∀ᶠ d : ℂ in 𝓝 4, ‖ladderEpsilon d‖ ≤ 1 / 100 := by
    have h := he.norm.tendsto
    rw [h0, norm_zero] at h
    exact h.eventually (Iic_mem_nhds (by norm_num))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => (C * ladderEdgeDom Y x) * ladderAxisDom u)
    (Eventually.of_forall fun d =>
      ((measurable_ladderRadialRemainder d 0).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
  · filter_upwards [hnear] with d hd
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [ladderRadialDom, mul_assoc, Function.comp_apply, id_eq] using
      hC hd (by simp) hY hx hu
  · exact ladderAxisDom_integrable.const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (continuousAt_ladderRadialRemainder_four hY hx hu).tendsto

/-- After radial integration the bound consists of the same four endpoint powers. -/
theorem exists_ladderIntegratedRadialDom :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℂ} {Y x : ℝ}, ‖ladderEpsilon d‖ ≤ 1 / 100 →
      Y ∈ Ioo 0 1 → x ∈ Ioo 0 1 →
      ‖∫ u in Ioi (0 : ℝ), ladderRadialRemainder d 0 Y x u‖ ≤ C * ladderEdgeDom Y x := by
  obtain ⟨C, hC, h⟩ := exists_ladderRadialDom
  let I := ∫ u in Ioi (0 : ℝ), ‖ladderAxisDom u‖
  refine ⟨C * I, mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _), ?_⟩
  intro d Y x hd hY hx
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), (C * ladderEdgeDom Y x) * ‖ladderAxisDom u‖ := by
      refine norm_integral_le_of_norm_le (ladderAxisDom_integrable.norm.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have haxis : 0 ≤ ladderAxisDom u := by
        have hu0 : 0 < u := hu
        unfold ladderAxisDom
        split <;> exact Real.rpow_nonneg hu0.le _
      rw [Real.norm_eq_abs, abs_of_nonneg haxis, mul_assoc, ← ladderRadialDom]
      exact h hd (by simp) hY hx hu
    _ = _ := by rw [integral_const_mul]; unfold I; ring

/-- The four endpoint powers are integrable over the two unit intervals. -/
theorem integrable_ladderEdgeDom :
    Integrable (fun p : ℝ × ℝ => ladderEdgeDom p.1 p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  convert ladderEdgePower_integrable.mul_prod ladderEdgePower_integrable using 1
  funext p
  unfold ladderEdgeDom
  ring

end QED.DimReg.LadderBridge
