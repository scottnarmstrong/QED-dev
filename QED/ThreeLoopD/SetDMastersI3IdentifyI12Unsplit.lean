/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI12Weight
public import QED.ThreeLoopD.SetDMastersI3IdentifyI12PointBound
import QED.ThreeLoopD.SetDMastersI12RestAnalytic
import QED.DimReg.CubeMellin

/-!
# Holomorphy of the unsplit I₁₂ subtractions on the positive strip

Local domination follows by shifting the exponents of the separated
weights. All resulting exponents remain above the endpoint integrability
threshold throughout (0 < \operatorname{Re}\varepsilon < 1).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Topology QED.DimReg

namespace QED.ThreeLoopD

/-- The subtracted density, with its elementary factor shared by both terms. -/
noncomputable def i12UnsplitDensity (inner : ℂ → ℝ → ℝ → ℂ) (ε : ℂ) (z : ℝ × ℝ × ℝ) : ℂ :=
  i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2 * inner ε (i12CompareX z) (i12CompareY z)

/-- The homogeneous subtraction integral without further sector subtractions. -/
noncomputable def i12R0 (ε : ℂ) : ℂ :=
  ∫ z in i12CompareCube, i12UnsplitDensity i12Phi0 ε z

/-- The positive strip connecting the source and absolute convergence. -/
abbrev i12CompareStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

private theorem norm_i12Wt_shift (ε : ℂ) (p q : ℝ) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ i12CompareCube) :
    ‖i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2‖ * i12CompareX z ^ p * i12CompareY z ^ q =
      i12WeightR (2 * ε.re - 1 + q) (2 * ε.re - 1 + p) (-ε.re) (ε.re + p) (ε.re + q) z := by
  obtain ⟨hX,hY,_⟩ := i12CompareXY hz
  have H := congrArg (fun w : ℂ => ‖w‖) (i12WeightC_shift ε (p : ℂ) (q : ℂ) hz)
  simpa only [norm_mul, norm_cpow_eq_rpow_re_of_pos hX, norm_cpow_eq_rpow_re_of_pos hY,
    norm_i12WeightC hz, add_re, sub_re, neg_re, ofReal_re, one_re, mul_re,
    show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero] using H

private theorem norm_i12Wt_shift_le {ε : ℂ} {p q h : ℝ} {z : ℝ × ℝ × ℝ}
    (hz : z ∈ i12CompareCube)
    (h1 : h ≤ 2 * ε.re - 1 + q) (h2 : h ≤ 2 * ε.re - 1 + p)
    (h3 : h ≤ -ε.re) (h4 : h ≤ ε.re + p) (h5 : h ≤ ε.re + q) :
    ‖i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2‖ * i12CompareX z ^ p * i12CompareY z ^ q ≤
      i12WeightR h h h h h z := by
  rw [norm_i12Wt_shift ε p q hz]
  exact i12WeightR_le hz h1 h2 h3 h4 h5

theorem norm_i12Unsplit_le {ε : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hεl : δ ≤ ε.re) (hεr : ε.re ≤ 1 - δ) {z : ℝ × ℝ × ℝ} (hz : z ∈ i12CompareCube) :
    let p := -1 + δ / 2
    let B := i12WeightR p p p p p z
    ‖i12UnsplitDensity i12Phi0 ε z‖ ≤ (2 * (2 * ‖2 - 3 * ε‖ + 1)) * B ∧
      ‖i12UnsplitDensity i12Phi1 ε z‖ ≤ (15 * ‖2 - 3 * ε‖) * B := by
  dsimp only
  let p := -1 + δ / 2
  let B := i12WeightR p p p p p z
  let r := ε.re
  let X := i12CompareX z
  let Y := i12CompareY z
  let W := ‖i12Wt ε (i12CompareFrac z.1) z.2.1 z.2.2‖
  let a := 2 - 3 * ε
  obtain ⟨hX,hY,hXY⟩ := i12CompareXY hz
  have h0 := norm_i12Phi0_positive_strip (hδ.trans_le hεl) hX hY
    (by linarith : X ≤ 1) (by linarith : Y ≤ 1)
  have h1 := norm_i12Phi1_positive_strip (hδ.trans_le hεl) (by linarith) hX hY hXY
  have hW : 0 ≤ W := norm_nonneg _
  have g (a b : ℝ) (ha : p ≤ 2 * r - 1 + b) (hb : p ≤ 2 * r - 1 + a)
      (hc : p ≤ r + a) (hd : p ≤ r + b) : W * X ^ a * Y ^ b ≤ B :=
    norm_i12Wt_shift_le hz ha hb (by unfold p; linarith) hc hd
  have hA : W * (X * Y) ^ (-3 * r / 2) ≤ B := by
    rw [Real.mul_rpow hX.le hY.le, ← mul_assoc]
    exact g _ _ (by unfold p r; linarith) (by unfold p r; linarith)
      (by unfold p r; linarith) (by unfold p r; linarith)
  have hB : W * (X * Y) ^ (1 - 3 * r) ≤ B := by
    rw [Real.mul_rpow hX.le hY.le, ← mul_assoc]
    exact g _ _ (by unfold p r; linarith) (by unfold p r; linarith)
      (by unfold p r; linarith) (by unfold p r; linarith)
  have hC : W ≤ B := by
    have H := g 0 0 (by unfold p r; linarith) (by unfold p r; linarith)
      (by unfold p r; linarith) (by unfold p r; linarith)
    simpa only [Real.rpow_zero, mul_one] using H
  have hD : W * X ^ (1 - 3 * r) ≤ B := by
    have H := g (1 - 3 * r) 0 (by unfold p r; linarith) (by unfold p r; linarith)
      (by unfold p r; linarith) (by unfold p r; linarith)
    simpa only [Real.rpow_zero, mul_one] using H
  have hE : W * Y ^ (1 - 3 * r) ≤ B := by
    have H := g 0 (1 - 3 * r) (by unfold p r; linarith) (by unfold p r; linarith)
      (by unfold p r; linarith) (by unfold p r; linarith)
    simpa only [Real.rpow_zero, mul_one] using H
  unfold i12UnsplitDensity
  simp only [norm_mul]
  constructor
  · have H := mul_le_mul_of_nonneg_left h0 hW
    change W * ‖i12Phi0 ε X Y‖ ≤ (2 * (2 * ‖a‖ + 1)) * B
    refine H.trans ?_
    have hZ : W * (X * Y) ^ (-3 * r / 2) + W * (X * Y) ^ (1 - 3 * r) ≤ 2 * B := by
      linarith
    have hv := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 2 * ‖a‖ + 1)
    change W * ((2 * ‖a‖ + 1) * ((X * Y) ^ (-3 * r / 2) + (X * Y) ^ (1 - 3 * r))) ≤ _
    convert hv using 1 <;> ring
  · have H := mul_le_mul_of_nonneg_left h1 hW
    change W * ‖i12Phi1 ε X Y‖ ≤ (15 * ‖a‖) * B
    refine H.trans ?_
    have hZ : W + W * X ^ (1 - 3 * r) + W * Y ^ (1 - 3 * r) ≤ 3 * B := by
      linarith
    have hv := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 5 * ‖a‖)
    change W * (5 * ‖a‖ * (1 + X ^ (1 - 3 * r) + Y ^ (1 - 3 * r))) ≤ _
    convert hv using 1 <;> ring

private theorem i12Unsplit_ball {ε : ℂ} (hε : ε ∈ i12CompareStrip) :
    ∃ δ > 0, ∀ z ∈ ball ε δ, δ ≤ z.re ∧ z.re ≤ 1 - δ ∧ ‖z‖ ≤ ‖ε‖ + δ := by
  obtain ⟨h1,h2⟩ := hε
  let δ := min (ε.re / 2) ((1 - ε.re) / 2)
  refine ⟨δ, lt_min (by linarith) (by linarith), ?_⟩
  intro z hz
  have hd : ‖z - ε‖ ≤ δ := by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz.le
  have H := (abs_re_le_norm (z - ε)).trans hd
  rw [sub_re, abs_le] at H
  refine ⟨by linarith [min_le_left (ε.re / 2) ((1 - ε.re) / 2)],
    by linarith [min_le_right (ε.re / 2) ((1 - ε.re) / 2)], ?_⟩
  calc
    ‖z‖ = ‖(z - ε) + ε‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - ε‖ + ‖ε‖ := norm_add_le _ _
    _ ≤ ‖ε‖ + δ := by linarith

private theorem measurable_i12Unsplit0 (ε : ℂ) : Measurable (i12UnsplitDensity i12Phi0 ε) := by
  unfold i12UnsplitDensity i12Phi0 i12Wt i12CompareX i12CompareY i12CompareFrac
  fun_prop

private theorem measurable_i12Unsplit1 (ε : ℂ) : Measurable (i12UnsplitDensity i12Phi1 ε) := by
  unfold i12UnsplitDensity i12Phi1 i12Wt i12CompareX i12CompareY i12CompareFrac
  fun_prop

private theorem i12Unsplit_local {ε : ℂ} (hε : ε ∈ i12CompareStrip) :
    ∃ δ > 0, ∃ M₀ M₁ : (ℝ × ℝ × ℝ) → ℝ,
      IntegrableOn M₀ i12CompareCube ∧ IntegrableOn M₁ i12CompareCube ∧
      ∀ p ∈ i12CompareCube, ∀ z ∈ ball ε δ,
        ‖i12UnsplitDensity i12Phi0 z p‖ ≤ M₀ p ∧ ‖i12UnsplitDensity i12Phi1 z p‖ ≤ M₁ p := by
  obtain ⟨δ,hδ,hBall⟩ := i12Unsplit_ball hε
  let a := -1 + δ / 2
  let W := i12WeightR a a a a a
  let C := 2 + 3 * (‖ε‖ + δ)
  have hi := integrable_i12WeightR (p := a) (by unfold a; linarith)
  refine ⟨δ,hδ,fun p => (2 * (2 * C + 1)) * W p,fun p => (15 * C) * W p,
    hi.const_mul _,hi.const_mul _, ?_⟩
  intro p hp z hz
  obtain ⟨hl,hu,hn⟩ := hBall z hz
  have hC : ‖2 - 3 * z‖ ≤ C := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    unfold C
    linarith
  obtain ⟨hP,hQ⟩ := norm_i12Unsplit_le hδ hl hu hp
  have hw : 0 ≤ W p := i12WeightR_nonneg hp a a a a a
  exact ⟨hP.trans (mul_le_mul_of_nonneg_right (by linarith) hw),
    hQ.trans (mul_le_mul_of_nonneg_right (by linarith) hw)⟩

theorem integrable_i12Unsplit {ε : ℂ} (hε : ε ∈ i12CompareStrip) :
    IntegrableOn (i12UnsplitDensity i12Phi0 ε) i12CompareCube ∧
      IntegrableOn (i12UnsplitDensity i12Phi1 ε) i12CompareCube := by
  obtain ⟨δ,hδ,M₀,M₁,hi₀,hi₁,hB⟩ := i12Unsplit_local hε
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  exact ⟨hi₀.mono' (measurable_i12Unsplit0 ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem hm fun p hp => (hB p hp ε (mem_ball_self hδ)).1),
    hi₁.mono' (measurable_i12Unsplit1 ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem hm fun p hp => (hB p hp ε (mem_ball_self hδ)).2)⟩

theorem analyticOnNhd_i12Unsplit :
    AnalyticOnNhd ℂ i12R0 i12CompareStrip ∧ AnalyticOnNhd ℂ i12R1 i12CompareStrip := by
  have hO : IsOpen i12CompareStrip :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hm : MeasurableSet i12CompareCube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have Hd₀ : DifferentiableOn ℂ i12R0 i12CompareStrip := by
    intro ε hε
    obtain ⟨δ,hδ,M₀,_,hi₀,_,hB⟩ := i12Unsplit_local hε
    refine (differentiableAt_integral_of_holomorphic (F := i12UnsplitDensity i12Phi0)
      hδ hi₀ (fun z _ => (measurable_i12Unsplit0 z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem hm fun p hp z hz => (hB p hp z hz).1) ?_).differentiableWithinAt
    refine ae_restrict_of_forall_mem hm fun p hp => ?_
    obtain ⟨hX,hY,_⟩ := i12CompareXY hp
    exact ((differentiable_i12Wt (i12CompareFrac_pos hp.1) hp.2.1 hp.2.2).mul
      (differentiable_i12Phi0 hX hY)).differentiableOn
  have Hd₁ : DifferentiableOn ℂ i12R1 i12CompareStrip := by
    intro ε hε
    obtain ⟨δ,hδ,_,M₁,_,hi₁,hB⟩ := i12Unsplit_local hε
    refine (differentiableAt_integral_of_holomorphic (F := i12UnsplitDensity i12Phi1)
      hδ hi₁ (fun z _ => (measurable_i12Unsplit1 z).aestronglyMeasurable)
      (ae_restrict_of_forall_mem hm fun p hp z hz => (hB p hp z hz).2) ?_).differentiableWithinAt
    refine ae_restrict_of_forall_mem hm fun p hp => ?_
    obtain ⟨hX,hY,hS⟩ := i12CompareXY hp
    exact ((differentiable_i12Wt (i12CompareFrac_pos hp.1) hp.2.1 hp.2.2).mul
      (differentiable_i12Phi1 hX hY (by linarith))).differentiableOn
  exact ⟨fun ε hε => Hd₀.analyticAt (hO.mem_nhds hε),
    fun ε hε => Hd₁.analyticAt (hO.mem_nhds hε)⟩

end QED.ThreeLoopD
