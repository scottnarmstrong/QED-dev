/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I2Poly
public import QED.ThreeLoopD.SetDMastersD8I2Projective
public import QED.DimReg.IrrDim
import QED.ThreeLoopD.SetDMastersI2Analytic
import QED.DimReg.ThreeLoopVal8SectorComparison

/-!
# Identification of the I₂ master

On the positive part of a small disk the sector integral is absolutely
convergent. Integrating its scale and fixing the sum over the massive
triangle gives the I₂ definition. The meromorphic identity theorem
extends the equality to the nonreal germ.
-/

public section

open Complex Filter Metric Set Topology MeasureTheory QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.ThreeLoop QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Integration.ChengWu (openSimplex)
open QED.Integration.Feynman (simplexPoint)

namespace QED.ThreeLoopD

open SetDCertFull

private def d8I2Dim (ε : ℂ) : ℂ := 4 - 2 * ε

private theorem differentiable_d8I2Dim : Differentiable ℂ d8I2Dim := by
  unfold d8I2Dim
  fun_prop

private def d8I2LeafForm (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6) : AffForm :=
  leafForm d8I2Deg (flagsOf T) ps (d8I2Sector.leafMin T ps) k

private theorem d8I2LeafS (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6) (ε : ℂ) :
    let f := d8I2LeafForm T ps k
    d8I2Sector.leafS T ps (fun _ _ => 1) d8I2Dim ε k =
      (d8I2Base f : ℂ) - (f.2.2 : ℂ) * ε := by
  dsimp only
  unfold d8I2LeafForm
  have H := leafExp_eq_eval_leafForm d8I2Deg (flagsOf T) ps
    (d8I2Sector.leafMin T ps) (fun _ => 1) (d8I2Dim ε) k
  rw [flagSet_flagsOf] at H
  simp only [LPSectorData.leafS, d8I2Sector] at H ⊢
  rw [H]
  simp only [AffForm.eval, d8I2Base, sum_map_finRange, mul_one, d8I2Dim]
  push_cast
  ring

private theorem d8I2Bounds {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hp : ps ∈ (d8I2Sector.tree T).paths) (k : Fin 6) :
    let f := d8I2LeafForm T ps k
    1 ≤ slopeZ d8I2Weight 2 f ∧ 0 ≤ d8I2Base f ∧
      (d8I2Base f = 0 → f.2.2 < 0) ∧ |f.2.2| ≤ 4 := by
  have h := (d8I2BoxCheck T).2 ps (by simpa only [d8I2Sector] using hp) k
  simpa only [d8I2LeafForm, LPSectorData.leafMin, d8I2Sector] using h

private theorem d8I2_reGt {ε : ℂ} (hε : ‖ε‖ < 1 / 40) :
    d8I2Sector.ReGt (fun _ _ => 1) d8I2Dim (-(1 : ℕ)) ε := by
  intro T ps hp k
  rw [d8I2LeafS]
  let f := d8I2LeafForm T ps k
  obtain ⟨_, hA, _, hB⟩ := d8I2Bounds hp k
  have hA' : 0 ≤ (d8I2Base f : ℝ) := by exact_mod_cast hA
  have hB' : |(f.2.2 : ℝ)| ≤ 4 := by exact_mod_cast hB
  have hε' : |ε.re| < 1 / 40 := (abs_re_le_norm ε).trans_lt hε
  have habs : |ε.re * (f.2.2 : ℝ)| < 1 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB' (abs_nonneg ε.re)]
  have he := (abs_lt.mp habs).2
  norm_num [sub_re, mul_re]
  change (f.2.2 : ℝ) * ε.re < 1 + (d8I2Base f : ℝ)
  linarith

private theorem d8I2_regular_of_irr {ε : ℂ} (hd : Irr (4 - 2 * ε))
    (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (hp : ps ∈ (d8I2Sector.tree T).paths)
    (k : Fin 6) (j : ℕ) :
    d8I2Sector.leafS T ps (fun _ _ => 1) d8I2Dim ε k + j ≠ 0 := by
  rw [d8I2LeafS]
  let f := d8I2LeafForm T ps k
  change ((d8I2Base f : ℂ) - (f.2.2 : ℂ) * ε + (j : ℂ)) ≠ 0
  intro he
  by_cases h : f.2.2 = 0
  · have H : 1 ≤ d8I2Base f := by
      obtain ⟨_,hA,h0,_⟩ := d8I2Bounds hp k
      change 0 ≤ d8I2Base f at hA
      by_contra hn
      have hA0 : d8I2Base f = 0 := by omega
      exact (lt_irrefl (0 : ℤ)) (h ▸ h0 hA0)
    have H' : (1 : ℝ) ≤ d8I2Base f := by exact_mod_cast H
    have hr := congrArg Complex.re he
    simp only [h, Int.cast_zero, zero_mul, sub_zero, add_re, intCast_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · exact hd.exponent_ne_zero h j he

private theorem d8I2_regular {ε : ℂ} (him : ε.im ≠ 0)
    (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (hp : ps ∈ (d8I2Sector.tree T).paths)
    (k : Fin 6) (j : ℕ) : d8I2Sector.leafS T ps (fun _ _ => 1) d8I2Dim ε k + j ≠ 0 :=
  d8I2_regular_of_irr (irr_dim him) T ps hp k j

private theorem d8I2_reGt_pos {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (hr : 0 < ε.re) :
    d8I2Sector.ReGt (fun _ _ => 1) d8I2Dim 0 ε := by
  intro T ps hp k
  rw [d8I2LeafS]
  let f := d8I2LeafForm T ps k
  obtain ⟨_, hA, hzero, hB⟩ := d8I2Bounds hp k
  change 0 ≤ d8I2Base f at hA
  change 0 < ((d8I2Base f : ℂ) - (f.2.2 : ℂ) * ε).re
  simp only [sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
  by_cases h : d8I2Base f = 0
  · have hb : (f.2.2 : ℝ) < 0 := by exact_mod_cast hzero h
    rw [h, Int.cast_zero, zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hb hr)
  · have hA' : (1 : ℝ) ≤ d8I2Base f := by exact_mod_cast (show 1 ≤ d8I2Base f by omega)
    have hB' : (f.2.2 : ℝ) ≤ 4 := (abs_le.mp (by exact_mod_cast hB)).2
    have hre : ε.re < 1 / 40 := (re_le_norm ε).trans_lt hε
    nlinarith [mul_le_mul_of_nonneg_right hB' hr.le]

private noncomputable def d8I2LP (ε : ℂ) : ℂ :=
  d8I2Sector.lpCont 1 (fun _ _ => 1) d8I2Dim ε

private noncomputable def d8I2Normalized (ε : ℂ) : ℂ :=
  Gamma (2 - ε) / Gamma (2 - 4 * ε) / Gamma (1 + ε) ^ 3 * d8I2LP ε

private theorem d8I2Normalized_meromorphic {ε : ℂ} (hε : ‖ε‖ < 1 / 40) :
    MeromorphicAt d8I2Normalized ε := by
  have h := d8I2Sector.meromorphicAt_lpCont 1 (fun _ => differentiable_const _)
    differentiable_d8I2Dim (d8I2_reGt hε)
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) : MeromorphicAt (fun z => Gamma (f z)) ε :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  exact ((g (f := fun z => 2 - z) (by fun_prop)).div
    (g (f := fun z => 2 - 4 * z) (by fun_prop)) |>.div
      ((g (f := fun z => 1 + z) (by fun_prop)).pow 3)).mul h

private theorem d8I2Normalized_eq_val8_of_irr {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (hd : Irr (4 - 2 * ε)) :
    d8I2Normalized ε = setDVal8Normalized sdM2.1 ε := by
  let n := toVec 9 sdM2.1
  have hn : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hν : (fun _ : Fin 6 => (1 : ℂ)) = fun i => (n (d8I2ActiveEmb i) : ℂ) := by
    funext i
    simp [n, d8I2Label_active]
  have hlin : face8HasLinearTerms sdM2.1 = true := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 d8I2ActiveEmb d8I2ActiveEmb_ne_last
  have hval := val8_eq_lpCont_active d8I2Sector d8I2Weight 2 (by decide)
    d8I2ActiveEmb σ hg n hn h8 d8I2ActiveEmb_label d8I2Poly_eval d8I2Poly_pos
    (face8_linear_witness _ hlin _ d8I2ActiveEmb_label) (fun _ _ hp k => (d8I2Bounds hp k).1)
    (ν := fun _ _ => 1) (d := d8I2Dim) (z := ε) 1 hν hd (d8I2_reGt hε) (d8I2_regular_of_irr hd)
  have hsum : ∑ i : Fin 9, (n i : ℂ) = 6 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 6 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  change d8I2Normalized ε = val8 n (d8I2Dim ε) / Gamma (1 + ε) ^ 3
  rw [hval]
  simp only [mellinActiveFactor8, hsum, hmax, Int.cast_one, Gamma_one, inv_one,
    Finset.prod_const_one, mul_one, d8I2Normalized, d8I2LP]
  rw [show d8I2Dim ε / 2 = 2 - ε by unfold d8I2Dim; ring,
    show 2 * d8I2Dim ε - 6 = 2 - 4 * ε by unfold d8I2Dim; ring]
  ring

private theorem d8I2Normalized_eq_val8 {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (him : ε.im ≠ 0) :
    d8I2Normalized ε = setDVal8Normalized sdM2.1 ε := d8I2Normalized_eq_val8_of_irr hε (irr_dim him)

private theorem setDMasterI2_normalized (ε : ℂ) :
    setDMasterI2 ε = Gamma (3 * ε) * i2PInt ε / Gamma (1 + ε) ^ 3 := by
  simp only [setDMasterI2, lr96I2, lr96C, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

private theorem setDMasterI2_meromorphic {ε : ℂ} (hε : ‖ε‖ < 1 / 40) :
    MeromorphicAt setDMasterI2 ε := by
  have hP := analyticOnNhd_i2PInt ε (by simpa only [Metric.mem_ball, dist_zero_right] using hε)
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f ε) : MeromorphicAt (fun z => Gamma (f z)) ε :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  rw [show setDMasterI2 = fun z => Gamma (3 * z) * i2PInt z / Gamma (1 + z) ^ 3
    from funext setDMasterI2_normalized]
  exact ((g (f := fun z => 3 * z) (by fun_prop)).mul hP.meromorphicAt).div
    ((g (f := fun z => 1 + z) (by fun_prop)).pow 3)

private theorem d8I2Normalized_eq_master {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (hr : 0 < ε.re) :
    d8I2Normalized ε = setDMasterI2 ε := by
  let ν : Fin 6 → ℂ := fun _ => 1
  have hP := d8I2_reGt_pos hε hr
  have hI := d8I2Sector.lpConvergent_of_re (ν := fun _ _ => 1) differentiable_d8I2Dim hP
  change LPConvergent (fun x => d8I2Poly.eval x) ν (d8I2Dim ε) at hI
  rw [← d8I2Family_lpPoly_eq] at hI
  have hLP := (d8I2Sector.lpIntegral_eq_lpCont 1 (ν := fun _ _ => 1) differentiable_d8I2Dim hP).symm
  change d8I2LP ε = lpIntegral (fun x => d8I2Poly.eval x) ν (d8I2Dim ε) at hLP
  rw [← d8I2Family_lpPoly_eq] at hLP
  have ha : d8I2Family.projA ν (d8I2Dim ε) = 3 * ε := by
    simp [FeynmanFamily.projA, d8I2Family, d8I2Dim, ν]
    ring
  have hb : d8I2Family.projB ν (d8I2Dim ε) = 2 - 4 * ε := by
    simp [FeynmanFamily.projB, d8I2Family, d8I2Dim, ν]
    ring
  have hre : ε.re < 1 / 40 := (re_le_norm ε).trans_lt hε
  have ha' : 0 < (d8I2Family.projA ν (d8I2Dim ε)).re := by
    rw [ha]
    norm_num [mul_re, hr]
  have hb' : 0 < (d8I2Family.projB ν (d8I2Dim ε)).re := by
    rw [hb]
    norm_num [sub_re, mul_re]
    linarith
  have hker : d8I2Family.projIntegrand ν (d8I2Dim ε) =
      fun x : Fin 5 → ℝ => d8I2Projective ε (simplexPoint x) := by
    funext x
    simp only [FeynmanFamily.projIntegrand, ha, hb, ν, sub_self, cpow_zero,
      Finset.prod_const_one, one_mul, d8I2Projective]
    rw [show -(2 - 4 * ε) = -2 + 4 * ε by ring, neg_mul]
  rw [d8I2Normalized, hLP, LPChange.lpIntegral_eq_proj _ _ _ d8I2Family_homogeneous
    d8I2Family_U_pos d8I2Family_F_pos ha' hb' hI, ha, hb, hker, d8I2Projective_integral,
    show d8I2Dim ε / 2 = 2 - ε by unfold d8I2Dim; ring, setDMasterI2_normalized]
  have hγ₂ : Gamma (2 - 4 * ε) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    rwa [hb] at hb'
  have hγ₁ : Gamma (2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [sub_re]; linarith)
  ring_nf at hγ₂ hγ₁ ⊢
  field_simp [hγ₂, hγ₁]

/-- Near zero, at irrational dimensions, I₂ agrees with its normalized val8 value. -/
theorem setDMasterI2_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) → setDMasterI2 ε = setDVal8Normalized sdM2.1 ε := by
  let U := ball (0 : ℂ) (1 / 40)
  let V := U ∩ {z : ℂ | 0 < z.re}
  have hMo : MeromorphicOn setDMasterI2 U := fun z hz =>
    setDMasterI2_meromorphic (by simpa only [U, mem_ball, dist_zero_right] using hz)
  have hNo : MeromorphicOn d8I2Normalized U := fun z hz =>
    d8I2Normalized_meromorphic (by simpa only [U, mem_ball, dist_zero_right] using hz)
  have hV : V ⊆ U := inter_subset_left
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hVn : V.Nonempty := by
    refine ⟨((1 / 80 : ℝ) : ℂ), ?_⟩
    norm_num [U, V, mem_ball, dist_zero_right, norm_real]
  have he := eventuallyEq_nhdsNE_of_meromorphicOn hMo hNo
    (convex_ball (0 : ℂ) (1 / 40)).isPreconnected hV hVo hVn
    (fun z hz => (d8I2Normalized_eq_master
      (by simpa only [U, mem_ball, dist_zero_right] using hz.1) hz.2).symm)
    (mem_ball_self (by norm_num))
  filter_upwards [he,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 40))] with z hz hB hd
  exact hz.trans (d8I2Normalized_eq_val8_of_irr (mem_ball_zero_iff.1 hB) hd)

/-- Near zero, at nonreal dimensions, I₂ agrees with its normalized val8 value. -/
theorem setDMasterI2_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI2 ε = setDVal8Normalized SetDCertFull.sdM2.1 ε :=
  eventually_nonreal_of_irr setDMasterI2_eq_val8Normalized_of_irr

end QED.ThreeLoopD
