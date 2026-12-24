/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Def
public import QED.ThreeLoopD.SetDMastersI3ActivePoly
public import QED.DimReg.IrrDim
import QED.DimReg.ThreeLoopVal8ContPoint

/-!
# Comparing physical dimensions with the active I₃ contour

The two exponent paths meet at the physical dimension. The positive
sector slopes give a common domain of continuation containing the
physical point and the region of absolute convergence.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe Irr halfPlane eventually_re_gt exists_open_of_atRe)

namespace QED.ThreeLoopD

open SetDCertFull

/-- Weight vector on the six active coordinates, zero off the face. -/
noncomputable def i3Slope9 : Fin 9 → ℕ :=
  Function.extend i3ActiveEmb i3ActiveWeight (fun _ => 0)

theorem i3Slope_on_active (i : Fin 6) : i3Slope9 (i3ActiveEmb i) = i3ActiveWeight i :=
  i3ActiveEmb.injective.extend_apply _ _ _

private theorem i3Slope_off_active (j : Fin 9) (hj : j ∉ Set.range i3ActiveEmb) :
    i3Slope9 j = 0 := Function.extend_apply' _ _ _ hj

private def i3AffineNu (ν : Fin 6 → ℂ) (l : ℂ) (i : Fin 6) : ℂ :=
  ν i + i3ActiveWeight i * l

private theorem differentiable_i3AffineNu (ν : Fin 6 → ℂ) (i : Fin 6) :
    Differentiable ℂ (fun l => i3AffineNu ν l i) := by
  unfold i3AffineNu
  fun_prop

private theorem i3Affine_eval (f : AffForm) (ν : Fin 6 → ℂ) (d l : ℂ) :
    f.eval (i3AffineNu ν l) (lineD 3 d l) =
      f.eval ν d + (slopeZ i3ActiveWeight 3 f : ℂ) * l := by
  simp only [AffForm.eval, i3AffineNu, lineD, slopeZ, sum_map_finRange]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem i3Slope_pos {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hps : ps ∈ (i3ActiveSector.tree T).paths) (k : Fin 6) :
    1 ≤ slopeZ i3ActiveWeight 3 (i3LeafForm T ps k) := by
  have hp : ps ∈ (i3TreeAt (flagIdx (flagsOf T))).paths := by
    simpa only [i3ActiveSector] using hps
  have h := (i3BoxCheck T).2 ps hp k
  simp only [formOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem i3Affine_re_part (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6))
    (k : Fin 6) (ν : Fin 6 → ℂ) (d l : ℂ) :
    (i3ActiveSector.leafS T ps (i3AffineNu ν) (lineD 3 d) l k).re =
      ((i3LeafForm T ps k).eval ν d).re + (slopeZ i3ActiveWeight 3 (i3LeafForm T ps k) : ℝ) *
        l.re := by
  rw [i3LeafS_eq, i3Affine_eval]
  simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]

private theorem i3Affine_eventually_leaf (ν : Fin 6 → ℂ) (d : ℂ)
    {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hps : ps ∈ (i3ActiveSector.tree T).paths) (k : Fin 6) :
    ∀ᶠ l in atRe, 0 < (i3ActiveSector.leafS T ps (i3AffineNu ν) (lineD 3 d) l k).re := by
  let f := i3LeafForm T ps k
  filter_upwards [eventually_re_gt |(f.eval ν d).re|] with l hl
  rw [i3Affine_re_part]
  have hZ : (1 : ℤ) ≤ slopeZ i3ActiveWeight 3 f := i3Slope_pos hps k
  have hR : (1 : ℝ) ≤ slopeZ i3ActiveWeight 3 f := by exact_mod_cast hZ
  have h₀ := abs_nonneg (f.eval ν d).re
  have h₁ := neg_le_abs (f.eval ν d).re
  have h₂ := mul_le_mul_of_nonneg_right hR (h₀.trans hl.le)
  change 0 < (f.eval ν d).re + (slopeZ i3ActiveWeight 3 f : ℝ) * l.re
  linarith

private theorem i3Affine_eventually_box (ν : Fin 6 → ℂ) (d : ℂ) (T : Finset (Fin 6)) :
    ∀ᶠ l in atRe, ∀ ps ∈ (i3ActiveSector.tree T).paths, ∀ k,
      0 < (i3ActiveSector.leafS T ps (i3AffineNu ν) (lineD 3 d) l k).re := by
  let P := (i3ActiveSector.tree T).paths
  let ok (ps : List (Fin 6 × Fin 6)) (l : ℂ) :=
    ∀ k : Fin 6, 0 < (i3ActiveSector.leafS T ps (i3AffineNu ν) (lineD 3 d) l k).re
  have hP : {ps | ps ∈ P}.Finite := P.finite_toSet
  have hk (ps : List (Fin 6 × Fin 6)) (hps : ps ∈ P) : ∀ᶠ l in atRe, ok ps l :=
    eventually_all.mpr (fun k : Fin 6 => i3Affine_eventually_leaf ν d hps k)
  exact (eventually_all_finite hP (l := atRe) (p := ok)).2 hk

private theorem i3Affine_eventually_reGt (ν : Fin 6 → ℂ) (d : ℂ) :
    ∀ᶠ l in atRe, i3ActiveSector.ReGt (i3AffineNu ν) (lineD 3 d) 0 l := by
  unfold LPSectorData.ReGt
  exact eventually_all.mpr (i3Affine_eventually_box ν d)

theorem i3Active_converges (b : Fin 6 → ℝ) (c : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (i3Slope9 (i3ActiveEmb i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend i3ActiveEmb x) ^ (-(c + (3 : ℕ) * l.re))) (posOrthant 6) := by
  have hM : Measurable (fun x : Fin 6 → ℝ => i3ActivePoly.eval x) :=
    (continuous_npolyEval _).measurable
  filter_upwards [i3Affine_eventually_reGt (fun i => (b i : ℂ)) (2 * (c : ℂ))] with l hl
  have hI := i3ActiveSector.lpConvergent_of_re (differentiable_lineD 3 _) hl
  change LPConvergent (fun x => i3ActivePoly.eval x) _ _ at hI
  rw [lpConvergent_iff_re hM i3ActivePoly_pos] at hI
  simp only [i3AffineNu, add_re, mul_re, natCast_re, natCast_im, ofReal_re, zero_mul,
    sub_zero, lineD, re_ofNat, im_ofNat] at hI
  simp_rw [← i3ActivePoly_eval, i3Slope_on_active]
  convert hI using 4
  norm_num
  ring

private theorem i3Affine_convex (ν : Fin 6 → ℂ) (d : ℂ) :
    Convex ℝ (halfPlane ∩ {l | i3ActiveSector.ReGt (i3AffineNu ν) (lineD 3 d) (-1) l}) := by
  refine (convex_halfSpace_re_gt (-1)).inter ?_
  intro x hx y hy a b ha hb hab T ps hps k
  have h₁ := hx T ps hps k
  have h₂ := hy T ps hps k
  rw [i3Affine_re_part] at h₁ h₂ ⊢
  simp only [add_re, smul_re, smul_eq_mul]
  by_cases ha' : a = 0
  · have hb' : b = 1 := by linarith
    simp only [ha', hb', zero_mul, one_mul, zero_add]
    exact h₂
  · have h₃ := mul_lt_mul_of_pos_left h₁ (lt_of_le_of_ne ha (Ne.symm ha'))
    have h₄ := mul_le_mul_of_nonneg_left h₂.le hb
    nlinarith [congrArg (fun r : ℝ => r * (((i3LeafForm T ps k).eval ν d).re + 1)) hab]

private theorem i3Affine_phys_zero (ν : Fin 6 → ℂ) (d : ℂ) :
    i3AffineNu ν 0 = ν ∧ lineD 3 d 0 = d := by
  constructor
  · funext i
    simp [i3AffineNu]
  · simp [lineD]

private theorem i3Active_endpoint (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) (hne : ε ≠ 0)
    (J : ℂ → ℂ) (hMer : MeromorphicOn J halfPlane) (hCont : ContinuousAt J 0)
    (hFar : ∀ᶠ l in atRe, J l =
      lpIntegral (fun x => i3ActivePoly.eval x) (i3AffineNu (i3PhysNu dot ε) l)
        (lineD 3 (i3PhysDim ε) l)) :
    J 0 = i3PhysLP dot ε := by
  let ν := i3AffineNu (i3PhysNu dot ε)
  let d := lineD 3 (i3PhysDim ε)
  let U := halfPlane ∩ {l | i3ActiveSector.ReGt ν d (-1) l}
  let C := i3ActiveSector.lpCont 1 ν d
  have hDiffν : ∀ i, Differentiable ℂ (fun l => ν l i) := differentiable_i3AffineNu _
  have hDiffd : Differentiable ℂ d := differentiable_lineD _ _
  have hMer' : MeromorphicOn C U := by
    intro l hl
    have h : i3ActiveSector.ReGt ν d (-1) l := hl.2
    exact i3ActiveSector.meromorphicAt_lpCont 1 hDiffν hDiffd
      (by simpa only [Nat.cast_one] using h)
  obtain ⟨hν, hd⟩ := i3Affine_phys_zero (i3PhysNu dot ε) (i3PhysDim ε)
  have he (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6) :
      i3ActiveSector.leafS T ps ν d 0 k =
        i3ActiveSector.leafS T ps (i3PhysNu dot) i3PhysDim ε k := by
    rw [i3LeafS_eq, i3LeafS_eq]
    exact congrArg₂ (i3LeafForm T ps k).eval hν hd
  have h0 : i3ActiveSector.ReGt ν d (-1) 0 := by
    intro T ps hp k
    rw [he]
    exact i3Phys_reGt dot hε T ps hp k
  have hC : ContinuousAt C 0 := by
    refine (i3ActiveSector.analyticAt_lpCont 1 hDiffν hDiffd
      (by simpa only [Nat.cast_one] using h0) fun T ps hp k j => ?_).continuousAt
    rw [he]
    exact i3PhysLeaf_ne dot hε (Or.inr hne) hp k j
  have hf : ∀ᶠ l in atRe, i3ActiveSector.ReGt ν d 0 l ∧ J l = C l := by
    filter_upwards [hFar, i3Affine_eventually_reGt (i3PhysNu dot ε) (i3PhysDim ε)] with l hl hc
    exact ⟨hc, hl.trans (i3ActiveSector.lpIntegral_eq_lpCont 1 hDiffd hc)⟩
  obtain ⟨V, hV, hVne, hVU, hVEq⟩ := exists_open_of_atRe hf
  have hVU' : V ⊆ U := fun l hl => ⟨hVU hl, fun T ps hp k =>
    lt_trans (by norm_num) ((hVEq l hl).1 T ps hp k)⟩
  have hc : J =ᶠ[𝓝[≠] (0 : ℂ)] C :=
    eventuallyEq_nhdsNE_of_meromorphicOn (fun l (hl : l ∈ U) => hMer l hl.1) hMer'
      (i3Affine_convex _ _).isPreconnected hVU' hV hVne (fun l hl => (hVEq l hl).2)
      ⟨by norm_num [halfPlane], h0⟩
  have hJ0 := tendsto_nhds_unique
    ((hCont.tendsto.mono_left nhdsWithin_le_nhds).congr' hc)
    (hC.tendsto.mono_left nhdsWithin_le_nhds)
  exact hJ0.trans (i3ActiveSector.lpCont_congr_value 1 hν hd)

/-- The undotted label of the certificate interpreted as a full index vector. -/
noncomputable def i3CertLabel (dot : Bool) : Fin 9 → ℤ :=
  toVec 9 (if dot then SetDCertI3.sdTarget_0.head!.1 else SetDCertI3.sdM3.1)

private theorem i3CertLabel_active (dot : Bool) (i : Fin 6) :
    i3CertLabel dot (i3ActiveEmb i) = i3ActivePowers dot i := by
  cases dot <;> fin_cases i <;> decide +kernel

/-- On the physical line, both certificate values are the LP integral
times its Gamma prefactor. -/
theorem val8_i3CertLabel_eq_lp_of_irr (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hd : Irr (4 - 2 * ε)) :
    val8 (i3CertLabel dot) (i3PhysDim ε) =
      mellinActiveFactor8 (i3CertLabel dot) (i3PhysDim ε) * i3PhysLP dot ε := by
  let n := i3CertLabel dot
  let d := i3PhysDim ε
  have hε₀ : ε ≠ 0 := by rintro rfl; exact hd 4 (by simp)
  have ha (j : Fin 9) : j ∈ Set.range i3ActiveEmb ↔ 0 < n j := by
    cases dot
    · exact i3ActiveEmb_label j
    · exact i3ActiveEmb_label_dotted j
  have h0 : ∀ i, 0 ≤ n i := by cases dot <;> decide +kernel
  have h8 : n 8 = 0 := by cases dot <;> decide +kernel
  have hn (i : Fin 9) : n i ≠ -1 := by have H := h0 i; omega
  have hp (x : Fin 6 → ℝ) (hx : x ∈ posOrthant 6) :
      0 < lpPoly.eval (mellinZeroExtend i3ActiveEmb x) := by
    rw [← i3ActivePoly_eval]
    exact i3ActivePoly_pos x hx
  let l := if dot then SetDCertI3.sdTarget_0.head!.1 else SetDCertI3.sdM3.1
  have hlin : SetDCertFull.face8HasLinearTerms l = true := by cases dot <;> decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 i3ActiveEmb i3ActiveEmb_ne_last
  obtain ⟨J, hMer, hCont, hVal, hFar⟩ :=
    exists_mellinActiveLine_val8 σ n none (by intro i; have := h0 i; omega)
      (by intro i; simp [hn i]) (d := d) h8.le hd i3Slope9 3 (by decide)
      i3ActiveEmb hg ha hp (SetDCertFull.face8_linear_witness l hlin _ ha)
      i3Slope_off_active i3Active_converges
  have hFar' : ∀ᶠ z in atRe, J z =
      lpIntegral (fun x => i3ActivePoly.eval x) (i3AffineNu (i3PhysNu dot ε) z)
        (lineD 3 d z) := by
    filter_upwards [hFar] with z hz
    have he : lineNu (i3Slope9 ∘ i3ActiveEmb) (n ∘ i3ActiveEmb) z =
        i3AffineNu (i3PhysNu dot ε) z := by
      funext i
      simp only [lineNu, Function.comp_apply, i3Slope_on_active, i3AffineNu, i3PhysNu, n,
        i3CertLabel_active]
    rw [hz, he]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
      lpIntegrand, mellinWeightIter, ← i3ActivePoly_eval]
  change val8 n d = mellinActiveFactor8 n d * i3PhysLP dot ε
  rw [hVal, i3Active_endpoint dot hε hε₀ J hMer hCont hFar']
  simp

/-- On the physical line, both certificate values are the LP integral
times its Gamma prefactor. -/
theorem val8_i3CertLabel_eq_lp (dot : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) (him : ε.im ≠ 0) :
    val8 (i3CertLabel dot) (i3PhysDim ε) =
      mellinActiveFactor8 (i3CertLabel dot) (i3PhysDim ε) * i3PhysLP dot ε :=
  val8_i3CertLabel_eq_lp_of_irr dot hε (irr_dim him)

end QED.ThreeLoopD
