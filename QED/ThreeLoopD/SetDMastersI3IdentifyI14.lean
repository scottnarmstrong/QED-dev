/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI14Beta
public import QED.ThreeLoopD.SetDMastersGamma2
public import QED.DimReg.IrrDim

/-!
# Identification of I₁₄ in the I₃ certificate

The absolute integrals on the active contour are the Beta products
of `QED/ThreeLoopD/SetDMastersI3IdentifyI14Beta.lean`.
Their continued values give the Gamma representation of the I₁₄ master.
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector
  (atRe Irr halfPlane eventually_re_gt eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

namespace QED.ThreeLoopD

open SetDCertFull

private noncomputable def i14RawGamma (C E A B d : ℂ) : ℂ :=
  let D := d / 2
  let N := A + B - D
  let X := C + N - D
  let Y := E + N - D
  let Z := X + Y - N
  (Gamma Z * Gamma (D - Z) * (Gamma D)⁻¹ *
    (Gamma X * Gamma Y * (Gamma (X + Y))⁻¹)) *
    (Gamma N * Gamma (D - A) * (Gamma (N + (D - A)))⁻¹) *
    (Gamma B * Gamma (D - B) * (Gamma (B + (D - B)))⁻¹)

private theorem eventually_i14Active_lp (C E A B d : ℂ) :
    ∀ᶠ l in atRe, let ν := (![C + 10 * l, E + 10 * l, A + 6 * l, B + 6 * l] : Fin 4 → ℂ)
      LPConvergent i14ActivePoly ν (lineD 10 d l) ∧
        lpIntegral i14ActivePoly ν (lineD 10 d l) =
          i14RawGamma (ν 0) (ν 1) (ν 2) (ν 3) (lineD 10 d l) := by
  let R := |C.re| + |E.re| + |A.re| + |B.re| + |d.re|
  filter_upwards [eventually_re_gt (4 * R + 1)] with l hl
  have HC := abs_le.mp (le_rfl : |C.re| ≤ |C.re|)
  have HE := abs_le.mp (le_rfl : |E.re| ≤ |E.re|)
  have HA := abs_le.mp (le_rfl : |A.re| ≤ |A.re|)
  have HB := abs_le.mp (le_rfl : |B.re| ≤ |B.re|)
  have Hd := abs_le.mp (le_rfl : |d.re| ≤ |d.re|)
  have hC := abs_nonneg C.re
  have hE := abs_nonneg E.re
  have hA := abs_nonneg A.re
  have hB := abs_nonneg B.re
  have hd := abs_nonneg d.re
  change 4 * (|C.re| + |E.re| + |A.re| + |B.re| + |d.re|) + 1 < l.re at hl
  have H := i14Active_lp (C + 10 * l) (E + 10 * l) (A + 6 * l) (B + 6 * l)
    (lineD 10 d l)
  have he : (lineD 10 d l / 2).re = d.re / 2 + 10 * l.re := by
    norm_num [lineD, div_ofNat_re, mul_re, add_re]
    ring
  change LPConvergent i14ActivePoly ![C + 10 * l, E + 10 * l, A + 6 * l, B + 6 * l]
      (lineD 10 d l) ∧
    lpIntegral i14ActivePoly ![C + 10 * l, E + 10 * l, A + 6 * l, B + 6 * l]
      (lineD 10 d l) =
        i14RawGamma (C + 10 * l) (E + 10 * l) (A + 6 * l) (B + 6 * l) (lineD 10 d l)
  have h := H (by norm_num [add_re, mul_re]; linarith)
      (by rw [sub_re, he]; norm_num [add_re, mul_re]; linarith)
      (by rw [sub_re, he]; norm_num [add_re, mul_re]; linarith)
      (by simp only [sub_re, he]; norm_num [add_re, mul_re]; linarith)
      (by simp only [sub_re, he, add_re]; norm_num [mul_re]; linarith)
      (by simp only [sub_re, he, add_re]; norm_num [mul_re]; linarith)
      (by simp only [sub_re, he, add_re]; norm_num [mul_re]; linarith)
      (by simp only [sub_re, he, add_re]; norm_num [mul_re]; linarith)
  simpa only [i14RawGamma, div_eq_mul_inv] using h

private def i14W : Fin 4 → ℕ := ![10, 10, 6, 6]

private noncomputable def i14W9 : Fin 9 → ℕ :=
  Function.extend i14ActiveEmb i14W (fun _ => 0)

private theorem i14W_on (i : Fin 4) : i14W9 (i14ActiveEmb i) = i14W i :=
  i14ActiveEmb.injective.extend_apply _ _ _

private theorem i14W_off (j : Fin 9) (hj : j ∉ range i14ActiveEmb) : i14W9 j = 0 :=
  Function.extend_apply' _ _ _ hj

private theorem i14Converges (b : Fin 4 → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (i14W9 (i14ActiveEmb i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend i14ActiveEmb x) ^ (-(s + (10 : ℕ) * l.re)))
      (posOrthant 4) := by
  have hm : Measurable i14ActivePoly := by unfold i14ActivePoly; fun_prop
  filter_upwards [eventually_i14Active_lp (b 0 : ℂ) (b 1 : ℂ) (b 2 : ℂ) (b 3 : ℂ) (2 * (s : ℂ))]
    with l hl
  have h := hl.1
  rw [lpConvergent_iff_re hm i14ActivePoly_pos] at h
  have hν (i : Fin 4) :
      ((![↑(b 0) + 10 * l, ↑(b 1) + 10 * l, ↑(b 2) + 6 * l, ↑(b 3) + 6 * l] :
        Fin 4 → ℂ) i).re = b i + (i14W i : ℝ) * l.re := by
    fin_cases i <;> norm_num [i14W, add_re, mul_re]
  have hd : (lineD 10 (2 * (s : ℂ)) l).re / 2 = s + (10 : ℕ) * l.re := by
    norm_num [lineD, add_re, mul_re]
    ring
  simp only [hν, hd] at h
  simpa only [i14ActivePoly_eq, i14W_on] using h

private noncomputable def i14GammaLine (d l : ℂ) : ℂ :=
  i14RawGamma (1 + 10 * l) (1 + 10 * l) (1 + 6 * l) (1 + 6 * l) (lineD 10 d l)

private theorem i14GammaLine_meromorphic (d : ℂ) : MeromorphicOn (i14GammaLine d) halfPlane := by
  intro l _
  have hG {f : ℂ → ℂ} (hf : AnalyticAt ℂ f l) : MeromorphicAt (fun z => Gamma (f z)) l :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  unfold i14GammaLine i14RawGamma lineD
  dsimp only
  repeat first
    | apply MeromorphicAt.fun_mul
    | apply MeromorphicAt.fun_inv
    | exact hG (by fun_prop)

private theorem i14GammaLine_continuous_of_irr {d : ℂ} (hd : Irr d) :
    ContinuousAt (i14GammaLine d) 0 := by
  have hG {f : ℂ → ℂ} (hf : ContinuousAt f 0) (hn : ∀ k : ℕ, f 0 ≠ -(k : ℂ)) :
      ContinuousAt (fun z => Gamma (f z)) 0 :=
    (differentiableAt_Gamma _ hn).continuousAt.comp hf
  have hI {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      ContinuousAt (fun z => (Gamma (f z))⁻¹) 0 :=
    (TwoLoopSESector.analyticAt_inv_Gamma_comp hf).continuousAt
  unfold i14GammaLine i14RawGamma lineD
  dsimp only
  repeat' apply ContinuousAt.fun_mul
  all_goals first
    | exact hI (by fun_prop)
    | refine hG ?_ ?_
      · fun_prop
      · intro k hk
        first
          | have H := congrArg Complex.re hk
            norm_num [div_ofNat_re, add_re, sub_re, mul_re, neg_re] at H
            linarith [Nat.cast_nonneg (α := ℝ) k]
          | exact hd.no_pole (-1 / 2) 2 hk | exact hd.no_pole (-1) 3 hk
          | exact hd.no_pole (-3 / 2) 4 hk | exact hd.no_pole 2 (-4) hk
          | exact hd.no_pole (1 / 2) (-1) hk

private theorem i14GammaLine_continuous {d : ℂ} (hd : d.im ≠ 0) :
    ContinuousAt (i14GammaLine d) 0 := i14GammaLine_continuous_of_irr (irr_of_im_ne hd)

private theorem i14GammaLine_eventually_eq (d : ℂ) :
    ∀ᶠ l in atRe, i14GammaLine d l =
      lpIntegral i14ActivePoly
        (lineNu (i14W9 ∘ i14ActiveEmb) (toVec 9 SetDCertI3.sdM14.1 ∘ i14ActiveEmb) l)
        (lineD 10 d l) := by
  filter_upwards [eventually_i14Active_lp 1 1 1 1 d] with l hl
  have he : lineNu (i14W9 ∘ i14ActiveEmb) (toVec 9 SetDCertI3.sdM14.1 ∘ i14ActiveEmb) l =
      ![1 + 10 * l, 1 + 10 * l, 1 + 6 * l, 1 + 6 * l] := by
    funext i
    fin_cases i <;> norm_num [lineNu, Function.comp_apply, i14W_on, i14W, i14Label_active]
  rw [he]
  exact hl.2.symm

/-- At irrational dimensions the I₁₄ certificate label gives LR96's bubble times vacuum. -/
theorem val8_sdM14_eq_bubble_vacuum_of_irr {d : ℂ} (hd : Irr d) :
    val8 (toVec 9 SetDCertI3.sdM14.1) d = masslessBubble d * vacuumTwoMass (2 - d / 2) d := by
  let n := toVec 9 SetDCertI3.sdM14.1
  have h0 : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hnon (i : Fin 9) : n i ≠ -1 := by have H := h0 i; omega
  have hp (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) :
      0 < lpPoly.eval (mellinZeroExtend i14ActiveEmb x) := by
    rw [i14ActivePoly_eq]
    exact i14ActivePoly_pos x hx
  have hlin : face8HasLinearTerms SetDCertI3.sdM14.1 = true := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 i14ActiveEmb i14ActiveEmb_ne_last
  obtain ⟨J, hMer, hCont, hVal, hFar⟩ :=
    exists_mellinActiveLine_val8 σ n none (by intro i; have := h0 i; omega)
      (by intro i; simp [hnon i]) h8.le hd i14W9 10 (by decide)
      i14ActiveEmb hg i14ActiveEmb_label hp
      (face8_linear_witness _ hlin _ i14ActiveEmb_label) i14W_off i14Converges
  have hEq : J =ᶠ[atRe] i14GammaLine d := by
    filter_upwards [hFar, i14GammaLine_eventually_eq d] with l h1 h2
    rw [h2, h1]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
      lpIntegrand, mellinWeightIter, i14ActivePoly_eq, n]
  have hJ := tendsto_nhds_unique
    ((hCont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hMer (i14GammaLine_meromorphic d) hEq zero_mem_halfPlane))
    ((i14GammaLine_continuous_of_irr hd).tendsto.mono_left nhdsWithin_le_nhds)
  have he : ∑ i : Fin 9, (n i : ℂ) = 4 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 4 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  change val8 n d = _
  rw [hVal, hJ, mellinActiveFactor8, he]
  simp only [Option.toList_none, List.length_nil, pow_zero, one_mul, hmax, Int.cast_one,
    Gamma_one, inv_one, Finset.prod_const_one, mul_one, i14GammaLine, lineD, mul_zero, add_zero]
  unfold i14RawGamma masslessBubble vacuumTwoMass
  dsimp only
  have h1 : Gamma (d / 2) ≠ 0 := hd.Gamma_ne_zero (1 / 2) 0 (by norm_num) (by push_cast; ring)
  have h2 : Gamma (2 * d - 4) ≠ 0 := hd.Gamma_ne_zero 2 (-4) two_ne_zero (by push_cast; ring)
  have h3 : Gamma (d - 2) ≠ 0 := hd.Gamma_ne_zero 1 (-2) one_ne_zero (by push_cast; ring)
  have h4 : 1 + 1 - d / 2 + (d / 2 - 1) = (1 : ℂ) := by ring
  have h5 : 1 + (d / 2 - 1) = d / 2 := by ring
  rw [h4, h5, Gamma_one]
  ring_nf at h1 h2 h3 ⊢
  field_simp [h1, h2, h3]

/-- At nonreal dimensions the I₁₄ certificate label gives LR96's bubble times vacuum. -/
theorem val8_sdM14_eq_bubble_vacuum {d : ℂ} (hd : d.im ≠ 0) :
    val8 (toVec 9 SetDCertI3.sdM14.1) d = masslessBubble d * vacuumTwoMass (2 - d / 2) d :=
  val8_sdM14_eq_bubble_vacuum_of_irr (irr_of_im_ne hd)

/-- The normalized continued value agrees with LR96's I₁₄. -/
theorem setDMasterI14_eq_val8Normalized_of_irr {ε : ℂ}
    (hd : Irr (4 - 2 * ε)) : setDMasterI14 ε = setDVal8Normalized SetDCertI3.sdM14.1 ε := by
  unfold setDMasterI14 setDVal8Normalized lr96I14 lr96C
  rw [val8_sdM14_eq_bubble_vacuum_of_irr hd, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

/-- The normalized continued value agrees with LR96's I₁₄. -/
theorem setDMasterI14_eq_val8Normalized_of_nonreal {ε : ℂ}
    (him : ε.im ≠ 0) : setDMasterI14 ε = setDVal8Normalized SetDCertI3.sdM14.1 ε :=
  setDMasterI14_eq_val8Normalized_of_irr (irr_dim him)

end QED.ThreeLoopD
