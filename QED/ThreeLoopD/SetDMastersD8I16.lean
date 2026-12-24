/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersD8I16Beta
public import QED.ThreeLoopD.SetDMastersGamma2
public import QED.DimReg.IrrDim
import QED.DimReg.BetaPrimeNested

/-!
# Identification of the I₁₆ master

The affine shifts of the four indices make the Beta integrals absolutely
convergent far along the contour. Their product continues to zero shift,
where it is the product of the tadpole, massless bubble and on-shell factor
in `QED/ThreeLoopD/SetDMastersGamma2.lean`.
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector
  (atRe Irr halfPlane eventually_re_gt eventuallyEq_nhdsNE_of_atRe zero_mem_halfPlane)

namespace QED.ThreeLoopD

open SetDCertFull

private def d8I16Shift : Fin 4 → ℕ := ![11, 6, 8, 8]

private noncomputable def d8I16Shift9 : Fin 9 → ℕ :=
  Function.extend d8I16Emb d8I16Shift (fun _ => 0)

private theorem d8I16Shift_on (i : Fin 4) : d8I16Shift9 (d8I16Emb i) = d8I16Shift i :=
  d8I16Emb.injective.extend_apply _ _ _

private theorem d8I16Shift_off (j : Fin 9) (hj : j ∉ range d8I16Emb) : d8I16Shift9 j = 0 :=
  Function.extend_apply' _ _ _ hj

private theorem eventually_d8I16Integral (E C B A d : ℂ) :
    ∀ᶠ l in atRe,
      LPConvergent d8I16Poly ![E + 11 * l, C + 6 * l, B + 8 * l, A + 8 * l] (lineD 10 d l) ∧
        lpIntegral d8I16Poly ![E + 11 * l, C + 6 * l, B + 8 * l, A + 8 * l] (lineD 10 d l) =
          d8I16BetaProduct (E + 11 * l) (C + 6 * l) (B + 8 * l) (A + 8 * l) (lineD 10 d l / 2) := by
  filter_upwards [eventually_re_gt
    (8 * (|E.re| + |C.re| + |B.re| + |A.re| + |d.re|) + 1)] with l hl
  have hd : (lineD 10 d l).re = d.re + 20 * l.re := by
    norm_num [lineD, mul_re, add_re]
  have H := d8I16Integral (E + 11 * l) (C + 6 * l) (B + 8 * l) (A + 8 * l)
    (lineD 10 d l / 2)
  rw [show 2 * (lineD 10 d l / 2) = lineD 10 d l by ring] at H
  refine H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [add_re, sub_re, div_ofNat_re, hd] <;>
    norm_num [mul_re, sub_re, add_re, div_ofNat_re, hd] <;>
    linarith [(abs_le.mp (le_rfl : |E.re| ≤ |E.re|)),
      (abs_le.mp (le_rfl : |C.re| ≤ |C.re|)),
      (abs_le.mp (le_rfl : |B.re| ≤ |B.re|)),
      (abs_le.mp (le_rfl : |A.re| ≤ |A.re|)),
      (abs_le.mp (le_rfl : |d.re| ≤ |d.re|))]

private theorem d8I16Converges (b : Fin 4 → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (d8I16Shift9 (d8I16Emb i) : ℝ) * l.re - 1)) *
        lpPoly.eval (mellinZeroExtend d8I16Emb x) ^ (-(s + (10 : ℕ) * l.re)))
      (posOrthant 4) := by
  have hm : Measurable d8I16Poly := by unfold d8I16Poly; fun_prop
  filter_upwards [eventually_d8I16Integral (b 0 : ℂ) (b 1 : ℂ)
    (b 2 : ℂ) (b 3 : ℂ) (2 * (s : ℂ))] with l hl
  have h := hl.1
  rw [lpConvergent_iff_re hm d8I16Poly_pos] at h
  have hν (i : Fin 4) :
      ((![↑(b 0) + 11 * l, ↑(b 1) + 6 * l, ↑(b 2) + 8 * l, ↑(b 3) + 8 * l] :
        Fin 4 → ℂ) i).re = b i + (d8I16Shift i : ℝ) * l.re := by
    fin_cases i <;> norm_num [d8I16Shift, add_re, mul_re]
  have hd : (lineD 10 (2 * (s : ℂ)) l).re / 2 = s + (10 : ℕ) * l.re := by
    norm_num [lineD, add_re, mul_re]
    ring
  simp only [hν, hd] at h
  simpa only [d8I16Poly_eq, d8I16Shift_on] using h

private noncomputable def d8I16GammaLine (d l : ℂ) : ℂ :=
  d8I16BetaProduct (1 + 11 * l) (1 + 6 * l) (1 + 8 * l) (1 + 8 * l) (lineD 10 d l / 2)

private theorem d8I16GammaLine_meromorphic (d : ℂ) :
    MeromorphicOn (d8I16GammaLine d) halfPlane := by
  intro l _
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f l) : MeromorphicAt (fun z => Gamma (f z)) l :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  unfold d8I16GammaLine d8I16BetaProduct lineD
  dsimp only
  simp only [div_eq_mul_inv]
  repeat first
    | apply MeromorphicAt.fun_mul
    | apply MeromorphicAt.fun_inv
    | exact g (by fun_prop)

private theorem d8I16GammaLine_continuous_of_irr {d : ℂ} (hd : Irr d) :
    ContinuousAt (d8I16GammaLine d) 0 := by
  have g {f : ℂ → ℂ} (hf : ContinuousAt f 0) (hn : ∀ k : ℕ, f 0 ≠ -(k : ℂ)) :
      ContinuousAt (fun z => Gamma (f z)) 0 :=
    (differentiableAt_Gamma _ hn).continuousAt.comp hf
  have hI {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      ContinuousAt (fun z => (Gamma (f z))⁻¹) 0 :=
    (TwoLoopSESector.analyticAt_inv_Gamma_comp hf).continuousAt
  unfold d8I16GammaLine d8I16BetaProduct lineD
  dsimp only
  simp only [div_eq_mul_inv]
  repeat' apply ContinuousAt.fun_mul
  all_goals first
    | exact hI (by fun_prop)
    | refine g (by fun_prop) ?_
      intro k hk
      first
      | have H := congrArg Complex.re hk
        norm_num [div_ofNat_re, add_re, sub_re, mul_re, neg_re] at H
        linarith [Nat.cast_nonneg (α := ℝ) k]
      | exact hd.no_pole (-1 / 2) 1 hk | exact hd.no_pole 2 (-4) hk | exact hd.no_pole (-1) 3 hk
      | exact hd.no_pole 2 (-5) hk | exact hd.no_pole (-1 / 2) 2 hk
      | exact hd.no_pole (1 / 2) (-1) hk

private theorem d8I16GammaLine_continuous {d : ℂ} (hd : d.im ≠ 0) :
    ContinuousAt (d8I16GammaLine d) 0 := d8I16GammaLine_continuous_of_irr (irr_of_im_ne hd)

private theorem d8I16GammaLine_eventually_eq (d : ℂ) :
    ∀ᶠ l in atRe, d8I16GammaLine d l =
      lpIntegral d8I16Poly
        (lineNu (d8I16Shift9 ∘ d8I16Emb) (toVec 9 sdM16.1 ∘ d8I16Emb) l)
        (lineD 10 d l) := by
  filter_upwards [eventually_d8I16Integral 1 1 1 1 d] with l hl
  have he : lineNu (d8I16Shift9 ∘ d8I16Emb) (toVec 9 sdM16.1 ∘ d8I16Emb) l =
      ![1 + 11 * l, 1 + 6 * l, 1 + 8 * l, 1 + 8 * l] := by
    funext i
    fin_cases i <;>
      norm_num [lineNu, Function.comp_apply, d8I16Shift_on, d8I16Shift, d8I16Label_active]
  rw [he]
  exact hl.2.symm

private theorem d8I16GammaLine_zero_of_irr {d : ℂ} (hd : Irr d) :
    Gamma (d / 2) / Gamma (2 * d - 4) * d8I16GammaLine d 0 =
      tadpole 1 1 d * masslessBubble d * OneLoopSchwinger.phi (2 - d / 2) 1 d := by
  have hd₁ : Gamma (d / 2) ≠ 0 := hd.Gamma_ne_zero (1 / 2) 0 (by norm_num) (by push_cast; ring)
  have hd₂ : Gamma (2 * d - 4) ≠ 0 := hd.Gamma_ne_zero 2 (-4) two_ne_zero (by push_cast; ring)
  simp only [d8I16GammaLine, d8I16BetaProduct, lineD, mul_zero, add_zero, tadpole,
    ofReal_one, one_cpow, Gamma_one, div_one, mul_one, one_mul, masslessBubble,
    OneLoopSchwinger.phi, inv_one]
  ring_nf at hd₁ hd₂ ⊢
  field_simp [hd₁, hd₂]
  ring_nf
  linear_combination
    (Gamma (1 + d * (-1 / 2)) * Gamma (3 - d) * Gamma (-5 + d * 2) *
      Gamma (2 + d * (-1 / 2)) * Gamma (-1 + d * (1 / 2)) ^ 2 *
      (Gamma (-3 + d * (3 / 2)))⁻¹ * (Gamma (-2 + d))⁻¹) * (mul_inv_cancel₀ hd₁)

private theorem d8I16GammaLine_zero {d : ℂ} (hd : d.im ≠ 0) :
    Gamma (d / 2) / Gamma (2 * d - 4) * d8I16GammaLine d 0 =
      tadpole 1 1 d * masslessBubble d * OneLoopSchwinger.phi (2 - d / 2) 1 d :=
  d8I16GammaLine_zero_of_irr (irr_of_im_ne hd)

/-- At the I₁₆ label, the continued value is a tadpole times the massless-bubble
coefficient and the remaining on-shell one-loop integral. -/
theorem val8_sdM16_eq_tadpole_bubble_of_irr {d : ℂ} (hd : Irr d) :
    val8 (toVec 9 sdM16.1) d =
      tadpole 1 1 d * masslessBubble d * OneLoopSchwinger.phi (2 - d / 2) 1 d := by
  let n := toVec 9 sdM16.1
  have h0 : ∀ i, 0 ≤ n i := by decide +kernel
  have h8 : n 8 = 0 := by decide +kernel
  have hnon (i : Fin 9) : n i ≠ -1 := by have H := h0 i; omega
  have hp (x : Fin 4 → ℝ) (hx : x ∈ posOrthant 4) :
      0 < lpPoly.eval (mellinZeroExtend d8I16Emb x) := by
    rw [d8I16Poly_eq]
    exact d8I16Poly_pos x hx
  have hlin : face8HasLinearTerms sdM16.1 = true := by decide +kernel
  obtain ⟨K, σ, hg⟩ := exists_equiv_mellinActiveEmb8 d8I16Emb d8I16Emb_ne_last
  obtain ⟨J, hMer, hCont, hVal, hFar⟩ :=
    exists_mellinActiveLine_val8 σ n none (by intro i; have := h0 i; omega)
      (by intro i; simp [hnon i]) h8.le hd d8I16Shift9 10 (by decide)
      d8I16Emb hg d8I16Emb_label hp
      (face8_linear_witness _ hlin _ d8I16Emb_label) d8I16Shift_off d8I16Converges
  have hEq : J =ᶠ[atRe] d8I16GammaLine d := by
    filter_upwards [hFar, d8I16GammaLine_eventually_eq d] with l h1 h2
    rw [h2, h1]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
      lpIntegrand, mellinWeightIter, d8I16Poly_eq, n]
  have hJ := tendsto_nhds_unique
    ((hCont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_nhdsNE_of_atRe hMer (d8I16GammaLine_meromorphic d) hEq zero_mem_halfPlane))
    ((d8I16GammaLine_continuous_of_irr hd).tendsto.mono_left nhdsWithin_le_nhds)
  have he : ∑ i : Fin 9, (n i : ℂ) = 4 := by
    exact_mod_cast (show ∑ i : Fin 9, n i = 4 by decide +kernel)
  have hmax : ∀ i : Fin 9, max 1 (n i) = 1 := by decide +kernel
  change val8 n d = _
  rw [hVal, hJ, mellinActiveFactor8, he]
  simp only [Option.toList_none, List.length_nil, pow_zero, one_mul, hmax, Int.cast_one,
    Gamma_one, inv_one, Finset.prod_const_one, mul_one]
  exact d8I16GammaLine_zero_of_irr hd

theorem val8_sdM16_eq_tadpole_bubble {d : ℂ} (hd : d.im ≠ 0) :
    val8 (toVec 9 sdM16.1) d =
      tadpole 1 1 d * masslessBubble d * OneLoopSchwinger.phi (2 - d / 2) 1 d :=
  val8_sdM16_eq_tadpole_bubble_of_irr (irr_of_im_ne hd)

/-- The normalized continued value agrees with LR96's I₁₆ near zero at irrational dimensions. -/
theorem setDMasterI16_eq_val8Normalized_of_irr :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
      setDMasterI16 ε = setDVal8Normalized SetDCertFull.sdM16.1 ε := by
  refine Eventually.of_forall fun ε hd => ?_
  unfold setDMasterI16 setDVal8Normalized lr96I16 lr96C
  rw [val8_sdM16_eq_tadpole_bubble_of_irr hd, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

/-- The normalized continued value agrees with LR96's I₁₆ near zero at nonreal dimensions. -/
theorem setDMasterI16_eq_val8Normalized_of_nonreal :
    ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      setDMasterI16 ε = setDVal8Normalized SetDCertFull.sdM16.1 ε :=
  eventually_nonreal_of_irr setDMasterI16_eq_val8Normalized_of_irr

end QED.ThreeLoopD
