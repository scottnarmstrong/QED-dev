/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalShared
public import QED.ThreeLoopE.SetEF3cI17Beta
public import QED.ThreeLoopE.SetEMastersI17Def
import QED.ThreeLoopE.SetEF3cI17Line
import QED.ThreeLoopE.SetEF3cI17Sector

/-!
# The master I₁₇ as an f3c certificate value

`f3cI17Active` is the Lee–Pomeransky polynomial of the lines `D₃, D₆, D₇, D₈` of Laporta and
Remiddi. Its integral is a product of Gamma functions (`f3cI17Integral`), and at unit powers, with
the prefactor `Γ(d/2) / Γ(2d - 4)`, this product is `G(1, 1) G(1, 2 - d/2) φ(3 - d, 1, d)`, the
closed form that defines `setEMasterI17`. The direction in which the Gamma form is continued is
fixed here; the value in any other direction is the same by `F3cIsUnitValue.eq_d8UnitVal`.
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.ThreeLoopD QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe halfPlane eventually_re_gt Irr)

namespace QED.ThreeLoopE

private def i17Shift : Fin 4 → ℕ := ![4, 3, 3, 3]

private theorem f3cI17Poly_eval (x : Fin 4 → ℝ) : f3cI17Active x = f3cI17Poly.eval x := by
  simp only [f3cI17Poly, NPoly.eval, mono, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Fin.prod_univ_succ]
  norm_num [f3cI17Active]
  ring

private theorem eventually_i17Integral (E B C A d : ℂ) :
    ∀ᶠ l in atRe,
      LPConvergent f3cI17Active ![E + 4 * l, B + 3 * l, C + 3 * l, A + 3 * l] (lineD 4 d l) ∧
        lpIntegral f3cI17Active ![E + 4 * l, B + 3 * l, C + 3 * l, A + 3 * l] (lineD 4 d l) =
          f3cI17Product (E + 4 * l) (B + 3 * l) (C + 3 * l) (A + 3 * l) (lineD 4 d l / 2) := by
  filter_upwards [eventually_re_gt
    (8 * (|E.re| + |C.re| + |B.re| + |A.re| + |d.re|) + 1)] with l hl
  have hd : (lineD 4 d l).re = d.re + 8 * l.re := by
    norm_num [lineD, mul_re, add_re]
  have H := f3cI17Integral (E + 4 * l) (B + 3 * l) (C + 3 * l) (A + 3 * l) (lineD 4 d l / 2)
  rw [show 2 * (lineD 4 d l / 2) = lineD 4 d l by ring] at H
  refine H ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [add_re, sub_re, div_ofNat_re, hd] <;>
    norm_num [mul_re, sub_re, add_re, div_ofNat_re, hd] <;>
    linarith [(abs_le.mp (le_rfl : |E.re| ≤ |E.re|)),
      (abs_le.mp (le_rfl : |C.re| ≤ |C.re|)),
      (abs_le.mp (le_rfl : |B.re| ≤ |B.re|)),
      (abs_le.mp (le_rfl : |A.re| ≤ |A.re|)),
      (abs_le.mp (le_rfl : |d.re| ≤ |d.re|))]

private theorem i17Converges (b : Fin 4 → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (i17Shift i : ℝ) * l.re - 1)) *
        f3cI17Active x ^ (-(s + (4 : ℕ) * l.re))) (posOrthant 4) := by
  have hm : Measurable f3cI17Active := by unfold f3cI17Active; fun_prop
  filter_upwards [eventually_i17Integral (b 0 : ℂ) (b 1 : ℂ)
    (b 2 : ℂ) (b 3 : ℂ) (2 * (s : ℂ))] with l hl
  have h := hl.1
  rw [lpConvergent_iff_re hm f3cI17Active_pos] at h
  have hν (i : Fin 4) :
      ((![↑(b 0) + 4 * l, ↑(b 1) + 3 * l, ↑(b 2) + 3 * l, ↑(b 3) + 3 * l] :
        Fin 4 → ℂ) i).re = b i + (i17Shift i : ℝ) * l.re := by
    fin_cases i <;> norm_num [i17Shift, add_re, mul_re]
  have hd : (lineD 4 (2 * (s : ℂ)) l).re / 2 = s + (4 : ℕ) * l.re := by
    norm_num [lineD, add_re, mul_re]
    ring
  simpa only [hν, hd] using h

private noncomputable def i17GammaLine (d l : ℂ) : ℂ :=
  f3cI17Product (1 + 4 * l) (1 + 3 * l) (1 + 3 * l) (1 + 3 * l) (lineD 4 d l / 2)

private theorem i17GammaLine_meromorphic (d : ℂ) : MeromorphicOn (i17GammaLine d) halfPlane := by
  intro l _
  have g {f : ℂ → ℂ} (hf : AnalyticAt ℂ f l) : MeromorphicAt (fun z => Gamma (f z)) l :=
    (Meromorphic.Gamma _).comp_analyticAt hf
  unfold i17GammaLine f3cI17Product lineD
  dsimp only
  simp only [div_eq_mul_inv]
  repeat first
    | apply MeromorphicAt.fun_mul
    | apply MeromorphicAt.fun_inv
    | exact g (by fun_prop)

private theorem i17GammaLine_continuous_of_irr {d : ℂ} (hd : Irr d) :
    ContinuousAt (i17GammaLine d) 0 := by
  have g {f : ℂ → ℂ} (hf : ContinuousAt f 0) (hn : ∀ k : ℕ, f 0 ≠ -(k : ℂ)) :
      ContinuousAt (fun z => Gamma (f z)) 0 :=
    (differentiableAt_Gamma _ hn).continuousAt.comp hf
  have hI {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      ContinuousAt (fun z => (Gamma (f z))⁻¹) 0 :=
    (TwoLoopSESector.analyticAt_inv_Gamma_comp hf).continuousAt
  unfold i17GammaLine f3cI17Product lineD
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
      | exact hd.no_pole (-3 / 2) 4 hk | exact hd.no_pole 3 (-7) hk | exact hd.no_pole (-1) 3 hk
      | exact hd.no_pole (-1 / 2) 2 hk | exact hd.no_pole (1 / 2) (-1) hk

private theorem i17GammaLine_continuous {d : ℂ} (hd : d.im ≠ 0) :
    ContinuousAt (i17GammaLine d) 0 := i17GammaLine_continuous_of_irr (irr_of_im_ne hd)

private theorem i17GammaLine_isLineValue_of_irr {d : ℂ} (hd : Irr d) :
    IsLPLineValue f3cI17Active i17Shift 4 (fun _ => 1) d (i17GammaLine d 0) := by
  refine ⟨i17GammaLine d, i17GammaLine_meromorphic d, i17GammaLine_continuous_of_irr hd, rfl, ?_⟩
  filter_upwards [eventually_i17Integral 1 1 1 1 d] with l hl
  have he : lineNu i17Shift (fun _ => 1) l =
      ![1 + 4 * l, 1 + 3 * l, 1 + 3 * l, 1 + 3 * l] := by
    funext i
    fin_cases i <;> norm_num [lineNu, i17Shift]
  rw [he]
  exact hl.2.symm

private theorem i17GammaLine_isLineValue {d : ℂ} (hd : d.im ≠ 0) :
    IsLPLineValue f3cI17Active i17Shift 4 (fun _ => 1) d (i17GammaLine d 0) :=
  i17GammaLine_isLineValue_of_irr (irr_of_im_ne hd)

/-- At unit powers the Beta product is the chain of one-loop closed forms. -/
theorem f3cI17Product_unit_of_irr {d : ℂ} (hd : Irr d) :
    Gamma (d / 2) / Gamma (2 * d - 4) * f3cI17Product 1 1 1 1 (d / 2) =
      masslessBubbleCoeff 1 1 d * masslessBubbleCoeff 1 (2 - d / 2) d *
        OneLoopSchwinger.phi (3 - d) 1 d := by
  have h₁ : Gamma (d / 2) ≠ 0 := hd.Gamma_ne_zero (1 / 2) 0 (by norm_num) (by push_cast; ring)
  have h₂ : Gamma (2 - d / 2) ≠ 0 := hd.Gamma_ne_zero (-1 / 2) 2 (by norm_num) (by push_cast; ring)
  have h₃ : Gamma (d - 2) ≠ 0 := hd.Gamma_ne_zero 1 (-2) one_ne_zero (by push_cast; ring)
  simp only [f3cI17Product, masslessBubbleCoeff, OneLoopSchwinger.phi, Gamma_one, inv_one, mul_one,
    one_mul, div_one]
  rw [show 1 + (1 + 1 - d / 2 + 1 - d / 2) - d / 2 = 3 - d + 1 - d / 2 by ring,
    show 2 * (d / 2) - 2 * (1 + 1 - d / 2 + 1 - d / 2) - 1 = d - 2 * (3 - d) - 1 by ring,
    show d / 2 - (1 + 1 - d / 2 + 1 - d / 2) = d - 1 - (2 - d / 2) by ring,
    show 1 + 1 - d / 2 + 1 - d / 2 = 1 + (2 - d / 2) - d / 2 by ring,
    show d / 2 - (2 - d / 2) = d - 2 by ring, show d - (3 - d) - 1 = 2 * d - 4 by ring,
    show (1 + 1 - d / 2 : ℂ) = 2 - d / 2 by ring, show d - 1 - 1 = d - 2 by ring]
  field_simp

theorem f3cI17Product_unit {d : ℂ} (hd : d.im ≠ 0) :
    Gamma (d / 2) / Gamma (2 * d - 4) * f3cI17Product 1 1 1 1 (d / 2) =
      masslessBubbleCoeff 1 1 d * masslessBubbleCoeff 1 (2 - d / 2) d *
        OneLoopSchwinger.phi (3 - d) 1 d := f3cI17Product_unit_of_irr (irr_of_im_ne hd)

/-- **I₁₇, the Lee–Pomeransky value.** A unit value of f3c with the polynomial of I₁₇ is, in the
normalization of the masters, `setEMasterI17`. -/
theorem F3cIsUnitValue.eq_setEMasterI17_of_irr {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ}
    {ε : ℂ}
    (hv : F3cIsUnitValue f3cI17Active I n ε) (hε : |ε.re| < 1 / 2) (hd : Irr (4 - 2 * ε)) :
    f3cNormalized I n ε = setEMasterI17 ε := by
  have hb (T : Finset (Fin 4)) (ps : List (Fin 4 × Fin 4)) (hp : ps ∈ (f3cI17Sector.tree T).paths)
      (k : Fin 4) := f3cI17Sector_bounds hp k
  have H : i17GammaLine (4 - 2 * ε) 0 = f3cI17Sector.lpCont 5 (fun _ _ => 1) d8UnitDim ε :=
    IsLPLineValue.eq_lpCont f3cI17Sector f3cI17Poly_eval f3cI17Active_pos (d := d8UnitDim) (z := ε)
      (i17GammaLine_isLineValue_of_irr hd) i17Converges 5 (by simp)
      (f3cUnit_reGt _ (fun T ps hp k => ⟨(hb T ps hp k).1, (hb T ps hp k).2.1⟩) hε)
      (d8Unit_regular_of_irr _ (fun T ps hp k => (hb T ps hp k).2.2) hd)
  rw [hv.eq_d8UnitVal_of_irr f3cI17Sector f3cI17Poly_eval f3cI17Active_pos hb hε hd, d8UnitVal,
    ← H]
  have hz : i17GammaLine (4 - 2 * ε) 0 = f3cI17Product 1 1 1 1 ((4 - 2 * ε) / 2) := by
    simp [i17GammaLine, lineD]
  rw [hz]
  change Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - (4 : ℕ)) * _ / _ = _
  push_cast
  rw [f3cI17Product_unit_of_irr hd]
  unfold setEMasterI17 lr96I17 lr96C
  rw [lr96LoopFactor_four_sub, mul_pow]
  exact (mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))).symm

theorem F3cIsUnitValue.eq_setEMasterI17 {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ} {ε : ℂ}
    (hv : F3cIsUnitValue f3cI17Active I n ε) (hε : |ε.re| < 1 / 2) (him : ε.im ≠ 0) :
    f3cNormalized I n ε = setEMasterI17 ε := hv.eq_setEMasterI17_of_irr hε (irr_dim him)

/-- **I₁₇** is the f3c value at its label, at irrational dimensions near four. -/
theorem setEMasterI17_eq_f3cNormalized_of_irr {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) → F3cIsUnitValue f3cI17Active I f3cLRI17 ε →
      setEMasterI17 ε = f3cNormalized I f3cLRI17 ε := by
  filter_upwards [nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hd hv
  exact (hv.eq_setEMasterI17_of_irr ((abs_re_le_norm ε).trans_lt
    (by simpa only [Metric.mem_ball, dist_zero_right] using hε)) hd).symm

/-- **I₁₇** is the f3c value at its label. -/
theorem setEMasterI17_eq_f3cNormalized {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (h : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsUnitValue f3cI17Active I f3cLRI17 ε) :
    setEMasterI17 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI17 := by
  exact h.mp (eventually_nonreal_of_irr setEMasterI17_eq_f3cNormalized_of_irr)

end QED.ThreeLoopE
