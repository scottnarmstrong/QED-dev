/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKNormalized
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKPoly
public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCov
import QED.ThreeLoopD.SetDMastersI12RHighSBadKApprox
import QED.ThreeLoopD.SetDMastersI12RHighSBadKJet
import QED.ThreeLoopD.SetDMastersI12RHighSBadOneSidedJet
import QED.ThreeLoopD.SetDMastersI12RHighSBadQregJet

/-!
# Set (d), master I₁₂: regulator Taylor comparison for the scale fibre

A polynomial replacement of the two HPL components yields an analytic
expression with matching derivatives at zero regulator. The comparison
uses the real positive ray, on which the beta representation is valid.
-/

public section

open Set Filter Complex
open scoped Topology

namespace QED.ThreeLoopD

private theorem i12HSBad_K_pos_scale {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < i12HSBadKScale x := by
  unfold i12HSBadKScale
  exact div_pos (i12HSBadKUnit_pos hx) (by positivity [hx.1])

/-- Factor from the quadratic scale change. -/
@[expose] noncomputable def i12HSBadKPref (x : ℝ) (ε : ℂ) : ℂ :=
  (4 : ℂ) ^ (-(2 * ε - 2)) * ((4 * x ^ 2 : ℝ) : ℂ) ^ (-(2 - 3 * ε)) /
    (i12HSBadKScale x : ℂ)

/-- Analytic model for the scale fibre after multiplication by the regulator. -/
@[expose] noncomputable def i12HSBadKModel (n : ℕ) (x : ℝ) (ε : ℂ) : ℂ :=
  i12HSBadKPref x ε *
    (i12HSBadKBaseNormalized ε *
      i12HSBadKBracket ε x (i12HSBadKFPoly n ε x) (i12HSBadKSPoly n ε x) -
      ε * ((x : ℂ) ^ 2) ^ (2 - 3 * ε) * i12HSBadKScalar ε)

private theorem analyticAt_i12HSBad_Gamma_affine {a b : ℂ} (ha : 0 < a.re) :
    AnalyticAt ℂ (fun ε => Gamma (a + b * ε)) 0 := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} :=
    fun z hz => (hasDerivAt_Gamma_of_re_pos hz).differentiableAt.differentiableWithinAt
  have h : AnalyticAt ℂ Gamma a := hd.analyticOnNhd ho a ha
  exact h.comp_of_eq (by fun_prop) (by simp)

private theorem analyticAt_i12HSBadKBaseNormalized :
    AnalyticAt ℂ i12HSBadKBaseNormalized 0 := by
  have ha := analyticAt_i12HSBad_Gamma_affine (a := 1) (b := 2) (by norm_num)
  have hb := analyticAt_i12HSBad_Gamma_affine (a := 1 / 2) (b := 2) (by norm_num)
  have hn : (4 : ℂ) * Gamma (1 / 2 + 2 * 0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Gamma_ne_zero_of_re_pos (by norm_num))
  unfold i12HSBadKBaseNormalized
  have hc : AnalyticAt ℂ (fun _ : ℂ => Gamma (1 / 2)) 0 := analyticAt_const
  have hd : AnalyticAt ℂ (fun _ : ℂ => (4 : ℂ)) 0 := analyticAt_const
  exact (hc.mul ha).div (hd.mul hb) hn

private theorem analyticAt_i12HSBadKScalar : AnalyticAt ℂ i12HSBadKScalar 0 := by
  have ha := analyticAt_i12HSBad_Gamma_affine (a := 1) (b := -1) (by norm_num)
  have hb := analyticAt_i12HSBad_Gamma_affine (a := 1) (b := -2) (by norm_num)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at ha hb
  have hc := i12HSBad_analytic_cpow_exponent (b := 2) (by norm_num)
    (f := fun ε => -2 * ε) (e := 0) (by fun_prop)
  have hd : AnalyticAt ℂ (fun ε : ℂ => 1 - 2 * ε) 0 := by fun_prop
  have hn : (1 - 2 * (0 : ℂ)) * Gamma (1 - 2 * 0) ≠ 0 := by simp [Gamma_one]
  unfold i12HSBadKScalar
  exact (hc.mul (ha.pow 2)).div (hd.mul hb) hn

private theorem analyticAt_i12HSBadKPref (x : ℝ) (hx : x ∈ Ioo 0 1) :
    AnalyticAt ℂ (i12HSBadKPref x) 0 := by
  have ha := i12HSBad_analytic_cpow_exponent (b := 4) (by norm_num)
    (f := fun ε => -(2 * ε - 2)) (e := 0) (by fun_prop)
  have hb := i12HSBad_analytic_cpow_exponent (b := 4 * x ^ 2) (by positivity [hx.1])
    (f := fun ε => -(2 - 3 * ε)) (e := 0) (by fun_prop)
  unfold i12HSBadKPref
  simpa only [ofReal_ofNat, Pi.mul_apply] using
    (ha.mul hb).div_const (c := (i12HSBadKScale x : ℂ))

private theorem analyticAt_i12HSBadKBracket {x : ℝ} (hx : x ∈ Ioo 0 1) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun ε => i12HSBadKBracket ε x (f ε) (g ε)) 0 := by
  have hq := i12HSBad_analytic_cpow_exponent (i12HSBadKUnit_pos hx)
    (f := fun ε => -3 * ε) (e := 0) (by fun_prop)
  dsimp only [i12HSBadKBracket]
  fun_prop (disch := norm_num)

/-- The polynomial model is analytic at the central regulator value. -/
theorem analyticAt_i12HSBadKModel (n : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    AnalyticAt ℂ (i12HSBadKModel n x) 0 := by
  have ha : AnalyticAt ℂ (fun ε => i12HSBadKFPoly n ε x) 0 := by
    unfold i12HSBadKFPoly
    refine Finset.analyticAt_fun_sum _ fun j hj => ?_
    fun_prop
  have hb : AnalyticAt ℂ (fun ε => i12HSBadKSPoly n ε x) 0 := by
    unfold i12HSBadKSPoly
    refine Finset.analyticAt_fun_sum _ fun j hj => ?_
    fun_prop
  have hc := analyticAt_i12HSBadKBracket hx ha hb
  have hd := i12HSBad_analytic_cpow_exponent (b := x ^ 2) (sq_pos_of_pos hx.1)
    (f := fun ε => 2 - 3 * ε) (e := 0) (by fun_prop)
  have he : AnalyticAt ℂ (fun ε : ℂ => ((x : ℂ) ^ 2) ^ (2 - 3 * ε)) 0 := by
    simpa only [ofReal_pow] using hd
  unfold i12HSBadKModel
  exact (analyticAt_i12HSBadKPref x hx).mul
    ((analyticAt_i12HSBadKBaseNormalized.mul hc).sub
      (((analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0).mul he).mul analyticAt_i12HSBadKScalar))

private noncomputable def i12HSBadKModelLin (x : ℝ) (F S : ℂ) (ε : ℂ) : ℂ :=
  i12HSBadKPref x ε * i12HSBadKBaseNormalized ε *
    (i12HSBadKBracket ε x F S - i12HSBadKBracket ε x 0 0)

private theorem analyticAt_i12HSBadKModelLin {x : ℝ} {F S : ℂ} (hx : x ∈ Ioo 0 1) :
    AnalyticAt ℂ (i12HSBadKModelLin x F S) 0 := by
  unfold i12HSBadKModelLin
  exact ((analyticAt_i12HSBadKPref x hx).mul analyticAt_i12HSBadKBaseNormalized).mul
    ((analyticAt_i12HSBadKBracket hx analyticAt_const analyticAt_const).sub
      (analyticAt_i12HSBadKBracket hx analyticAt_const analyticAt_const))

private theorem i12HSBadKModel_error {e : ℂ} (he : ‖e‖ < 1 / 100) (h0 : 0 < e.re)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    e * i12HSBadKParam e (i12HSBadKScale x) - i12HSBadKModel n x e =
      i12HSBadKModelLin x 1 0 e * i12HSBadKFError n e x +
        i12HSBadKModelLin x 0 1 e * i12HSBadKSError n e x := by
  have h1 : e.re < 1 / 2 := by linarith [(le_abs_self e.re).trans (abs_re_le_norm e)]
  rw [(i12HSBadKParam_eq_sigma he hx).2]
  change e * (i12HSBadKPref x e * _) - _ = _
  rw [mul_left_comm e (i12HSBadKPref x e), i12HSBadKSigma_eq_canonical h0 h1 hx]
  unfold i12HSBadKModel i12HSBadKModelLin i12HSBadKBracket i12HSBadKFError i12HSBadKSError
  ring

/-- The regulator-cleared original kernel and the HPL model have identical jets below order n. -/
theorem i12HSBadKParam_cleared_iteratedDeriv (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∀ j < n, iteratedDeriv j (fun ε => ε * i12HSBadKParam ε (i12HSBadKScale x)) 0 =
      iteratedDeriv j (i12HSBadKModel n x) 0 := by
  let f : ℂ → ℂ := fun ε => ε * i12HSBadKParam ε (i12HSBadKScale x)
  let g := i12HSBadKModel n x
  have hf : AnalyticAt ℂ f 0 :=
    (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0).mul (i12HSBadKParam_analytic_and_jet
      (i12HSBad_K_pos_scale hx)).1
  have hg : AnalyticAt ℂ g 0 := analyticAt_i12HSBadKModel n hx
  let T := (1 + x) / 2
  have hT₀ : 0 < T := by dsimp [T]; linarith [hx.1]
  have hT₁ : T < 1 := by dsimp [T]; linarith [hx.2]
  have hxT : x ∈ Ioo 0 T := ⟨hx.1, by dsimp [T]; linarith [hx.2]⟩
  obtain ⟨C, hC, h⟩ := i12HSBadK_hpl_approx n hT₀ hT₁
  let A := i12HSBadKModelLin x 1 0
  let B := i12HSBadKModelLin x 0 1
  have ht : Tendsto (fun e : ℝ => (e : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ofReal_zero] using (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hb (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) :
      ∀ᶠ e : ℝ in 𝓝[>] 0, ‖H (e : ℂ)‖ ≤ ‖H 0‖ + 1 := by
    have hlim := (hH.continuousAt.tendsto.comp ht).norm
    exact (hlim.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ he => le_of_lt he
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] 0,
      ‖(f (e : ℂ) - g (e : ℂ)) - ∑ j ∈ Finset.range n, (e : ℂ) ^ j * 0‖ ≤
        ((‖A 0‖ + 1) * C + (‖B 0‖ + 1) * C * x) * e ^ n := by
    filter_upwards [hb A (analyticAt_i12HSBadKModelLin hx), hb B (analyticAt_i12HSBadKModelLin hx),
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with e hA hB he
    have hCε : ‖(e : ℂ)‖ < 1 / 100 := by
      rw [norm_real, Real.norm_of_nonneg he.1.le]
      exact he.2
    have h0 : 0 < (e : ℂ).re := by simpa only [ofReal_re] using he.1
    obtain ⟨hF, hS⟩ := h e he.1 he.2 x hxT
    simp only [mul_zero, Finset.sum_const_zero, sub_zero, f, g]
    rw [i12HSBadKModel_error hCε h0 hx]
    change ‖A (e : ℂ) * _ + B (e : ℂ) * _‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (‖A 0‖ + 1) * (C * e ^ n) + (‖B 0‖ + 1) * (C * e ^ n * x) := by gcongr
      _ = _ := by ring
  have hdiff := i12HSBad_taylor_of_positive_bound (hf.sub hg) n (fun _ => 0)
    ⟨_, by positivity [hx.1], hevent⟩
  intro j hj
  have h0 := hdiff j hj
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, mul_zero] at h0
  exact sub_eq_zero.mp h0

end QED.ThreeLoopD
