/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceTail
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Set (d), master I₁₂: two half-line primitives for the fixed-scale face

After rescaling the ratio variable \(r\), the \(s\) fibre is the difference
of a shifted power and its product with \(s^{-ε}\). Both terms have elementary
primitives on \(s>1\).
-/

public section

open Set Filter Topology MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSFaceTailPower_bound {ε : ℂ} (h1 : ε.re < 1) {y s : ℝ}
    (hy : 0 < y) (hs : 1 < s) :
    ‖((s + y : ℝ) : ℂ) ^ (ε - 2)‖ ≤ s ^ (ε.re - 2) := by
  have hp := zero_lt_one.trans hs
  rw [norm_cpow_eq_rpow_re_of_pos (add_pos hp hy), sub_re, re_ofNat]
  exact Real.rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)

private theorem i12HSFaceTailPower_first {ε : ℂ} (h1 : ε.re < 1) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => ((s + y : ℝ) : ℂ) ^ (ε - 2)) (Ioi 1) ∧
    (∫ s in Ioi (1 : ℝ), ((s + y : ℝ) : ℂ) ^ (ε - 2)) =
      (((1 + y : ℝ) : ℂ) ^ (ε - 1)) / (1 - ε) := by
  have hP : IntegrableOn (fun s : ℝ => s ^ (ε.re - 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hm : Measurable (fun s : ℝ => ((s + y : ℝ) : ℂ) ^ (ε - 2)) := by fun_prop
  have hi := hP.mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs => i12HSFaceTailPower_bound h1 hy hs)
  have hn : ε - 1 ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    simp at H
    linarith
  let F : ℝ → ℂ := fun s => (((s + y : ℝ) : ℂ) ^ (ε - 1)) / (ε - 1)
  have hd : ∀ s ∈ Ici (1 : ℝ),
      HasDerivAt F (((s + y : ℝ) : ℂ) ^ (ε - 2)) s := by
    intro s hs
    have hs' : 1 ≤ s := hs
    have hne : s + y ≠ 0 := by linarith
    have df : HasDerivAt (fun t : ℝ => t + y) 1 s := by
      simpa only [id_eq] using (hasDerivAt_id s).add_const y
    have h := (hasDerivAt_ofReal_cpow_const (r := ε - 1) hne hn).scomp s df
    refine (h.div_const (ε - 1)).congr_deriv ?_
    rw [one_smul, mul_div_cancel_left₀ _ hn, show ε - 1 - 1 = ε - 2 by ring]
  have hL : Tendsto F atTop (𝓝 0) := by
    have hM : Tendsto (fun s : ℝ => s + y) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hC : Tendsto (fun s : ℝ => (s : ℂ) ^ (ε - 1)) atTop (𝓝 0) :=
      by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ε.re)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
        congr 1
        ring
    simpa only [F, Function.comp_apply, zero_div] using (hC.comp hM).div_const (ε - 1)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hL
  refine ⟨hi, he.trans ?_⟩
  dsimp [F]
  rw [zero_sub, ← div_neg, show -(ε - 1) = 1 - ε by ring]

private theorem i12HSFaceTailPower_second {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => ((s + y : ℝ) : ℂ) ^ (ε - 2) * (s : ℂ) ^ (-ε))
      (Ioi 1) ∧
    (∫ s in Ioi (1 : ℝ), ((s + y : ℝ) : ℂ) ^ (ε - 2) * (s : ℂ) ^ (-ε)) =
      (1 - ((1 + y : ℝ) : ℂ) ^ (ε - 1)) / ((1 - ε) * (y : ℂ)) := by
  let g : ℝ → ℂ := fun s => ((s + y : ℝ) : ℂ) ^ (ε - 2) * (s : ℂ) ^ (-ε)
  have hP : IntegrableOn (fun s : ℝ => s ^ (ε.re - 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hi : IntegrableOn g (Ioi 1) := by
    refine hP.mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro s hs
    have hs' : 1 < s := hs
    have hp := zero_lt_one.trans hs'
    dsimp [g]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp, neg_re]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hs'.le (by linarith))).trans
      (i12HSFaceTailPower_bound h1 hy hs')
  have hn : ε - 1 ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    simp at H
    linarith
  have hD : (1 - ε) * (y : ℂ) ≠ 0 :=
    mul_ne_zero (by simpa only [neg_sub] using neg_ne_zero.mpr hn)
      (ofReal_ne_zero.mpr hy.ne')
  let F : ℝ → ℂ := fun s => ((1 + y * s⁻¹ : ℝ) : ℂ) ^ (ε - 1) / ((1 - ε) * (y : ℂ))
  have hd : ∀ s ∈ Ici (1 : ℝ), HasDerivAt F (g s) s := by
    intro s hs
    have hs' : 1 ≤ s := hs
    have hp := zero_lt_one.trans_le hs'
    have hQ : 0 < 1 + y * s⁻¹ := by positivity
    have hSy : 0 < s + y := add_pos hp hy
    have d := ((hasDerivAt_inv hp.ne').const_mul y).const_add 1
    have hh := (hasDerivAt_ofReal_cpow_const (r := ε - 1) hQ.ne' hn).scomp s d
    refine (hh.div_const ((1 - ε) * (y : ℂ))).congr_deriv ?_
    simp only [Complex.real_smul, ofReal_mul, ofReal_neg, ofReal_inv, ofReal_pow, g,
      show ε - 1 - 1 = ε - 2 by ring]
    have hR : 1 + y * s⁻¹ = (s + y) / s := by field_simp [hp.ne']
    rw [hR, div_eq_mul_inv (s + y) s, DimReg.cpow_ofReal_mul hSy.le (inv_nonneg.mpr hp.le),
      DimReg.ofReal_inv_cpow hp]
    have hsC := ofReal_ne_zero.mpr hp.ne'
    have he : (s : ℂ) ^ (-(ε - 2)) * ((s : ℂ) ^ 2)⁻¹ = (s : ℂ) ^ (-ε) := by
      rw [← cpow_two, ← cpow_neg, ← cpow_add _ _ hsC]
      congr 1
      ring
    calc
      _ = ((s + y : ℝ) : ℂ) ^ (ε - 2) *
          ((s : ℂ) ^ (-(ε - 2)) * ((s : ℂ) ^ 2)⁻¹) := by
        have hdc : -(y : ℂ) * (ε - 1) = (1 - ε) * (y : ℂ) := by ring
        calc
          _ = (-(y : ℂ) * (ε - 1)) * ((1 - ε) * (y : ℂ))⁻¹ *
              (((s + y : ℝ) : ℂ) ^ (ε - 2) *
                ((s : ℂ) ^ (-(ε - 2)) * ((s : ℂ) ^ 2)⁻¹)) := by ring
          _ = _ := by rw [hdc, mul_inv_cancel₀ hD, one_mul]
      _ = _ := by rw [he]
  have hL : Tendsto F atTop (𝓝 (1 / ((1 - ε) * (y : ℂ)))) := by
    have hb : Tendsto (fun s : ℝ => 1 + y * s⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul y).const_add 1
    have hC := (continuousAt_ofReal_cpow_const (1 : ℝ) (ε - 1) (Or.inr one_ne_zero)).tendsto
    have h := (hC.comp hb).div_const ((1 - ε) * (y : ℂ))
    simpa only [F, Function.comp_apply, ofReal_one, one_cpow] using h
  refine ⟨hi, (integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hL).trans ?_⟩
  simp only [F, inv_one, mul_one]
  rw [sub_div]

/-- Evaluation of the full half-line fibre after transporting the ratio variable. -/
theorem integral_i12HSFaceTailPower {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => ((s + y : ℝ) : ℂ) ^ (ε - 2) *
      ((1 - (s : ℂ) ^ (-ε)) / ε)) (Ioi 1) ∧
    (∫ s in Ioi (1 : ℝ), ((s + y : ℝ) : ℂ) ^ (ε - 2) *
      ((1 - (s : ℂ) ^ (-ε)) / ε)) =
      ((((1 + y : ℝ) : ℂ) ^ (ε - 1)) -
        (1 - ((1 + y : ℝ) : ℂ) ^ (ε - 1)) / (y : ℂ)) / ((1 - ε) * ε) := by
  obtain ⟨iA, vA⟩ := i12HSFaceTailPower_first h1 hy
  obtain ⟨iB, vB⟩ := i12HSFaceTailPower_second h0 h1 hy
  have he (s : ℝ) : ((s + y : ℝ) : ℂ) ^ (ε - 2) * ((1 - (s : ℂ) ^ (-ε)) / ε) =
      ((((s + y : ℝ) : ℂ) ^ (ε - 2)) - (((s + y : ℝ) : ℂ) ^ (ε - 2)) * (s : ℂ) ^ (-ε)) / ε := by
    ring
  simp_rw [he]
  refine ⟨(iA.sub iB).div_const _, ?_⟩
  rw [integral_div, integral_sub iA iB, vA, vB]
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
  ring

end QED.ThreeLoopD
