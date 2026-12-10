/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeAnalytic
public import QED.Integration.ChengWuFubini
import QED.TwoLoop.UnitLCloseSubst

/-!
# The ladder's hierarchical change of variables

The inner weights are normalized as in
\`QED/TwoLoop/UnitLGraphReduceChengWu.lean\`. The two outer changes
of variables use the same outer photon fraction as
\`QED/TwoLoop/UnitLCloseSubst.lean\`, followed by the positive radial
rescaling \(u=bx/Y²\).
-/

public section

open MeasureTheory Set

namespace QED.DimReg.LadderBridge

open QED.Integration.ChengWu
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitLLink

/-- Move a density homogeneous of degree \(-4\) into the normalized radial variables. -/
@[expose] noncomputable def ladderToRadial (f : (Fin 4 → ℝ) → ℂ) (Y x u : ℝ) : ℂ :=
  let b := Y ^ 2 * u / x
  let c := Y * (1 - Y)
  let r := x * (1 - Y) / Y
  if r < u then (↑(Y ^ 2 / x * (b / x ^ 2)) : ℂ) *
    f ![b - c, Y, b * (1 - x) / x, 1 - Y] else 0

private theorem integral_ladderOuterChange {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    ∫ w in Ioi (0 : ℝ), f w =
      ∫ x in Ioo (0 : ℝ) 1, (a / x ^ 2) • f (a * (1 - x) / x) := by
  rw [← image_subst ha, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => hasDerivWithinAt_subst hx) (injOn_subst ha)]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [abs_subst_deriv hx ha]

private theorem integrable_ladderOuterChange {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    IntegrableOn f (Ioi 0) ↔ IntegrableOn (fun x => (a / x ^ 2) • f (a * (1 - x) / x))
      (Ioo 0 1) := by
  rw [← image_subst ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x hx => hasDerivWithinAt_subst hx) (injOn_subst ha)]
  exact integrableOn_congr_fun (fun x hx => by rw [abs_subst_deriv hx ha]) measurableSet_Ioo

private theorem integral_ladderOuterSwap {f : ℝ → ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : Measurable (Function.uncurry f))
    (hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) :
    ∫ A in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), f A w =
      ∫ x in Ioo (0 : ℝ) 1, ∫ A in Ioi (0 : ℝ),
        ((A + c) / x ^ 2) • f A ((A + c) * (1 - x) / x) := by
  let g : ℝ × ℝ → ℂ := fun p =>
    ((p.1 + c) / p.2 ^ 2) • f p.1 ((p.1 + c) * (1 - p.2) / p.2)
  have hg : Measurable g := by
    have hg₁ : Measurable (fun p : ℝ × ℝ => (p.1 + c) * (1 - p.2) / p.2) := by fun_prop
    have hg₂ : Measurable (fun p : ℝ × ℝ => (p.1 + c) / p.2 ^ 2) := by fun_prop
    exact hg₂.smul (hF.comp (measurable_fst.prodMk hg₁))
  have hgI : Integrable g ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hf.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with A hA hA0
      have hA' : 0 < A + c := add_pos hA0 hc
      exact (integrable_ladderOuterChange hA' (f A)).mp hA
    · refine hf.integral_norm_prod_left.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with A hA
      have ha : 0 < A + c := add_pos hA hc
      change ∫ w in Ioi (0 : ℝ), ‖f A w‖ = ∫ x in Ioo (0 : ℝ) 1, ‖g (A, x)‖
      rw [integral_Ioi_eq_subst ha (fun w => ‖f A w‖)]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx0 := hx.1
      simp only [g, norm_smul, Real.norm_eq_abs ((A + c) / x ^ 2), abs_of_pos (by positivity :
        0 < (A + c) / x ^ 2)]
      ring
  calc
    _ = ∫ A in Ioi (0 : ℝ), ∫ x in Ioo (0 : ℝ) 1, g (A, x) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun A hA =>
        integral_ladderOuterChange (add_pos hA hc) _
    _ = _ := integral_integral_swap hgI

private theorem integral_ladderRadialScale {Y x : ℝ} (hY : Y ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (f : (Fin 4 → ℝ) → ℂ) :
    ∫ A in Ioi (0 : ℝ), ((A + Y * (1 - Y)) / x ^ 2) •
      f ![A, Y, (A + Y * (1 - Y)) * (1 - x) / x, 1 - Y] =
      ∫ u in Ioi (0 : ℝ), ladderToRadial f Y x u := by
  let h := Y ^ 2 / x
  let c := Y * (1 - Y)
  let r := x * (1 - Y) / Y
  let g (A : ℝ) := ((A + c) / x ^ 2) • f ![A, Y, (A + c) * (1 - x) / x, 1 - Y]
  have hy : 0 < Y := hY.1
  have hx0 : 0 < x := hx.1
  have hY1 : 0 < 1 - Y := sub_pos.mpr hY.2
  have hh : 0 < h := by unfold h; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrc : h * r = c := by unfold h r c; field_simp
  have himage : (fun u : ℝ => h * u - c) '' Ioi r = Ioi 0 := by
    ext A
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact sub_pos.mpr (hrc ▸ (mul_lt_mul_of_pos_left hu hh))
    · intro hA
      refine ⟨(A + c) / h, ?_, ?_⟩
      · exact (lt_div_iff₀ hh).mpr (by rw [mul_comm, hrc]; exact lt_add_of_pos_left _ hA)
      · field_simp
        ring
  have hder : ∀ u ∈ Ioi r, HasDerivWithinAt (fun v : ℝ => h * v - c) h (Ioi r) u := by
    intro u _
    simpa only [mul_one, id_eq] using (((hasDerivAt_id u).const_mul h).sub_const c).hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => h * v - c) (Ioi r) := by
    intro a _ b _ hab
    exact mul_left_cancel₀ hh.ne' (sub_left_injective hab)
  change ∫ A in Ioi (0 : ℝ), g A = _
  conv_lhs =>
    rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  have hs : Ioi r ∩ Ioi (0 : ℝ) = Ioi r := inter_eq_left.mpr (Ioi_subset_Ioi hr.le)
  conv_lhs =>
    rw [← hs, ← Measure.restrict_restrict measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  by_cases hu : r < u
  · have hm : u ∈ Ioi r := hu
    have ht : x * (1 - Y) / Y < u := hu
    rw [indicator_of_mem hm, ladderToRadial, ite_eq_left ht]
    simp only [g, abs_of_pos hh, sub_add_cancel, Complex.real_smul]
    have hb : h * u = Y ^ 2 * u / x := by unfold h; ring
    rw [hb, Complex.ofReal_mul, mul_assoc]
  · have hm : u ∉ Ioi r := hu
    have ht : ¬x * (1 - Y) / Y < u := hu
    rw [indicator_of_notMem hm, ladderToRadial, ite_eq_right ht]

/-- The projective integral equals the hierarchical integral in the ladder variables. -/
theorem integral_ladderToRadial (f : (Fin 4 → ℝ) → ℂ) (hm : Measurable f)
    (hhom : ∀ z : Fin 4 → ℝ, (∀ i, 0 < z i) → ∀ t : ℝ, 0 < t →
      f (t • z) = (t ^ 4)⁻¹ • f z)
    (hf : IntegrableOn (fun x => f (simplexPoint x)) (simplexSet 3))
    (hg : Integrable (fun p : ℝ × ℝ × ℝ => ladderToRadial f p.1 p.2.1 p.2.2)
      ladderRadialMeasure) :
    ∫ x in simplexSet 3, f (simplexPoint x) =
      ∫ p, ladderToRadial f p.1 p.2.1 p.2.2 ∂ladderRadialMeasure := by
  let g := fun w : Fin 3 → ℝ => f (Fin.snoc w (1 - w 1))
  have hgI := (integrableOn_simplex_chengWu_iff (1 : Fin 3) f hhom).mp hf
  have hsplit := (measurePreserving_splitOne.symm.integrableOn_comp_preimage
    splitOne.symm.measurableEmbedding).mpr hgI
  rw [preimage_splitOne_symm, IntegrableOn, ← Measure.prod_restrict,
    ← Measure.prod_restrict] at hsplit
  rw [integral_simplex_chengWu (1 : Fin 3) f hhom, integral_chengWuSet_one hgI]
  rw [ladderRadialMeasure] at hg ⊢
  rw [integral_prod _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hsplit.prod_right_ae, hg.prod_right_ae, ae_restrict_mem measurableSet_Ioo]
    with Y hleft hright hY
  have hY0 := hY.1
  have hY1 := sub_pos.mpr hY.2
  have hc : 0 < Y * (1 - Y) := mul_pos hY0 hY1
  let q := fun A w : ℝ => f ![A, Y, w, 1 - Y]
  have hq : Measurable (Function.uncurry q) := by
    apply hm.comp
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_const
    · exact measurable_snd
    · exact measurable_const
  have hvec (A w : ℝ) :
      Fin.snoc ![A, Y, w] (1 - ![A, Y, w] 1) = ![A, Y, w, 1 - Y] := by
    funext i
    fin_cases i <;> rfl
  have hleft' : Integrable (Function.uncurry q) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi 0))) := by
    change Integrable (fun p : ℝ × ℝ => f ![p.1, Y, p.2, 1 - Y]) _
    simpa only [Function.comp_apply, splitOne_symm_apply, hvec] using hleft
  rw [integral_prod _ hright]
  simp_rw [hvec]
  change ∫ A in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), q A w = _
  rw [integral_ladderOuterSwap hc hq hleft']
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => integral_ladderRadialScale hY hx f

end QED.DimReg.LadderBridge
