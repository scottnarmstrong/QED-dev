/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRadZero
public import QED.FourLoop.SetOneD.ElectronMassOne

/-!
# Group IV(b): the mass insertion that is left after renormalization

* `integral_gauss_inv`: the integral of `exp (-s l²) / l²` over four dimensions is `π² / s`;
* `massRen_le`: `massLoop s` and the counterterm `massOne s` have the same leading term
  `-3 / (4 s)` at small `s`, and their difference is bounded by the weight `radWeight s`;
* `measurable_massRen`: measurability on the positive axis.
-/

public section

open MeasureTheory Set
open QED.TotalProof.Lbl
open QED.FourLoop.QuenchedLoop (massOne)
open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.LoopB

private theorem tail_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (s + t) ^ (-2 : ℝ)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (s + t) ^ (-2 : ℝ) = s⁻¹ := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  have h2 := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hs
  have mp : MeasurePreserving (fun t : ℝ => s + t) volume volume :=
    measurePreserving_add_left volume s
  have me : MeasurableEmbedding fun t : ℝ => s + t :=
    (MeasurableEquiv.addLeft s).measurableEmbedding
  have pre : (fun t : ℝ => s + t) ⁻¹' Ioi s = Ioi 0 := by ext t; simp
  refine ⟨?_, ?_⟩
  · rw [← pre]
    exact (mp.integrableOn_comp_preimage me).2 h1
  · rw [← pre, mp.setIntegral_preimage_emb me (fun t => t ^ (-2 : ℝ)), h2]
    norm_num
    rw [Real.rpow_neg_one]

/-- The integral of the Gaussian over the inverse square. -/
theorem integral_gauss_inv {s : ℝ} (hs : 0 < s) : Integrable (fun l => gaussE s l * (sqE l)⁻¹) ∧
    ∫ l, gaussE s l * (sqE l)⁻¹ = Real.pi ^ 2 * s⁻¹ := by
  have hm : Measurable fun x : ℝ × E4 => gaussE (s + x.1) x.2 :=
    measurable_gaussE.comp (f := fun x : ℝ × E4 => (s + x.1, x.2)) (by fun_prop)
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 < s + t := add_pos hs ht
  have hi : Integrable (fun x : ℝ × E4 => gaussE (s + x.1) x.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact integrable_gaussE (hp t ht)
    · refine ((tail_integral hs).1.const_mul (Real.pi ^ 2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Real.norm_of_nonneg (gaussE_pos _ _).le]
      exact (integral_gaussE (hp t ht)).symm
  have inner : ∀ᵐ l : E4, ∫ t in Ioi (0 : ℝ), gaussE (s + t) l = gaussE s l * (sqE l)⁻¹ := by
    have : ∀ᵐ l : E4, l ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [this] with l hl
    have hq : 0 < sqE l := (pow_pos (norm_pos_iff.2 hl) 2).trans_le (norm_sq_le_sqE l)
    have e (t : ℝ) : gaussE (s + t) l = gaussE s l * Real.exp (-sqE l * t) := by
      rw [gaussE, gaussE, ← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp
  refine ⟨hi.integral_prod_right.congr inner, ?_⟩
  rw [← integral_congr_ae inner,
    ← integral_integral_swap (f := fun (t : ℝ) (l : E4) => gaussE (s + t) l) hi,
    ← (tail_integral hs).2, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => integral_gaussE (hp t ht)

/-- `massLoop` without its leading term. -/
private theorem massLoop_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    |massLoop s + 3 / (4 * s)| ≤ C * s ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C, hC, h⟩ := gauss_pow (γ := 5 / 2) (by norm_num) (by norm_num)
  refine ⟨4 * C, by positivity, fun s hs => ?_⟩
  obtain ⟨i1, e1⟩ := integral_gauss_inv hs
  obtain ⟨i2, b2⟩ := h s hs 0
  simp only [zero_add] at i2 b2
  rw [show (5 / 2 / 2 - 2 : ℝ) = -(3 / 4) by norm_num] at b2
  have i3 : Integrable fun l => gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2) := by
    refine (integrable_gaussE hs).mul_bdd (c := 3)
      (by unfold sqE; fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun l => ?_)
    have h0 := sqE_nonneg l
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have e : massLoop s + 3 / (4 * s) = (4 * Real.pi ^ 2)⁻¹ *
      ∫ l, (3 * (gaussE s l * (sqE l)⁻¹) - gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2)) := by
    rw [integral_sub (i1.const_mul 3) i3, integral_const_mul, e1, massLoop]
    have := Real.pi_ne_zero
    field_simp
    ring
  have pt : ∀ᵐ l : E4, ‖3 * (gaussE s l * (sqE l)⁻¹) -
      gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2)‖ ≤
        4 * (gaussE s l * ‖l‖ ^ (-(5 / 2) : ℝ)) := by
    have : ∀ᵐ l : E4, l ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [this] with l hl
    have hx := norm_pos_iff.2 hl
    have hq2 := norm_sq_le_sqE l
    have hq : 0 < sqE l := (pow_pos hx 2).trans_le hq2
    have g0 := gaussE_pos s l
    have e2 : 3 * (gaussE s l * (sqE l)⁻¹) - gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2) =
        gaussE s l * ((4 * sqE l + 3) / (sqE l * (sqE l + 1) ^ 2)) := by
      field_simp
      ring
    rw [e2, Real.norm_of_nonneg (by positivity), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ g0.le
    have h1 : (4 * sqE l + 3) / (sqE l * (sqE l + 1) ^ 2) ≤ 4 / (sqE l * (sqE l + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hq (by linarith : 0 < sqE l + 1)]
    have h2 : ‖l‖ ^ (5 / 2 : ℝ) ≤ sqE l * (sqE l + 1) := by
      have r1 : ‖l‖ ^ (1 / 2 : ℝ) ≤ 1 + sqE l := by
        rcases le_total ‖l‖ 1 with h | h
        · linarith [Real.rpow_le_one hx.le h (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 2 : ℝ) ≤ 2)
          rw [Real.rpow_two] at this
          linarith
      have r2 : ‖l‖ ^ (5 / 2 : ℝ) = ‖l‖ ^ 2 * ‖l‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hx]; norm_num
      rw [r2, add_comm (sqE l)]
      exact mul_le_mul hq2 r1 (by positivity) hq.le
    refine h1.trans ?_
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have hc : (4 * Real.pi ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 * Real.pi ^ 2)⁻¹)]
  have b := norm_integral_le_of_norm_le (i2.const_mul 4) pt
  rw [integral_const_mul, Real.norm_eq_abs] at b
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans (b.trans ?_)
  linarith

/-- `massLoop` for large `s`. -/
private theorem massLoop_large {s : ℝ} (hs : 0 < s) : |massLoop s| ≤ s ^ (-2 : ℝ) := by
  have h : ‖∫ l, gaussE s l * ((3 * sqE l + 2) / (sqE l + 1) ^ 2)‖ ≤ ∫ l, 3 * gaussE s l := by
    refine norm_integral_le_of_norm_le ((integrable_gaussE hs).const_mul 3)
      (.of_forall fun l => ?_)
    have h0 := sqE_nonneg l
    have g0 := gaussE_pos s l
    rw [Real.norm_of_nonneg (by positivity), mul_comm 3 (gaussE s l)]
    refine mul_le_mul_of_nonneg_left ?_ g0.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [integral_const_mul, integral_gaussE hs, Real.norm_eq_abs] at h
  rw [massLoop, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 * Real.pi ^ 2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have : 0 ≤ s ^ (-2 : ℝ) := by positivity
  have hp := Real.pi_ne_zero
  have e : (4 * Real.pi ^ 2)⁻¹ * (3 * (Real.pi ^ 2 * s ^ (-2 : ℝ))) = 3 / 4 * s ^ (-2 : ℝ) := by
    field_simp
  rw [e]
  linarith

/-- **The remaining mass insertion is bounded by the weight.** -/
theorem massRen_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → |massRen s| ≤ C * radWeight s := by
  obtain ⟨C, hC, h⟩ := massLoop_small
  refine ⟨C + 6, by positivity, fun s hs => ?_⟩
  have hr := massRest_bound hs
  have e : massRen s = massLoop s + massLead s + massRest s := by
    rw [massRen, massRest]; ring
  refine le_radWeight hs (by positivity) (fun h1 => ?_) fun h1 => ?_
  · have m : logMajor (1 / 2) s ≤ s ^ (-(3 / 4) : ℝ) := by
      have : min s s⁻¹ = s := min_eq_left (h1.trans ((one_le_inv₀ hs).2 h1))
      rw [logMajor, this, ← Real.rpow_neg_one, ← Real.rpow_add hs]
      exact Real.rpow_le_rpow_of_exponent_ge hs h1 (by norm_num)
    have one : (1 : ℝ) ≤ s ^ (-(3 / 4) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs h1 (by norm_num)
    have l1 : |massLead s - 3 / (4 * s)| ≤ 1 := by
      have a1 : massLead s - 3 / (4 * s) = -(3 * (1 - Real.exp (-s)) / (4 * s)) := by
        rw [massLead]; ring
      have a2 := Real.add_one_le_exp (-s)
      have a3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [a1, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
        div_le_one (by positivity)]
      linarith
    have e' : massRen s =
        (massLoop s + 3 / (4 * s)) + (massLead s - 3 / (4 * s)) + massRest s := by
      rw [e]; ring
    rw [e']
    refine (abs_add_three _ _ _).trans ?_
    linarith [h s hs]
  · have m : logMajor (1 / 2) s = s ^ (-(3 / 2) : ℝ) := by
      have : min s s⁻¹ = s⁻¹ := min_eq_right ((inv_le_one_of_one_le₀ h1).trans h1)
      rw [logMajor, this, ← Real.rpow_neg_one, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
      norm_num
    have two : s ^ (-2 : ℝ) ≤ s ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    have l1 : |massLead s| ≤ s ^ (-2 : ℝ) := by
      have a1 : s * Real.exp (-s) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos s)]
        linarith [Real.add_one_le_exp s]
      have a2 := Real.exp_pos (-s)
      rw [massLead, abs_of_nonneg (by positivity), Real.rpow_neg hs.le, Real.rpow_two,
        div_le_iff₀ (by positivity)]
      field_simp
      linarith
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [m] at hr
    have : 0 ≤ C * s ^ (-(3 / 2) : ℝ) := by positivity
    linarith [massLoop_large hs]

theorem measurable_massRen : AEStronglyMeasurable massRen (volume.restrict (Ioi 0)) := by
  have h1 : Measurable massLead := by unfold massLead; fun_prop
  refine ((measurable_massLoop.add h1).aestronglyMeasurable.add massRest_measurable).congr
    (.of_forall fun s => ?_)
  simp only [Pi.add_apply, massRen, massRest]
  ring

end QED.FourLoop.LoopB

end
