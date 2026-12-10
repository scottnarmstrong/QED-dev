/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleValues

/-!
# Set (e), master I₄: the integrated scale derivative

The derivative from `QED/ThreeLoopE/SetEMastersI4P2ScaleCorrection.lean`
contains just linear combinations of logarithms. A final integration by
parts lowers its double affine pole.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

abbrev i4ScaleOneForm : List (ℝ × I4ScaleLogLetter) := [(1, .one)]

private theorem i4_scale_lin_one (s : ℝ) : i4ScaleLin i4ScaleOneForm s = 1 := by
  simp [i4ScaleOneForm, i4ScaleLin, i4ScaleLogLetterFun]

private theorem i4_scale_one_form_valid : ∀ t ∈ i4ScaleOneForm, i4ScaleLogLetterValid t.2 := by
  intro t ht
  obtain rfl := List.mem_singleton.1 ht
  trivial

/-- Apply the partial fractions formula to two evaluated single-factor moments. -/
noncomputable def i4ScalePairApply (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (a * f a - b * f b) / (a - b)

private theorem i4_scale_lin_integrable {u : List (ℝ × I4ScaleLogLetter)}
    (hu : ∀ t ∈ u, i4ScaleLogLetterValid t.2) : IntegrableOn (i4ScaleLin u) (Ioo 0 1) := by
  have h : (1 / 2 : ℝ) < 1 := by norm_num
  have hi := (i4_scale_lin_prod_value h (by norm_num) u i4ScaleOneForm hu
    i4_scale_one_form_valid).1
  let X (s : ℝ) := 1 - (1 / 2) * s
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi
  have hX : ContinuousOn X (uIcc 0 1) := by unfold X; fun_prop
  have hh := hi.continuousOn_mul hX
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
  refine hh.congr_fun ?_ measurableSet_Ioo
  intro s hs
  dsimp only
  rw [i4_scale_lin_one, mul_one]
  exact mul_div_cancel₀ _ (i4_scale_affine_pos h (Ioo_subset_Icc_self hs)).ne'

/-- The linear form multiplying the derivative of the photon log complement. -/
noncomputable def i4ScaleDerivForm (z p : ℝ) : List (ℝ × I4ScaleLogLetter) :=
  i4ScaleCorrForm z p ++ (i4ScaleLForm z p).map (fun t => (-2 * i4ScaleWidth z p * t.1, t.2))

private theorem i4_scale_deriv_form_eq (z p s : ℝ) :
    i4ScaleLin (i4ScaleDerivForm z p) s =
      i4ScaleWidth z p * i4P2ScaleB z p s - i4ScaleJ z p -
        4 * i4ScaleWidth z p * i4P2ScaleL z p s := by
  simp only [i4ScaleDerivForm, i4ScaleLin, List.map_append, List.sum_append, List.map_map]
  change i4ScaleLin (i4ScaleCorrForm z p) s + _ = _
  rw [i4ScaleLin_CorrForm]
  have h := i4ScaleLin_LForm z p s
  simp only [i4ScaleLForm, i4ScaleLSlope, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, i4ScaleLogLetterFun, Function.comp_apply, i4ScaleLin] at h ⊢
  linear_combination (-2 * i4ScaleWidth z p) * h

private theorem i4_scale_deriv_form_valid {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ∀ x ∈ i4ScaleDerivForm z p, i4ScaleLogLetterValid x.2 := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact i4ScaleCorrForm_valid hz hp x h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact i4ScaleLForm_valid hz hp t ht

private theorem i4_scale_integral_lin_affine {u : List (ℝ × I4ScaleLogLetter)}
    (hu : ∀ t ∈ u, i4ScaleLogLetterValid t.2) {a : ℝ} (ha : a < 1) (h0 : a ≠ 0) :
    (∫ s in Ioo (0 : ℝ) 1, i4ScaleLin u s / (1 - a * s)) =
      i4ScaleLinProdValue a u i4ScaleOneForm := by
  have h := (i4_scale_lin_prod_value ha h0 u i4ScaleOneForm hu i4_scale_one_form_valid).2
  simpa only [i4_scale_lin_one, mul_one] using h

private theorem i4_scale_integral_lin_pair {u : List (ℝ × I4ScaleLogLetter)}
    (hu : ∀ t ∈ u, i4ScaleLogLetterValid t.2) {a b : ℝ} (ha : a < 1) (hb : b < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hne : a ≠ b) :
    (∫ s in Ioo (0 : ℝ) 1, i4ScaleLin u s / ((1 - a * s) * (1 - b * s))) =
      i4ScalePairApply (fun a => i4ScaleLinProdValue a u i4ScaleOneForm) a b := by
  rw [i4_scale_integral_pair ha hb hne (i4_scale_lin_integrable hu),
    i4_scale_integral_lin_affine hu ha ha0, i4_scale_integral_lin_affine hu hb hb0]
  rfl

private theorem i4_scale_L_div_sq {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := 1 - z * (1 - z) / p
    let L := i4P2ScaleL z p
    (∫ s in Ioo (0 : ℝ) 1, p * (L s / (1 - p * s) ^ 2)) =
      L 1 / (1 - p) + z * i4ScalePairValue p z +
        (1 - z) * i4ScalePairValue p (1 - z) - d * i4ScalePairValue p d := by
  dsimp only
  let L := i4P2ScaleL z p
  let d := 1 - z * (1 - z) / p
  let X (s : ℝ) := 1 - p * s
  let Z (a s : ℝ) := 1 - a * s
  let J (a s : ℝ) := 1 / (X s * Z a s)
  let F (s : ℝ) := p * (L s / X s ^ 2)
  let D (s : ℝ) := -z * J z s - (1 - z) * J (1 - z) s + d * J d s
  have hc : 1 - z < 1 := sub_lt_self 1 hz.1
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hcL : ContinuousOn L (Icc 0 1) :=
    ((i4_continuousOn_scale_log hz.2).add (i4_continuousOn_scale_log hc)).sub
      (i4_continuousOn_scale_log hd)
  have hcF : ContinuousOn F (Icc 0 1) :=
    (hcL.div (by fun_prop)
      (fun s hs => pow_ne_zero 2 (i4_scale_affine_pos hp.2 hs).ne')).const_mul p
  have hcJ (a : ℝ) (ha : a < 1) : ContinuousOn (J a) (Icc 0 1) :=
    i4_continuousOn_scale_pair hp.2 ha
  have hcD : ContinuousOn D (Icc 0 1) :=
    (((hcJ z hz.2).const_mul (-z)).sub ((hcJ (1 - z) hc).const_mul (1 - z))).add
      ((hcJ d hd).const_mul d)
  have hder (s : ℝ) (hs : s ∈ Icc 0 1) :
      HasDerivAt (fun s => L s / X s) (D s + F s) s := by
    have hX : HasDerivAt X (-p) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_sub 1
    have hL₁ := i4_hasDerivAt_scale_log (i4_scale_affine_pos hz.2 hs)
    have hL₂ := i4_hasDerivAt_scale_log (i4_scale_affine_pos hc hs)
    have hL₃ := i4_hasDerivAt_scale_log (i4_scale_affine_pos hd hs)
    have hL := (hL₁.add hL₂).sub hL₃
    have h := hL.div hX (i4_scale_affine_pos hp.2 hs).ne'
    refine h.congr_deriv ?_
    change ((-z / Z z s + -(1 - z) / Z (1 - z) s - -d / Z d s) * X s -
      L s * -p) / X s ^ 2 = D s + F s
    unfold D F J
    simp only [div_eq_mul_inv, mul_inv, neg_mul]
    have hX' : X s * (X s)⁻¹ = 1 := mul_inv_cancel₀ (i4_scale_affine_pos hp.2 hs).ne'
    ring_nf
    linear_combination hX' * ((X s)⁻¹ *
      (-(z * (Z z s)⁻¹) - (1 - z) * (Z (1 - z) s)⁻¹ + d * (Z d s)⁻¹))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s (Ioo_subset_Icc_self hs))
    ((hcD.add hcF).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  have hiD := (hcD.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hiF := (hcF.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_add hiD hiF] at h
  have hi (a : ℝ) (ha : a < 1) : IntegrableOn (J a) (Ioo 0 1) :=
    ((hcJ a ha).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h₁ := (hi z hz.2).const_mul (-z)
  have h₂ := (hi (1 - z) hc).const_mul (1 - z)
  have h₃ := (hi d hd).const_mul d
  have hD : (∫ s in Ioo (0 : ℝ) 1, D s) =
      -z * i4ScalePairValue p z - (1 - z) * i4ScalePairValue p (1 - z) +
        d * i4ScalePairValue p d := by
    have e : (∫ s in Ioo (0 : ℝ) 1, D s) =
        ((∫ s in Ioo (0 : ℝ) 1, (-z) * J z s) - ∫ s in Ioo (0 : ℝ) 1, (1 - z) * J (1 - z) s) +
          ∫ s in Ioo (0 : ℝ) 1, d * J d s :=
      (integral_add (h₁.sub h₂) h₃).trans
        (congrArg (· + (∫ s in Ioo (0 : ℝ) 1, d * J d s)) (integral_sub h₁ h₂))
    rw [e, integral_const_mul, integral_const_mul, integral_const_mul]
    unfold J X Z
    rw [i4_scale_pair_value hp.2 hz.2, i4_scale_pair_value hp.2 hc, i4_scale_pair_value hp.2 hd]
  rw [hD] at h
  have h0 : L 0 = 0 := by simp [L, i4P2ScaleL]
  have h1 : X 1 = 1 - p := by simp [X]
  change _ + (∫ s in Ioo (0 : ℝ) 1, F s) = L 1 / X 1 - L 0 / X 0 at h
  rw [h0, h1, zero_div, sub_zero] at h
  change (∫ s in Ioo (0 : ℝ) 1, F s) = _
  linarith only [h]

/-- The definite value of the derivative term in the quadratic scale integral. -/
noncomputable def i4P2ScaleDerivValue (z p : ℝ) : ℝ :=
  let d := 1 - z * (1 - z) / p
  let w := i4ScaleWidth z p
  let L := i4ScaleLForm z p
  let G := i4ScaleDerivForm z p
  let LA := fun a => i4ScaleLinProdValue a L i4ScaleOneForm
  let GA := fun a => i4ScaleLinProdValue a G i4ScaleOneForm
  3 * w * (i4ScaleLinProdZeroValue i4ScaleOneForm (i4ScaleLSlope z p) + p * LA p) -
    2 * w * (i4P2ScaleL z p 1 / (1 - p) + z * i4ScalePairValue p z +
      (1 - z) * i4ScalePairValue p (1 - z) - d * i4ScalePairValue p d) +
    w * d * i4ScalePairApply LA p d -
    z * i4ScalePairApply GA p z - (1 - z) * i4ScalePairApply GA p (1 - z) +
    d * i4ScalePairApply GA p d

private theorem i4_scale_inv_pole_split {s p : ℝ} (hs : s ≠ 0) (hx : 1 - p * s ≠ 0) :
    1 / s / (1 - p * s) = 1 / s + p / (1 - p * s) := by
  let X := 1 - p * s
  change 1 / s / X = 1 / s + p / X
  have hX : X ≠ 0 := hx
  have h : X + p * s = 1 := by unfold X; ring
  field_simp
  linear_combination -h

theorem i4P2_scale_deriv_value {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hzp : p ≠ z) (hcp : p ≠ 1 - z)
    (hne : p ≠ 1 - z * (1 - z) / p) (hd0 : 1 - z * (1 - z) / p ≠ 0) :
    (∫ s in Ioo (0 : ℝ) 1, i4P2ScaleCorrectionDeriv z p s / (1 - p * s)) =
      i4P2ScaleDerivValue z p := by
  let w := i4ScaleWidth z p
  let d := 1 - z * (1 - z) / p
  let X (s : ℝ) := 1 - p * s
  let Y (a s : ℝ) := 1 - a * s
  let L (s : ℝ) := i4P2ScaleL z p s
  let G (s : ℝ) := i4ScaleLin (i4ScaleDerivForm z p) s
  let U₀ (s : ℝ) := L s / s
  let U₁ (s : ℝ) := p * (L s / X s)
  let V (s : ℝ) := p * (L s / X s ^ 2)
  let W (s : ℝ) := L s / (X s * Y d s)
  let P (a s : ℝ) := G s / (X s * Y a s)
  let f₁ (s : ℝ) := 3 * w * (U₀ + U₁) s
  let f₂ (s : ℝ) := 2 * w * V s
  let f₃ (s : ℝ) := (w * d) * W s
  let f₄ (s : ℝ) := z * P z s
  let f₅ (s : ℝ) := (1 - z) * P (1 - z) s
  let f₆ (s : ℝ) := d * P d s
  have hc : 1 - z < 1 := sub_lt_self 1 hz.1
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hcL : ContinuousOn L (Icc 0 1) :=
    ((i4_continuousOn_scale_log hz.2).add (i4_continuousOn_scale_log hc)).sub
      (i4_continuousOn_scale_log hd)
  have hL : IntegrableOn L (Ioo 0 1) :=
    (hcL.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hG : IntegrableOn G (Ioo 0 1) := i4_scale_lin_integrable (i4_scale_deriv_form_valid hz hp)
  have hP (a : ℝ) (ha : a < 1) : IntegrableOn (P a) (Ioo 0 1) := by
    simpa only [P, X, Y, div_div] using
      i4_scale_integrableOn_div ha (i4_scale_integrableOn_div hp.2 hG)
  obtain ⟨hU₀, eU₀⟩ := i4_scale_lin_prod_zero_value i4ScaleOneForm (i4ScaleLSlope z p)
    i4_scale_one_form_valid (i4ScaleLSlope_valid hz hp)
  simp_rw [i4_scale_lin_one, one_mul, i4ScaleAffineLin_LForm] at hU₀ eU₀
  have hU₁ : IntegrableOn U₁ (Ioo 0 1) :=
    (i4_scale_integrableOn_div hp.2 hL).const_mul p
  have hV : IntegrableOn V (Ioo 0 1) := by
    have h := (i4_scale_integrableOn_div hp.2 (i4_scale_integrableOn_div hp.2 hL)).const_mul p
    refine IntegrableOn.congr_fun h ?_ measurableSet_Ioo
    intro s _
    unfold V X
    dsimp only
    rw [div_div, pow_two]
  have hW : IntegrableOn W (Ioo 0 1) := by
    simpa only [W, X, Y, div_div] using
      i4_scale_integrableOn_div hd (i4_scale_integrableOn_div hp.2 hL)
  have h₁ : IntegrableOn f₁ (Ioo 0 1) :=
    (hU₀.add hU₁).const_mul _
  have h₂ : IntegrableOn f₂ (Ioo 0 1) := hV.const_mul _
  have h₃ : IntegrableOn f₃ (Ioo 0 1) := hW.const_mul _
  have h₄ : IntegrableOn f₄ (Ioo 0 1) := (hP z hz.2).const_mul _
  have h₅ : IntegrableOn f₅ (Ioo 0 1) := (hP (1 - z) hc).const_mul _
  have h₆ : IntegrableOn f₆ (Ioo 0 1) := (hP d hd).const_mul _
  let f := f₁ - f₂ + f₃ - f₄ - f₅ + f₆
  have ef : (∫ s in Ioo (0 : ℝ) 1, i4P2ScaleCorrectionDeriv z p s / (1 - p * s)) =
      ∫ s in Ioo (0 : ℝ) 1, f s := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    unfold f
    simp only [Pi.add_apply, Pi.sub_apply, f₁, f₂, f₃, f₄, f₅, f₆, U₀, U₁, V, W, P]
    rw [show G s = w * i4P2ScaleB z p s - i4ScaleJ z p - 4 * w * L s from
      i4_scale_deriv_form_eq z p s]
    change (w * L s * (3 / s - 2 * p / X s + d / Y d s) +
        (w * i4P2ScaleB z p s - i4ScaleJ z p - 4 * w * L s) *
          (-z / Y z s - (1 - z) / Y (1 - z) s + d / Y d s)) / X s = _
    have hX : X s ≠ 0 := (i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)).ne'
    have hpf : 1 / s / X s = 1 / s + p / X s := i4_scale_inv_pole_split hs.1.ne' hX
    simp only [div_eq_mul_inv, mul_inv, pow_two] at hpf ⊢
    linear_combination 3 * w * L s * hpf
  rw [ef]
  have add {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1) volume)
      (hh : IntegrableOn h (Ioo 0 1) volume) :
      (∫ s in Ioo (0 : ℝ) 1, (g + h) s) =
        (∫ s in Ioo (0 : ℝ) 1, g s) + ∫ s in Ioo (0 : ℝ) 1, h s := integral_add hg hh
  have sub {g h : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1) volume)
      (hh : IntegrableOn h (Ioo 0 1) volume) :
      (∫ s in Ioo (0 : ℝ) 1, (g - h) s) =
        (∫ s in Ioo (0 : ℝ) 1, g s) - ∫ s in Ioo (0 : ℝ) 1, h s := integral_sub hg hh
  unfold f
  rw [add ((((h₁.sub h₂).add h₃).sub h₄).sub h₅) h₆,
    sub (((h₁.sub h₂).add h₃).sub h₄) h₅,
    sub ((h₁.sub h₂).add h₃) h₄, add (h₁.sub h₂) h₃, sub h₁ h₂]
  unfold f₁ f₂ f₃ f₄ f₅ f₆
  simp only [integral_const_mul]
  rw [add hU₀ hU₁, show (∫ s in Ioo (0 : ℝ) 1, U₀ s) = _ from eU₀]
  unfold U₁ V W P X Y
  rw [integral_const_mul]
  have vL : L = i4ScaleLin (i4ScaleLForm z p) := funext fun s => (i4ScaleLin_LForm z p s).symm
  rw [show (∫ s in Ioo (0 : ℝ) 1, p * (L s / (1 - p * s) ^ 2)) = _ from
    i4_scale_L_div_sq hz hp]
  change _ = i4P2ScaleDerivValue z p
  rw [vL, i4_scale_integral_lin_affine (i4ScaleLForm_valid hz hp) hp.2 hp.1.ne',
    i4_scale_integral_lin_pair (i4ScaleLForm_valid hz hp) hp.2 hd hp.1.ne' hd0 hne]
  unfold G
  rw [i4_scale_integral_lin_pair (i4_scale_deriv_form_valid hz hp) hp.2 hz.2 hp.1.ne' hz.1.ne' hzp,
    i4_scale_integral_lin_pair (i4_scale_deriv_form_valid hz hp) hp.2 hc hp.1.ne'
      (sub_pos.mpr hz.2).ne' hcp,
    i4_scale_integral_lin_pair (i4_scale_deriv_form_valid hz hp) hp.2 hd hp.1.ne' hd0 hne]
  rfl

end QED.ThreeLoopE

end
