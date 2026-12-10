/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleReduce
public import QED.ThreeLoopE.SetEMastersI4P2ScaleAlgebraZero

/-!
# Set (e), master I₄: definite values for the scale polynomial and correction

The shifted offset and the logarithm of the photon complement are linear
combinations of scale logarithms. The quadratic polynomial and the correction
are evaluated using their products and the definite photon dilogarithm.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The slopes in the logarithm of the photon complement. -/
noncomputable def i4ScaleLSlope (z p : ℝ) : List (ℝ × ℝ) :=
  [(1, z), (1, 1 - z), (-1, 1 - z * (1 - z) / p)]

/-- The linear combination for the logarithm of the photon complement. -/
noncomputable def i4ScaleLForm (z p : ℝ) : List (ℝ × I4ScaleLogLetter) :=
  (i4ScaleLSlope z p).map fun t => (t.1, .affine t.2)

/-- The linear combination for the shifted logarithmic offset. -/
noncomputable def i4ScaleBForm (z p : ℝ) : List (ℝ × I4ScaleLogLetter) :=
  [(2 * log (z * (1 - z) / p) + 4, .one), (2, .scale), (1, .affine p)]

theorem i4ScaleLin_BForm (z p s : ℝ) :
    i4ScaleLin (i4ScaleBForm z p) s = i4P2ScaleB z p s := by
  simp only [i4ScaleLin, i4ScaleBForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    i4ScaleLogLetterFun, i4P2ScaleB]
  ring

theorem i4ScaleLin_LForm (z p s : ℝ) :
    i4ScaleLin (i4ScaleLForm z p) s = i4P2ScaleL z p s := by
  simp only [i4ScaleLin, i4ScaleLForm, i4ScaleLSlope, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, i4ScaleLogLetterFun, i4P2ScaleL]
  ring

theorem i4ScaleAffineLin_LForm (z p s : ℝ) :
    i4ScaleAffineLin (i4ScaleLSlope z p) s = i4P2ScaleL z p s := by
  simp only [i4ScaleAffineLin, i4ScaleLSlope, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, i4P2ScaleL]
  ring

theorem i4ScaleBForm_valid {z p : ℝ} (hp : p < 1) :
    ∀ x ∈ i4ScaleBForm z p, i4ScaleLogLetterValid x.2 := by
  intro t ht
  simp only [i4ScaleBForm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · trivial
  · trivial
  · exact hp

theorem i4ScaleLSlope_valid {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ∀ x ∈ i4ScaleLSlope z p, x.2 < 1 := by
  intro t ht
  simp only [i4ScaleLSlope, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hz.2
  · exact sub_lt_self 1 hz.1
  · exact sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)

theorem i4ScaleLForm_valid {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ∀ x ∈ i4ScaleLForm z p, i4ScaleLogLetterValid x.2 := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact i4ScaleLSlope_valid hz hp u hu

/-- The width of the section in the reciprocal chart. -/
noncomputable def i4ScaleWidth (z p : ℝ) : ℝ :=
  min 1 (z / p) - max 0 (1 - (1 - z) / p)

/-- The first bounded log moment in the reciprocal chart. -/
noncomputable def i4ScaleJ (z p : ℝ) : ℝ :=
  i4P2SectionLog (max 0 (1 - (1 - z) / p)) (min 1 (z / p))

/-- The second bounded log moment in the reciprocal chart. -/
noncomputable def i4ScaleJ₂ (z p : ℝ) : ℝ :=
  i4P2SectionLogSq (max 0 (1 - (1 - z) / p)) (min 1 (z / p))

private theorem i4_scale_one_valid :
    ∀ x ∈ ([(1, .one)] : List (ℝ × I4ScaleLogLetter)), i4ScaleLogLetterValid x.2 := by
  intro x hx
  obtain rfl := List.mem_singleton.1 hx
  trivial

/-- The integrated part of the quadratic scale density independent of the photon ratio. -/
noncomputable def i4P2ScalePolyValue (z p a : ℝ) : ℝ :=
  i4ScaleWidth z p * i4ScaleLinProdValue a (i4ScaleBForm z p) (i4ScaleBForm z p) -
    2 * i4ScaleJ z p * i4ScaleLinProdValue a (i4ScaleBForm z p) [(1, .one)] +
    (16 * i4ScaleWidth z p + i4ScaleJ₂ z p) * i4ScaleInvValue a

theorem i4P2_scale_poly_value {z p a : ℝ} (hp : p ∈ Ioo 0 1)
    (ha : a < 1) (ha0 : a ≠ 0) :
    (∫ s in Ioo (0 : ℝ) 1, i4P2ScalePoly z p s / (1 - a * s)) = i4P2ScalePolyValue z p a := by
  let B := i4ScaleBForm z p
  let X (s : ℝ) := 1 - a * s
  let U (s : ℝ) := i4ScaleLin B s * i4ScaleLin B s / X s
  let V (s : ℝ) := i4ScaleLin B s * i4ScaleLin [(1, .one)] s / X s
  let W (s : ℝ) := (X s)⁻¹
  let w := i4ScaleWidth z p
  let j := i4ScaleJ z p
  let C := 16 * w + i4ScaleJ₂ z p
  obtain ⟨hU, eU⟩ := i4_scale_lin_prod_value ha ha0 B B
    (i4ScaleBForm_valid hp.2) (i4ScaleBForm_valid hp.2)
  obtain ⟨hV, eV⟩ := i4_scale_lin_prod_value ha ha0 B [(1, .one)]
    (i4ScaleBForm_valid hp.2) i4_scale_one_valid
  have hW : IntegrableOn W (Ioo 0 1) :=
    ((i4_continuousOn_scale_inv ha).integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  let F (s : ℝ) := w * U s
  let G (s : ℝ) := (2 * j) * V s
  let H (s : ℝ) := C * W s
  have hF : IntegrableOn F (Ioo 0 1) := hU.const_mul w
  have hG : IntegrableOn G (Ioo 0 1) := hV.const_mul (2 * j)
  have hH : IntegrableOn H (Ioo 0 1) := hW.const_mul C
  have e : (fun s => i4P2ScalePoly z p s / (1 - a * s)) = F - G + H := by
    funext s
    simp only [F, G, H, U, V, W, X, Pi.add_apply, Pi.sub_apply, B, i4ScaleLin_BForm]
    have hOne : i4ScaleLin [(1, .one)] s = 1 := by simp [i4ScaleLin, i4ScaleLogLetterFun]
    rw [hOne]
    unfold C w j i4ScaleWidth i4ScaleJ i4ScaleJ₂ i4P2ScalePoly
    dsimp only
    ring
  rw [e]
  calc
    _ = ((∫ s in Ioo (0 : ℝ) 1, F s) - ∫ s in Ioo (0 : ℝ) 1, G s) +
          ∫ s in Ioo (0 : ℝ) 1, H s :=
      (integral_add (hF.sub hG) hH).trans
        (congrArg (· + (∫ s in Ioo (0 : ℝ) 1, H s)) (integral_sub hF hG))
    _ = _ := by
      unfold F G H U V W X
      rw [integral_const_mul, integral_const_mul, integral_const_mul, eU, eV, i4_scale_inv_value ha]
      rfl

/-- The log form multiplying the photon log complement in the quadratic correction. -/
noncomputable def i4ScaleCorrForm (z p : ℝ) : List (ℝ × I4ScaleLogLetter) :=
  let w := i4ScaleWidth z p
  let j := i4ScaleJ z p
  let d := 1 - z * (1 - z) / p
  [(w * (2 * log (z * (1 - z) / p) + 4) - j, .one), (2 * w, .scale),
    (w, .affine p), (-2 * w, .affine z), (-2 * w, .affine (1 - z)), (2 * w, .affine d)]

theorem i4ScaleLin_CorrForm (z p s : ℝ) :
    i4ScaleLin (i4ScaleCorrForm z p) s =
      i4ScaleWidth z p * i4P2ScaleB z p s - i4ScaleJ z p -
        2 * i4ScaleWidth z p * i4P2ScaleL z p s := by
  simp only [i4ScaleLin, i4ScaleCorrForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    i4ScaleLogLetterFun, i4P2ScaleB, i4P2ScaleL]
  ring

theorem i4ScaleCorrForm_valid {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    ∀ x ∈ i4ScaleCorrForm z p, i4ScaleLogLetterValid x.2 := by
  intro t ht
  simp only [i4ScaleCorrForm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact hp.2
  · exact hz.2
  · exact sub_lt_self 1 hz.1
  · exact sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)

private theorem i4P2_scale_correction_factor (z p s : ℝ) :
    i4P2ScaleCorrection z p s =
      i4ScaleLin (i4ScaleCorrForm z p) s * i4P2ScaleL z p s -
        i4ScaleWidth z p * Li₂ (i4P2ScaleRatio z p s) := by
  rw [i4ScaleLin_CorrForm]
  unfold i4P2ScaleCorrection i4ScaleWidth i4ScaleJ
  dsimp only
  ring

/-- The definite quadratic correction over a positive affine factor. -/
noncomputable def i4P2ScaleCorrValue (z p a : ℝ) : ℝ :=
  i4ScaleLinProdValue a (i4ScaleCorrForm z p) (i4ScaleLForm z p) -
    i4ScaleWidth z p * i4ScaleAffineDilogValue z p a

/-- The definite quadratic correction at the scale pole. -/
noncomputable def i4P2ScaleCorrZeroValue (z p : ℝ) : ℝ :=
  i4ScaleLinProdZeroValue (i4ScaleCorrForm z p) (i4ScaleLSlope z p) -
    i4ScaleWidth z p * i4ScaleDilogPoleValue z p 0

private theorem i4P2_scale_corr_integral_aux {z p : ℝ} {Y : ℝ → ℝ}
    (hY : IntegrableOn (fun s => i4P2ScaleCorrection z p s / Y s) (Ioo 0 1))
    (h : IntegrableOn (fun s => i4ScaleLin (i4ScaleCorrForm z p) s * i4P2ScaleL z p s / Y s)
      (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, i4P2ScaleCorrection z p s / Y s) =
      (∫ s in Ioo (0 : ℝ) 1, i4ScaleLin (i4ScaleCorrForm z p) s * i4P2ScaleL z p s / Y s) -
      i4ScaleWidth z p * ∫ s in Ioo (0 : ℝ) 1, Li₂ (i4P2ScaleRatio z p s) / Y s := by
  let f (s : ℝ) := i4P2ScaleCorrection z p s / Y s
  let g (s : ℝ) := i4ScaleLin (i4ScaleCorrForm z p) s * i4P2ScaleL z p s / Y s
  let q (s : ℝ) := i4ScaleWidth z p * (Li₂ (i4P2ScaleRatio z p s) / Y s)
  have e : g - f = q := by
    funext s
    simp only [Pi.sub_apply, f, g, q, i4P2_scale_correction_factor]
    ring
  have he : (∫ s in Ioo (0 : ℝ) 1, (g - f) s) =
      (∫ s in Ioo (0 : ℝ) 1, g s) - ∫ s in Ioo (0 : ℝ) 1, f s := integral_sub h hY
  rw [e] at he
  unfold q at he
  rw [integral_const_mul] at he
  change _ = _ - _ at he
  change (∫ s in Ioo (0 : ℝ) 1, f s) = (∫ s in Ioo (0 : ℝ) 1, g s) - _
  linarith only [he]

theorem i4P2_scale_correction_zero_value {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    (∫ s in Ioo (0 : ℝ) 1, i4P2ScaleCorrection z p s / s) = i4P2ScaleCorrZeroValue z p := by
  obtain ⟨h, e⟩ := i4_scale_lin_prod_zero_value (i4ScaleCorrForm z p) (i4ScaleLSlope z p)
    (i4ScaleCorrForm_valid hz hp) (i4ScaleLSlope_valid hz hp)
  simp_rw [i4ScaleAffineLin_LForm] at h e
  have hi := (i4P2_scale_correction_regular hz hp).1
  rw [i4P2_scale_corr_integral_aux hi h, e]
  have hq := i4_scale_dilog_pole_value hz hp (e := 0) (Or.inl rfl)
  simp only [sub_zero] at hq
  rw [hq]
  rfl

theorem i4P2_scale_correction_value {z p a : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (ha : a < 1) (ha0 : a ≠ 0) :
    (∫ s in Ioo (0 : ℝ) 1, i4P2ScaleCorrection z p s / (1 - a * s)) = i4P2ScaleCorrValue z p a := by
  obtain ⟨h, e⟩ := i4_scale_lin_prod_value ha ha0 (i4ScaleCorrForm z p) (i4ScaleLForm z p)
    (i4ScaleCorrForm_valid hz hp) (i4ScaleLForm_valid hz hp)
  simp_rw [i4ScaleLin_LForm] at h e
  have hF := (i4P2_scale_correction_regular hz hp).1
  have hI : IntegrableOn (i4P2ScaleCorrection z p) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hF
    have hh := hF.continuousOn_mul (continuousOn_id (s := uIcc 0 1))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
    refine hh.congr_fun ?_ measurableSet_Ioo
    intro s hs
    exact mul_div_cancel₀ _ hs.1.ne'
  rw [i4P2_scale_corr_integral_aux (i4_scale_integrableOn_div ha hI) h, e,
    i4_integral_scale_affine_dilog_value hz hp ha ha0]
  rfl

end QED.ThreeLoopE

end
