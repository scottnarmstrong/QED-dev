/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1ScalePole
public import QED.ThreeLoopE.SetEMastersI4P1Radial

/-!
# Set (e), master I₄: integrating the electron scale in the linear moment

In `QED/ThreeLoopE/SetEMastersI4P1Radial.lean`, the section endpoints are constant
in the electron scale. The logarithm of `1-r` splits into three affine
logarithms. Multiplication by `(1-r)/r` replaces one copy of the product
of the two affine denominators by a double pole and a scale pole.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

private theorem i4_integrableOn_div_affine {g : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (hg : IntegrableOn g (Ioo 0 1)) :
    IntegrableOn (fun s => g s / (1 - a * s)) (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hg ⊢
  have hc : ContinuousOn (fun s => (1 - a * s)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact i4_continuousOn_scale_inv ha
  simpa only [div_eq_mul_inv, mul_comm] using hg.continuousOn_mul hc

private theorem i4_integral_scale_pair_mul {g : ℝ → ℝ} {a b : ℝ} (ha : a < 1) (hb : b < 1)
    (hab : a ≠ b) (hg : IntegrableOn g (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, g s / ((1 - a * s) * (1 - b * s))) =
      (a * (∫ s in Ioo (0 : ℝ) 1, g s / (1 - a * s)) -
        b * (∫ s in Ioo (0 : ℝ) 1, g s / (1 - b * s))) / (a - b) := by
  have h₁ := (i4_integrableOn_div_affine ha hg).const_mul a
  have h₂ := (i4_integrableOn_div_affine hb hg).const_mul b
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1,
        (a * (g s / (1 - a * s)) - b * (g s / (1 - b * s))) / (a - b) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have h := i4_scale_pair_partial_fraction ha hb (Ioo_subset_Icc_self hs) hab
      dsimp only
      simp only [div_eq_mul_inv] at h ⊢
      linear_combination g s * h
    _ = _ := by
      rw [integral_div, integral_sub h₁ h₂, integral_const_mul, integral_const_mul]

private theorem i4_integrableOn_scale_log :
    IntegrableOn log (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    intervalIntegral.intervalIntegrable_log'

/-- The scale logarithm over a pair of distinct scale factors. -/
noncomputable def i4ScalePairLogValue (a b : ℝ) : ℝ :=
  (a * i4ScaleLogValue a - b * i4ScaleLogValue b) / (a - b)

private theorem i4_scale_pair_log_value {a b : ℝ} (ha : a < 1) (hb : b < 1) (hab : a ≠ b) :
    (∫ s in Ioo (0 : ℝ) 1, log s / ((1 - a * s) * (1 - b * s))) =
      i4ScalePairLogValue a b := by
  rw [i4_integral_scale_pair_mul ha hb hab i4_integrableOn_scale_log,
    i4_scale_log_value ha, i4_scale_log_value hb, i4ScalePairLogValue]

/-- An affine logarithm over a pair of distinct scale factors. -/
noncomputable def i4ScalePairMixedValue (a b c : ℝ) : ℝ :=
  (a * i4ScaleMixedValue a c - b * i4ScaleMixedValue b c) / (a - b)

private theorem i4_scale_pair_mixed_value {a b c : ℝ} (ha : a < 1) (hb : b < 1) (hc : c < 1)
    (hab : a ≠ b) :
    (∫ s in Ioo (0 : ℝ) 1, log (1 - c * s) / ((1 - a * s) * (1 - b * s))) =
      i4ScalePairMixedValue a b c := by
  have hi := ((i4_continuousOn_scale_log hc).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [i4_integral_scale_pair_mul ha hb hab hi, i4_scale_mixed_value ha hc,
    i4_scale_mixed_value hb hc, i4ScalePairMixedValue]

/-- A linear combination of unit-interval densities and its integral. -/
private theorem i4_scale_add {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hg : IntegrableOn g (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, (f + g) s) =
      (∫ s in Ioo (0 : ℝ) 1, f s) + ∫ s in Ioo (0 : ℝ) 1, g s :=
  integral_add hf hg

private theorem i4_scale_sub {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hg : IntegrableOn g (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, (f - g) s) =
      (∫ s in Ioo (0 : ℝ) 1, f s) - ∫ s in Ioo (0 : ℝ) 1, g s :=
  integral_sub hf hg

private theorem i4_integrableOn_scale_pair_mul {g : ℝ → ℝ} {a b : ℝ}
    (ha : a < 1) (hb : b < 1) (hg : IntegrableOn g (Ioo 0 1)) :
    IntegrableOn (fun s => g s / ((1 - a * s) * (1 - b * s))) (Ioo 0 1) := by
  simpa only [div_div] using i4_integrableOn_div_affine hb (i4_integrableOn_div_affine ha hg)

private theorem i4_integrableOn_scale_affine_log {a : ℝ} (ha : a < 1) :
    IntegrableOn (fun s => log (1 - a * s)) (Ioo 0 1) :=
  ((i4_continuousOn_scale_log ha).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem i4_integrableOn_scale_pole {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntegrableOn (fun s => log (1 - b * s) / (s * (1 - a * s) ^ 2)) (Ioo 0 1) := by
  simpa only [div_div, pow_two, mul_assoc] using
    i4_integrableOn_div_affine ha (i4_integrableOn_div_affine ha (i4_scale_log_div_value hb).1)

private theorem i4_integrableOn_scale_pair {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntegrableOn (fun s => 1 / ((1 - a * s) * (1 - b * s))) (Ioo 0 1) :=
  ((i4_continuousOn_scale_pair ha hb).integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- The scale integral at fixed reciprocal coordinate and ray. -/
noncomputable def i4P1ScaleValue (z p : ℝ) : ℝ :=
  let K := z * (1 - z)
  let d := 1 - K / p
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  let J := i4ScalePairValue p d
  let V := 2 * i4ScalePairLogValue p d + (2 * log (K / p) + 4) * J +
    i4ScalePairMixedValue p d p -
    3 * (i4ScalePairMixedValue p d z + i4ScalePairMixedValue p d (1 - z) -
      i4ScalePairMixedValue p d d) +
    3 * p / K * (i4ScalePoleValue p z + i4ScalePoleValue p (1 - z) - i4ScalePoleValue p d)
  K⁻¹ * ((hi - lo) * V - i4P2SectionLog lo hi * J)

private theorem i4_section_linear_eq (A r lo hi : ℝ) :
    i4P1SectionValue A r lo hi =
      (hi - lo) * (A + 4 + 3 * ((1 - r) / r) * log (1 - r)) -
        i4P2SectionLog lo hi := by
  unfold i4P1SectionValue i4P1SectionPrim i4P2SectionLog
  ring

private theorem i4_scale_radial_split_aux {p K N X Y s A L w V : ℝ}
    (hK : K ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hs : s ≠ 0) (hp : p ≠ 0) (hn : N * p = s * K) :
    (K * X * Y)⁻¹ * (w * (A + 4 + 3 * ((1 - N * X / Y) / (N * X / Y)) * L) - V) =
      K⁻¹ * (w * ((A + 4) / (X * Y) - 3 * (L / (X * Y)) +
        3 * p / K * (L / (s * X ^ 2))) - V * (1 / (X * Y))) := by
  have he : N = s * K / p := (eq_div_iff hp).2 hn
  rw [he]
  field_simp
  ring

private theorem i4_scale_radial_split {z p s : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hs : s ∈ Ioo 0 1) :
    let K := z * (1 - z)
    let d := 1 - K / p
    let X := 1 - p * s
    let Y := 1 - d * s
    let D := fun c : ℝ => log (1 - c * s) / (X * Y)
    let W := fun c : ℝ => log (1 - c * s) / (s * X ^ 2)
    let lo := max 0 (1 - (1 - z) / p)
    let hi := min 1 (z / p)
    i4P1RadialClosed z s p =
      K⁻¹ * ((hi - lo) * (2 * (log s / (X * Y)) +
        (2 * log (K / p) + 4) * (1 / (X * Y)) + D p - 3 * (D z + D (1 - z) - D d) +
        3 * p / K * (W z + W (1 - z) - W d)) -
        i4P2SectionLog lo hi * (1 / (X * Y))) := by
  let K := z * (1 - z)
  let d := 1 - K / p
  let N := s * K / p
  let X := 1 - p * s
  let Y := 1 - d * s
  let r := N * X / Y
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  have hK : 0 < K := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hN : 0 < N := div_pos (mul_pos hs.1 hK) hp.1
  have hD : d < 1 := sub_lt_self _ (div_pos hK hp.1)
  have hX : 0 < X := i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)
  have hY : 0 < Y := i4_scale_affine_pos hD (Ioo_subset_Icc_self hs)
  have eX : 1 - s * p = X := by unfold X; ring
  have eY : 1 - s + N = Y := by unfold Y d N; ring
  have ern : 1 - r = (1 - z * s) * (1 - (1 - z) * s) / Y := by
    have e : Y - N * X = (1 - z * s) * (1 - (1 - z) * s) := by
      dsimp [Y, d, N, X, K]
      field_simp [hp.1.ne']
      ring
    unfold r
    rw [sub_div' hY.ne', one_mul, e]
  have hZ1 := i4_scale_affine_pos hz.2 (Ioo_subset_Icc_self hs)
  have hZ2 := i4_scale_affine_pos (sub_lt_self (1 : ℝ) hz.1) (Ioo_subset_Icc_self hs)
  have eL : log (1 - r) = log (1 - z * s) + log (1 - (1 - z) * s) - log Y := by
    rw [ern, log_div (mul_pos hZ1 hZ2).ne' hY.ne', log_mul hZ1.ne' hZ2.ne']
  have eA : log (N ^ 2 * X) = 2 * log s + 2 * log (K / p) + log X := by
    rw [log_mul (pow_ne_zero 2 hN.ne') hX.ne', log_pow,
      show N = s * (K / p) by unfold N; ring, log_mul hs.1.ne' (div_pos hK hp.1).ne']
    push_cast
    ring
  unfold i4P1RadialClosed i4RadialSection
  change ((K * (1 - s * p) * (1 - s + N))⁻¹ *
    i4P1SectionValue (log (N ^ 2 * (1 - s * p))) (N * (1 - s * p) / (1 - s + N)) lo hi) = _
  rw [eX, eY, i4_section_linear_eq]
  rw [i4_scale_radial_split_aux hK.ne' hX.ne' hY.ne' hs.1.ne' hp.1.ne'
    (div_mul_cancel₀ _ hp.1.ne')]
  change K⁻¹ * ((hi - lo) * ((log (N ^ 2 * X) + 4) / (X * Y) -
    3 * (log (1 - r) / (X * Y)) + 3 * p / K * (log (1 - r) / (s * X ^ 2))) -
    i4P2SectionLog lo hi * (1 / (X * Y))) = _
  rw [eL, eA]
  dsimp only
  ring

/-- The linear radial kernel integrated exactly in the electron scale. -/
theorem i4P1_integral_scale {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hne : p ≠ 1 - z * (1 - z) / p) :
    (∫ s in Ioo (0 : ℝ) 1, i4P1RadialClosed z s p) = i4P1ScaleValue z p := by
  let K := z * (1 - z)
  let d := 1 - K / p
  let X (s : ℝ) := 1 - p * s
  let Y (s : ℝ) := 1 - d * s
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  let j (s : ℝ) := 1 / (X s * Y s)
  let jL (s : ℝ) := log s / (X s * Y s)
  let D (c s : ℝ) := log (1 - c * s) / (X s * Y s)
  let W (c s : ℝ) := log (1 - c * s) / (s * X s ^ 2)
  let f₁ (s : ℝ) := 2 * jL s
  let f₂ (s : ℝ) := (2 * log (K / p) + 4) * j s
  let f₃ := D p
  let f₄ (s : ℝ) := 3 * (D z + D (1 - z) - D d) s
  let f₅ (s : ℝ) := (3 * p / K) * (W z + W (1 - z) - W d) s
  let g (s : ℝ) := (hi - lo) * (f₁ + f₂ + f₃ - f₄ + f₅) s
  let h (s : ℝ) := i4P2SectionLog lo hi * j s
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hz' : 1 - z < 1 := sub_lt_self 1 hz.1
  have hiJ : IntegrableOn j (Ioo 0 1) := i4_integrableOn_scale_pair hp.2 hd
  have hiD (c : ℝ) (hc : c < 1) : IntegrableOn (D c) (Ioo 0 1) :=
    i4_integrableOn_scale_pair_mul hp.2 hd (i4_integrableOn_scale_affine_log hc)
  have hiW (c : ℝ) (hc : c < 1) : IntegrableOn (W c) (Ioo 0 1) :=
    i4_integrableOn_scale_pole hp.2 hc
  have h₁ : IntegrableOn f₁ (Ioo 0 1) :=
    (i4_integrableOn_scale_pair_mul hp.2 hd i4_integrableOn_scale_log).const_mul 2
  have h₂ : IntegrableOn f₂ (Ioo 0 1) := hiJ.const_mul _
  have h₃ : IntegrableOn f₃ (Ioo 0 1) := hiD p hp.2
  have h₄ : IntegrableOn f₄ (Ioo 0 1) :=
    (((hiD z hz.2).add (hiD (1 - z) hz')).sub (hiD d hd)).const_mul 3
  have h₅ : IntegrableOn f₅ (Ioo 0 1) :=
    (((hiW z hz.2).add (hiW (1 - z) hz')).sub (hiW d hd)).const_mul _
  have hG : IntegrableOn g (Ioo 0 1) := ((((h₁.add h₂).add h₃).sub h₄).add h₅).const_mul _
  have hH : IntegrableOn h (Ioo 0 1) := hiJ.const_mul _
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, K⁻¹ * (g - h) s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact i4_scale_radial_split hz hp hs
    _ = _ := by
      rw [integral_const_mul, i4_scale_sub hG hH]
      dsimp only [g, h]
      rw [integral_const_mul, integral_const_mul,
        i4_scale_add (((h₁.add h₂).add h₃).sub h₄) h₅,
        i4_scale_sub ((h₁.add h₂).add h₃) h₄,
        i4_scale_add (h₁.add h₂) h₃, i4_scale_add h₁ h₂]
      dsimp only [f₁, f₂, f₃, f₄, f₅]
      simp only [integral_const_mul]
      rw [i4_scale_sub ((hiD z hz.2).add (hiD (1 - z) hz')) (hiD d hd),
        i4_scale_add (hiD z hz.2) (hiD (1 - z) hz'),
        i4_scale_sub ((hiW z hz.2).add (hiW (1 - z) hz')) (hiW d hd),
        i4_scale_add (hiW z hz.2) (hiW (1 - z) hz')]
      dsimp only [j, jL, D, W, X, Y]
      rw [i4_scale_pair_value hp.2 hd, i4_scale_pair_log_value hp.2 hd hne,
        i4_scale_pair_mixed_value hp.2 hd hp.2 hne,
        i4_scale_pair_mixed_value hp.2 hd hz.2 hne,
        i4_scale_pair_mixed_value hp.2 hd hz' hne, i4_scale_pair_mixed_value hp.2 hd hd hne,
        i4_scale_pole_value hp.2 hz.2, i4_scale_pole_value hp.2 hz', i4_scale_pole_value hp.2 hd]
      rfl

end QED.ThreeLoopE

end
