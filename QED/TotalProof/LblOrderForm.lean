/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
public import QED.TotalProof.LblConstOrder
import QED.TotalProof.LblConstOrderSum
import QED.TotalProof.LblTriBasic
import Mathlib.Tactic.FieldSimp

/-!
# The integrand of one ordering as a homogeneous function of the three squares

* `triPhi_swap₁₂`, `triPhi_swap₂₃`, `triPhi_smul`: symmetry and homogeneity of `triPhi`;
* `ordF s₁ s₂ s₃`: the sum of the twelve terms `lead_i * closed_i` as a function of the squares,
  homogeneous of degree `-4` (`ordF_smul`, `sum_leadKernel_closedFun`);
* `tot_eq_sum`: `tot` is the sum of `ordF` over the six orderings.

`triPhi_swap₂₃` needs positive arguments: for `s = (1, -1, 1)` the inner integrals of one side are
not integrable and count as `0`, those of the other side are not all zero.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### The triangle function -/

theorem triPhi_swap₁₂ (s₁ s₂ s₃ : ℝ) : triPhi s₂ s₁ s₃ = triPhi s₁ s₂ s₃ := by
  unfold triPhi
  congr 1; funext x
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - x)
    (fun y => 1 / formA s₁ s₂ s₃ x y) (1 - x)
  rw [sub_self, sub_zero] at h
  rw [← h]
  congr 1; funext y
  unfold formA; ring_nf

private theorem triPhi_eq_setIntegral {s₁ s₂ s₃ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) :
    triPhi s₁ s₂ s₃ = ∫ p in tri, 1 / triD s₁ s₂ s₃ p.1 p.2 :=
  (setIntegral_tri_interval (integrableOn_div_triD h₁ h₂ h₃ (f := fun _ => 1)
    continuous_const)).symm

theorem triPhi_swap₂₃ {s₁ s₂ s₃ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) :
    triPhi s₁ s₃ s₂ = triPhi s₁ s₂ s₃ := by
  rw [triPhi_eq_setIntegral h₁ h₃ h₂, triPhi_eq_setIntegral h₁ h₂ h₃, ← setIntegral_tri_swap]
  congr 1; funext p
  simp only [Prod.fst_swap, Prod.snd_swap, triD]
  congr 1; ring

theorem triPhi_smul (l s₁ s₂ s₃ : ℝ) :
    triPhi (l * s₁) (l * s₂) (l * s₃) = triPhi s₁ s₂ s₃ / l := by
  unfold triPhi
  rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext x
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext y
  rw [show formA (l * s₁) (l * s₂) (l * s₃) x y = l * formA s₁ s₂ s₃ x y by unfold formA; ring,
    one_div, mul_inv, one_div]

/-! ### Symmetry and scaling of `triDisc` -/

theorem triDisc_swap₁₂ (s₁ s₂ s₃ : ℝ) : triDisc s₂ s₁ s₃ = triDisc s₁ s₂ s₃ := by
  unfold triDisc; ring

theorem triDisc_swap₂₃ (s₁ s₂ s₃ : ℝ) : triDisc s₁ s₃ s₂ = triDisc s₁ s₂ s₃ := by
  unfold triDisc; ring

theorem triDisc_smul (l s₁ s₂ s₃ : ℝ) :
    triDisc (l * s₁) (l * s₂) (l * s₃) = l ^ 2 * triDisc s₁ s₂ s₃ := by
  unfold triDisc; ring

/-! ### The integrand of one ordering -/

/-- `∑ i, lead_i * closed_i` as a function of the squares of the three momenta. -/
noncomputable def ordF (s₁ s₂ s₃ : ℝ) : ℝ :=
  (ordNumPhi s₁ s₂ s₃ * triPhi s₁ s₂ s₃ + ordNumLog₁ s₁ s₂ s₃ * Real.log s₁ +
    ordNumLog₂ s₁ s₂ s₃ * Real.log s₂ + ordNumLog₃ s₁ s₂ s₃ * Real.log s₃ + ordNumOne s₁ s₂ s₃) /
    (3 * triDisc s₁ s₂ s₃ ^ 5 * (s₁ ^ 3 * s₂ ^ 3 * s₃))

private theorem ordNumPhi_smul (l s₁ s₂ s₃ : ℝ) :
    ordNumPhi (l * s₁) (l * s₂) (l * s₃) = l ^ 14 * ordNumPhi s₁ s₂ s₃ := by
  unfold ordNumPhi ordNumPhi13 ordNumPhi12 ordNumPhi11 ordNumPhi10 ordNumPhi9 ordNumPhi8
    ordNumPhi7 ordNumPhi6 ordNumPhi5 ordNumPhi4 ordNumPhi3 ordNumPhi2 ordNumPhi1 ordNumPhi0
  ring

private theorem ordNumLog₁_smul (l s₁ s₂ s₃ : ℝ) :
    ordNumLog₁ (l * s₁) (l * s₂) (l * s₃) = l ^ 13 * ordNumLog₁ s₁ s₂ s₃ := by
  unfold ordNumLog₁ ordNumLog₁P13 ordNumLog₁P12 ordNumLog₁P11 ordNumLog₁P10 ordNumLog₁P9
    ordNumLog₁P8 ordNumLog₁P7 ordNumLog₁P6 ordNumLog₁P5 ordNumLog₁P4 ordNumLog₁P3 ordNumLog₁P2
    ordNumLog₁P1 ordNumLog₁P0
  ring

private theorem ordNumLog₂_smul (l s₁ s₂ s₃ : ℝ) :
    ordNumLog₂ (l * s₁) (l * s₂) (l * s₃) = l ^ 13 * ordNumLog₂ s₁ s₂ s₃ := by
  unfold ordNumLog₂ ordNumLog₂P13 ordNumLog₂P12 ordNumLog₂P11 ordNumLog₂P10 ordNumLog₂P9
    ordNumLog₂P8 ordNumLog₂P7 ordNumLog₂P6 ordNumLog₂P5 ordNumLog₂P4 ordNumLog₂P3 ordNumLog₂P2
    ordNumLog₂P1 ordNumLog₂P0
  ring

private theorem ordNumOne_smul (l s₁ s₂ s₃ : ℝ) :
    ordNumOne (l * s₁) (l * s₂) (l * s₃) = l ^ 13 * ordNumOne s₁ s₂ s₃ := by
  unfold ordNumOne ordNumOne13 ordNumOne12 ordNumOne11 ordNumOne10 ordNumOne9 ordNumOne8
    ordNumOne7 ordNumOne6 ordNumOne5 ordNumOne4 ordNumOne3 ordNumOne2 ordNumOne1 ordNumOne0
  ring

/-- The coefficients of the three logarithms add up to zero. -/
private theorem ordNumLog₃_eq_neg (s₁ s₂ s₃ : ℝ) :
    ordNumLog₃ s₁ s₂ s₃ = -ordNumLog₁ s₁ s₂ s₃ - ordNumLog₂ s₁ s₂ s₃ := by
  unfold ordNumLog₁ ordNumLog₁P13 ordNumLog₁P12 ordNumLog₁P11 ordNumLog₁P10 ordNumLog₁P9
    ordNumLog₁P8 ordNumLog₁P7 ordNumLog₁P6 ordNumLog₁P5 ordNumLog₁P4 ordNumLog₁P3 ordNumLog₁P2
    ordNumLog₁P1 ordNumLog₁P0 ordNumLog₂ ordNumLog₂P13 ordNumLog₂P12 ordNumLog₂P11
    ordNumLog₂P10 ordNumLog₂P9 ordNumLog₂P8 ordNumLog₂P7 ordNumLog₂P6 ordNumLog₂P5 ordNumLog₂P4
    ordNumLog₂P3 ordNumLog₂P2 ordNumLog₂P1 ordNumLog₂P0 ordNumLog₃ ordNumLog₃P13 ordNumLog₃P12
    ordNumLog₃P11 ordNumLog₃P10 ordNumLog₃P9 ordNumLog₃P8 ordNumLog₃P7 ordNumLog₃P6 ordNumLog₃P5
    ordNumLog₃P4 ordNumLog₃P3 ordNumLog₃P2 ordNumLog₃P1 ordNumLog₃P0
  ring

/-- `ordF` is homogeneous of degree `-4`. -/
theorem ordF_smul {l s₁ s₂ s₃ : ℝ} (hl : 0 < l) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃) :
    ordF (l * s₁) (l * s₂) (l * s₃) = ordF s₁ s₂ s₃ / l ^ 4 := by
  unfold ordF
  rw [ordNumLog₃_eq_neg, ordNumLog₃_eq_neg s₁, ordNumPhi_smul, ordNumLog₁_smul, ordNumLog₂_smul,
    ordNumOne_smul, triPhi_smul, triDisc_smul, Real.log_mul hl.ne' h₁.ne',
    Real.log_mul hl.ne' h₂.ne', Real.log_mul hl.ne' h₃.ne', div_div]
  have e : ∀ A P B C D N a b c L : ℝ, (l ^ 14 * A * (P / l) + l ^ 13 * B * (L + a) +
      l ^ 13 * C * (L + b) + (-(l ^ 13 * B) - l ^ 13 * C) * (L + c) + l ^ 13 * N) /
      (3 * (l ^ 2 * D) ^ 5 * ((l * s₁) ^ 3 * (l * s₂) ^ 3 * (l * s₃))) =
      (A * P + B * a + C * b + (-B - C) * c + N) /
      (3 * D ^ 5 * (s₁ ^ 3 * s₂ ^ 3 * s₃) * l ^ 4) := by
    intro A P B C D N a b c L
    rw [show 3 * (l ^ 2 * D) ^ 5 * ((l * s₁) ^ 3 * (l * s₂) ^ 3 * (l * s₃)) =
      l ^ 13 * (3 * D ^ 5 * (s₁ ^ 3 * s₂ ^ 3 * s₃) * l ^ 4) by ring,
      show l ^ 14 * A * (P / l) + l ^ 13 * B * (L + a) +
      l ^ 13 * C * (L + b) + (-(l ^ 13 * B) - l ^ 13 * C) * (L + c) + l ^ 13 * N =
      l ^ 13 * (A * P + B * a + C * b + (-B - C) * c + N) by field_simp; ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hl.ne')
  exact e _ _ _ _ _ _ _ _ _ _

/-- `tot` is the sum of `ordF` over the six orderings. -/
theorem tot_eq_sum {s₁ s₂ s₃ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    tot s₁ s₂ s₃ = ordF s₁ s₂ s₃ + ordF s₁ s₃ s₂ + ordF s₂ s₁ s₃ + ordF s₂ s₃ s₁ +
      ordF s₃ s₁ s₂ + ordF s₃ s₂ s₁ := by
  have p1 := triPhi_swap₂₃ h₁ h₂ h₃
  have p2 := triPhi_swap₁₂ s₁ s₂ s₃
  have p3 := (triPhi_swap₂₃ h₂ h₁ h₃).trans p2
  have p4 := (triPhi_swap₁₂ s₁ s₃ s₂).trans p1
  have p5 := (triPhi_swap₁₂ s₂ s₃ s₁).trans p3
  have d1 := triDisc_swap₂₃ s₁ s₂ s₃
  have d2 := triDisc_swap₁₂ s₁ s₂ s₃
  have d3 := (triDisc_swap₂₃ s₂ s₁ s₃).trans d2
  have d4 := (triDisc_swap₁₂ s₁ s₃ s₂).trans d1
  have d5 := (triDisc_swap₁₂ s₂ s₃ s₁).trans d3
  unfold tot ordF
  rw [p1, p2, p3, p4, p5, d1, d2, d3, d4, d5, ← totA_orderings h₁.ne' h₂.ne' h₃.ne' hL,
    ← totB₁_orderings h₁.ne' h₂.ne' h₃.ne' hL, ← totB₂_orderings h₁.ne' h₂.ne' h₃.ne' hL,
    ← totB₃_orderings h₁.ne' h₂.ne' h₃.ne' hL, ← totC_orderings h₁.ne' h₂.ne' h₃.ne' hL]
  generalize triDisc s₁ s₂ s₃ = L at *
  field_simp
  ring

/-- `tot` is symmetric in the first two arguments. -/
theorem tot_swap₁₂ {s₁ s₂ s₃ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) : tot s₂ s₁ s₃ = tot s₁ s₂ s₃ := by
  rw [tot_eq_sum h₁ h₂ h₃ hL, tot_eq_sum h₂ h₁ h₃ (by rwa [triDisc_swap₁₂])]
  ring

/-- `tot` is homogeneous of degree `-4`. -/
theorem tot_smul {l s₁ s₂ s₃ : ℝ} (hl : 0 < l) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (h₃ : 0 < s₃)
    (hL : triDisc s₁ s₂ s₃ ≠ 0) :
    tot (l * s₁) (l * s₂) (l * s₃) = tot s₁ s₂ s₃ / l ^ 4 := by
  rw [tot_eq_sum h₁ h₂ h₃ hL, tot_eq_sum (mul_pos hl h₁) (mul_pos hl h₂) (mul_pos hl h₃)
    (by rw [triDisc_smul]; exact mul_ne_zero (pow_ne_zero _ hl.ne') hL)]
  simp only [ordF_smul hl, h₁, h₂, h₃]
  ring

/-! ### The kernels -/

private theorem lead_eq {q t c : ℝ} (hq : 0 < q) (hc : 0 < c) (h : c = q ^ 2 + 2 * q * t + 1) :
    leadKernel q 1 t 1 = ordLead2 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 2 = ordLead3 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 3 = ordLead4 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 4 = ordLead5 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 5 = ordLead6 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 6 = ordLead7 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 7 = ordLead8 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 8 = ordLead9 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 9 = ordLead10 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 10 = ordLead11 (q ^ 2) 1 c / (q ^ 6 * c) ∧
    leadKernel q 1 t 11 = ordLead12 (q ^ 2) 1 c / (q ^ 6 * c) := by
  have e : q ^ 2 + 2 * q * 1 * t + 1 ^ 2 = c := by rw [h]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change lead2 q 1 t = _
    unfold lead2 ordLead2 triDisc; rw [e]; field_simp; rw [h]; ring
  · change lead3 q 1 t = _
    unfold lead3 ordLead3; rw [e]; field_simp; rw [h]; ring
  · change lead4 q 1 t = _
    unfold lead4 ordLead4; rw [e]; field_simp; rw [h]; ring
  · change lead5 q 1 t = _
    unfold lead5 ordLead5; rw [e]; field_simp; rw [h]; ring
  · change lead6 q 1 t = _
    unfold lead6 ordLead6; rw [e]; field_simp; rw [h]; ring
  · change lead7 q 1 t = _
    unfold lead7 ordLead7; rw [e]; field_simp; rw [h]; ring
  · change lead8 q 1 t = _
    unfold lead8 ordLead8; rw [e]; field_simp; rw [h]; ring
  · change lead9 q 1 t = _
    unfold lead9 ordLead9; field_simp; rw [h]; ring
  · change lead10 q 1 t = _
    unfold lead10 ordLead10 triDisc; rw [e]; field_simp; rw [h]; ring
  · change lead11 q 1 t = _
    unfold lead11 ordLead11; rw [e]; field_simp; rw [h]; ring
  · change lead12 q 1 t = _
    unfold lead12 ordLead12; rw [e]; field_simp; rw [h]; ring

/-- The sum of the twelve terms at `Q₁ = q`, `Q₂ = 1` is `ordF`. -/
theorem sum_leadKernel_closedFun {q t : ℝ} (hq : 0 < q) (hc : 0 < thirdSq q 1 t)
    (hL : triDisc (q ^ 2) 1 (thirdSq q 1 t) ≠ 0) :
    ∑ i, leadKernel q 1 t i * closedFun (q ^ 2) 1 (thirdSq q 1 t) i =
      ordF (q ^ 2) 1 (thirdSq q 1 t) := by
  have hcq : thirdSq q 1 t = q ^ 2 + 2 * q * t + 1 := by unfold thirdSq; ring
  generalize thirdSq q 1 t = c at *
  obtain ⟨l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := lead_eq hq hc hcq
  have hs : 0 < q ^ 2 := by positivity
  have p1 := triPhi_swap₂₃ hs one_pos hc
  have p2 := triPhi_swap₁₂ (q ^ 2) 1 c
  have p3 := (triPhi_swap₂₃ one_pos hs hc).trans p2
  have p4 := (triPhi_swap₁₂ (q ^ 2) c 1).trans p1
  have p5 := (triPhi_swap₁₂ 1 c (q ^ 2)).trans p3
  have l1 : leadKernel q 1 t 0 = 0 := rfl
  have c1 : closedFun (q ^ 2) 1 c 1 = closedP (q ^ 2) c 1 := rfl
  have c2 : closedFun (q ^ 2) 1 c 2 = closedQ (q ^ 2) 1 c := rfl
  have c3 : closedFun (q ^ 2) 1 c 3 = closedQ (q ^ 2) c 1 := rfl
  have c4 : closedFun (q ^ 2) 1 c 4 = closedR (q ^ 2) 1 c := rfl
  have c5 : closedFun (q ^ 2) 1 c 5 = closedR c (q ^ 2) 1 := rfl
  have c6 : closedFun (q ^ 2) 1 c 6 = closedR (q ^ 2) c 1 := rfl
  have c7 : closedFun (q ^ 2) 1 c 7 = closedS c 1 (q ^ 2) := rfl
  have c8 : closedFun (q ^ 2) 1 c 8 = closedS (q ^ 2) 1 c := rfl
  have c9 : closedFun (q ^ 2) 1 c 9 = closedT (q ^ 2) 1 c := rfl
  have c10 : closedFun (q ^ 2) 1 c 10 = -closedU (q ^ 2) c 1 := rfl
  have c11 : closedFun (q ^ 2) 1 c 11 = closedU (q ^ 2) 1 c := rfl
  have hF : ordF (q ^ 2) 1 c = (ordNumPhi (q ^ 2) 1 c / (3 * triDisc (q ^ 2) 1 c ^ 5) *
      triPhi (q ^ 2) 1 c + ordNumLog₁ (q ^ 2) 1 c / (3 * triDisc (q ^ 2) 1 c ^ 5) *
      Real.log (q ^ 2) + ordNumLog₂ (q ^ 2) 1 c / (3 * triDisc (q ^ 2) 1 c ^ 5) * Real.log 1 +
      ordNumLog₃ (q ^ 2) 1 c / (3 * triDisc (q ^ 2) 1 c ^ 5) * Real.log c +
      ordNumOne (q ^ 2) 1 c / (3 * triDisc (q ^ 2) 1 c ^ 5)) / (q ^ 6 * c) := by
    unfold ordF
    rw [show 3 * triDisc (q ^ 2) 1 c ^ 5 * ((q ^ 2) ^ 3 * 1 ^ 3 * c) =
      3 * triDisc (q ^ 2) 1 c ^ 5 * (q ^ 6 * c) by ring, ← div_div]
    congr 1; ring
  rw [hF, ← ordNumPhi_eq hL, ← ordNumLog₁_eq hL, ← ordNumLog₂_eq hL, ← ordNumLog₃_eq hL,
    ← ordNumOne_eq hL]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero]
  change leadKernel q 1 t 0 * _ + (leadKernel q 1 t 1 * closedFun (q ^ 2) 1 c 1 +
    (leadKernel q 1 t 2 * closedFun (q ^ 2) 1 c 2 + (leadKernel q 1 t 3 * closedFun (q ^ 2) 1 c 3 +
    (leadKernel q 1 t 4 * closedFun (q ^ 2) 1 c 4 + (leadKernel q 1 t 5 * closedFun (q ^ 2) 1 c 5 +
    (leadKernel q 1 t 6 * closedFun (q ^ 2) 1 c 6 + (leadKernel q 1 t 7 * closedFun (q ^ 2) 1 c 7 +
    (leadKernel q 1 t 8 * closedFun (q ^ 2) 1 c 8 + (leadKernel q 1 t 9 * closedFun (q ^ 2) 1 c 9 +
    (leadKernel q 1 t 10 * closedFun (q ^ 2) 1 c 10 +
      leadKernel q 1 t 11 * closedFun (q ^ 2) 1 c 11)))))))))) = _
  rw [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    c11]
  unfold closedP closedQ closedR closedS closedT closedU
  simp only [p1, p2, p4, p5]
  ring

end QED.TotalProof.Lbl
