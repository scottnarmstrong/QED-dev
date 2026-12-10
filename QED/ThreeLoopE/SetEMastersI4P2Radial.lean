/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2NCoord
import QED.ThreeLoopE.SetEMastersI4P1Ray
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (e), master I₄: the radial electron scale and the reciprocal coordinate

Let `a = s(1-z)`, `c = sz`, `K = z(1-z)`, and `N = sK/p`. The open support in
`N` is exactly the image of `0 < p < 1`. Its section endpoints are
`max(0, 1-(1-z)/p)` and `min(1,z/p)`, independent of the electron scale `s`.
The factors in the Jacobian-weighted density are `K`, `1-sp`, and
`1-s+sK/p`, with just the latter two depending on `s`.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- A bounded section kernel in the affine coordinate. -/
noncomputable def i4NSection (V : ℝ → ℝ → ℝ → ℝ → ℝ) (a c N : ℝ) : ℝ :=
  if a * c < N * (a + c) then
    ((N + (1 - a - c)) * (N - a * c) * N)⁻¹ *
      V (log (N * (N - a * c))) ((N - a * c) / (N + (1 - a - c)))
        (max 0 (1 - N / c)) (min 1 (N / a))
  else 0

/-- The determinant-weighted section kernel on the radial cube. -/
noncomputable def i4RadialSection (V : ℝ → ℝ → ℝ → ℝ → ℝ) (z s p : ℝ) : ℝ :=
  let K := z * (1 - z)
  let N := s * K / p
  let X := 1 - s * p
  let Y := 1 - s + N
  (K * X * Y)⁻¹ *
    V (log (N ^ 2 * X)) (N * X / Y) (max 0 (1 - (1 - z) / p)) (min 1 (z / p))

/-- The quadratic section kernel on the radial cube. -/
noncomputable def i4P2RadialClosed : ℝ → ℝ → ℝ → ℝ := i4RadialSection i4P2SectionValue

private theorem i4P2_reciprocal_image {r : ℝ} (hr : 0 < r) :
    (fun p : ℝ => r / p) '' Ioo 0 1 = Ioi r := by
  ext N
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (lt_div_iff₀ hp.1).2 (by simpa using mul_lt_mul_of_pos_left hp.2 hr)
  · intro hN
    have hN0 : 0 < N := hr.trans hN
    refine ⟨r / N, ⟨div_pos hr hN0, (div_lt_one hN0).2 hN⟩, ?_⟩
    field_simp

private theorem i4_reciprocal_data {R : ℝ} (hR : 0 < R) :
    (∀ p ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun p : ℝ => R / p) (-R / p ^ 2) (Ioo 0 1) p) ∧
    InjOn (fun p : ℝ => R / p) (Ioo 0 1) := by
  have hd : ∀ p ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun p : ℝ => R / p) (-R / p ^ 2) (Ioo 0 1) p := by
    intro p hp
    have h := ((hasDerivAt_id' p).inv hp.1.ne').const_mul R
    exact (by convert h using 1 <;> simp [div_eq_mul_inv, mul_comm] :
      HasDerivAt (fun p : ℝ => R / p) (-R / p ^ 2) p).hasDerivWithinAt
  have hi : InjOn (fun p : ℝ => R / p) (Ioo 0 1) := by
    intro x hx y hy h
    rw [div_eq_div_iff hx.1.ne' hy.1.ne'] at h
    exact (mul_left_cancel₀ hR.ne' h).symm
  exact ⟨hd, hi⟩

private theorem i4P2_radial_weight {s K N p X Y : ℝ} (hK : K ≠ 0) (hN : N ≠ 0)
    (hp : p ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (e : N * p = s * K) :
    s * (s * K / p ^ 2) * (Y * (N * X) * N)⁻¹ = (K * X * Y)⁻¹ := by
  field_simp
  linear_combination (s * K + N * p) * (-e)

private theorem i4_radial_kernel (V : ℝ → ℝ → ℝ → ℝ → ℝ) {z s p : ℝ} (hz : z ∈ Ioo 0 1)
    (hs : s ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    s * (s * (z * (1 - z)) / p ^ 2 *
        i4NSection V (s * (1 - z)) (s * z) (s * (z * (1 - z)) / p)) =
      i4RadialSection V z s p := by
  let K := z * (1 - z)
  let N := s * K / p
  let a := s * (1 - z)
  let c := s * z
  let X := 1 - s * p
  let Y := 1 - s + N
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have hs0 := hs.1
  have hp0 := hp.1
  have hK : 0 < K := mul_pos hz0 hz1
  have hN : 0 < N := div_pos (mul_pos hs0 hK) hp0
  have hX : 0 < X := sub_pos.mpr ((mul_lt_of_lt_one_right hs0 hp.2).trans hs.2)
  have hY : 0 < Y := add_pos (sub_pos.mpr hs.2) hN
  have hac : a + c = s := by dsimp [a, c]; ring
  have eac : a * c = N * s * p := by
    dsimp [a, c, N, K]
    field_simp
  have hD : a * c < N * (a + c) := by
    rw [eac, hac]
    exact mul_lt_of_lt_one_right (mul_pos hN hs0) hp.2
  have eB : N + (1 - a - c) = Y := by
    have : 1 - a - c = 1 - (a + c) := by ring
    rw [this, hac]
    unfold Y
    ring
  have eX : N - a * c = N * X := by rw [eac]; unfold X; ring
  have eL : N / c = (1 - z) / p := by
    dsimp [N, c, K]
    field_simp
  have eH : N / a = z / p := by
    dsimp [N, a, K]
    field_simp
  change s * (s * K / p ^ 2 * i4NSection V a c N) = _
  unfold i4NSection i4RadialSection
  rw [ite_eq_left hD, eB, eX, eL, eH,
    show N * (N * X) = N ^ 2 * X from by ring]
  change s * (s * K / p ^ 2 * ((Y * (N * X) * N)⁻¹ * _)) = (K * X * Y)⁻¹ * _
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have eN : N * p = s * K := div_mul_cancel₀ _ hp0.ne'
  exact i4P2_radial_weight hK.ne' hN.ne' hp0.ne' hX.ne' hY.ne' eN

/-- Reciprocal substitution at a fixed point of the electron triangle. -/
theorem i4_integral_radial_fiber (V : ℝ → ℝ → ℝ → ℝ → ℝ) {z s : ℝ}
    (hz : z ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    s * (∫ N, i4NSection V (s * (1 - z)) (s * z) N) =
      ∫ p in Ioo (0 : ℝ) 1, i4RadialSection V z s p := by
  let a := s * (1 - z)
  let c := s * z
  let R := s * (z * (1 - z))
  have hs0 := hs.1
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have hR : 0 < R := mul_pos hs0 (mul_pos hz0 hz1)
  have hE : a * c / (a + c) = R := by
    have hS : a + c = s := by dsimp [a, c]; ring
    rw [hS]
    dsimp [a, c, R]
    field_simp
  have h0 : ∀ N ∉ Ioi R, i4NSection V a c N = 0 := by
    intro N hN
    have hp : 0 < a + c := add_pos (mul_pos hs0 hz1) (mul_pos hs0 hz0)
    have h : ¬ a * c < N * (a + c) := by
      rwa [← div_lt_iff₀ hp, hE]
    unfold i4NSection
    rw [ite_eq_right h]
  change s * (∫ N, i4NSection V a c N) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← i4P2_reciprocal_image hR]
  obtain ⟨hd, hi⟩ := i4_reciprocal_data hR
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro p hp
  dsimp only
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (sq_nonneg p)),
    neg_div, neg_neg, smul_eq_mul]
  exact i4_radial_kernel V hz hs hp

/-- The reciprocal substitution preserves integrability of a bounded section. -/
theorem i4_integrableOn_radial_fiber {V : ℝ → ℝ → ℝ → ℝ → ℝ} {z s : ℝ}
    (hz : z ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (h : Integrable (i4NSection V (s * (1 - z)) (s * z))) :
    IntegrableOn (i4RadialSection V z s) (Ioo 0 1) := by
  let R := s * (z * (1 - z))
  have hR : 0 < R := mul_pos hs.1 (mul_pos hz.1 (sub_pos.mpr hz.2))
  obtain ⟨hd, hi⟩ := i4_reciprocal_data hR
  have hn := h.integrableOn (s := Ioi R)
  rw [← i4P2_reciprocal_image hR,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi] at hn
  refine IntegrableOn.congr_fun (hn.const_mul s) ?_ measurableSet_Ioo
  intro p hp
  dsimp only
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (sq_nonneg p)),
    neg_div, neg_neg, smul_eq_mul]
  exact i4_radial_kernel V hz hs hp

/-- Quadratic derivative in unit-cube coordinates, with the reciprocal coordinate innermost. -/
theorem i4P2_RadialClosed :
    iteratedDeriv 2 i4PInt 0 =
      ((∫ z in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1,
        ∫ p in Ioo (0 : ℝ) 1, i4P2RadialClosed z s p : ℝ) : ℂ) := by
  obtain ⟨hI, he⟩ := i4P2_NClosed
  obtain ⟨_, _, h⟩ := i4R_integral_iter hI
  rw [he, h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have e : 1 - s * (1 - z) - (1 - s) = s * z := by ring
  dsimp only
  rw [e]
  exact i4_integral_radial_fiber i4P2SectionValue hz hs

end QED.ThreeLoopE

end
