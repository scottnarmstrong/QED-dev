/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3PhotonEval
import QED.Polylog.Reflection

/-!
# Compact form of the second photon integral

The variable r = δ / (e₁ d₃ + δ) absorbs the square determinant of the
d₁ integration into the Jacobian. Dilogarithm reflection leaves only a single
dilogarithm of the reciprocal of a product of positive affine functions.
-/

public section

open Real Set MeasureTheory QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

private theorem i3e_reflect_primitive {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hk : 0 < a * d - c * b) :
    let k := a * d - c * b
    i3ePhotonPrimitive a c k (a / c) - i3ePhotonPrimitive a c k (b / d) =
      (Li₂ (k / (a * d)) +
        log (a * d / (c * b)) * (2 * log (a / c) + 2 * log b - log d)) / k := by
  intro k
  have hk0 : 0 < k := hk
  let z := c * (b / d) / a
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz1 : 1 - z = k / (a * d) := by
    dsimp [k, z]
    field_simp [ha.ne', hd.ne']
  have hz2 : z ≤ 1 := sub_nonneg.mp (hz1 ▸ (div_pos hk0 (mul_pos ha hd)).le)
  have he := Li₂_add_Li₂_one_sub hz0.le hz2
  rw [← Li₂_one, hz1] at he
  have hlogz : log z = log c + log b - log d - log a := by
    dsimp only [z]
    rw [log_div (mul_pos hc (div_pos hb hd)).ne' ha.ne',
      log_mul hc.ne' (div_pos hb hd).ne', log_div hb.ne' hd.ne']
    ring
  simp only [i3ePhotonPrimitive, show c * (a / c) / a = 1 by field_simp [ha.ne', hc.ne']]
  change _ - ((log k - log a) * log (b / d) + 2 * log (b / d) ^ 2 + Li₂ z) / k = _
  rw [show Li₂ 1 = Li₂ z + Li₂ (k / (a * d)) + log z * log (k / (a * d)) by
      linarith only [he],
    hlogz, log_div hk0.ne' (mul_pos ha hd).ne', log_mul ha.ne' hd.ne',
    log_div ha.ne' hc.ne', log_div hb.ne' hd.ne',
    log_div (mul_pos ha hd).ne' (mul_pos hc hb).ne', log_mul hc.ne' hb.ne', log_mul ha.ne' hd.ne']
  ring

/-- The compact second-photon integrand for 0 < r < 1. -/
@[expose] noncomputable def i3eCompactPhoton (c e1 e3 r : ℝ) : ℝ :=
  let δ := i3VDel c e1 e3
  let g := δ / e1 * (1 - r)
  let A := g + (c + e3) * r
  let B := (c + e1) * g + δ * r
  let C := A + e3 ^ 2 * r
  let D := (c + e1 + e1 ^ 2) * g + (1 + e1 + e3) * δ * r
  Li₂ (δ ^ 2 / (A * D)) +
    log (A * D / (C * B)) * (2 * log (A / C) + 2 * log B - log D - log r)

private theorem i3e_photon_compact_eq {c e1 e3 r : ℝ} (hc : 0 < c) (he1 : 0 < e1)
    (he3 : 0 < e3) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let δ := i3VDel c e1 e3
    let d3 := δ / e1 * (1 - r) / r
    δ / e1 / r ^ 2 * i3eAfterFirstPhoton c e1 d3 e3 =
      i3eCompactPhoton c e1 e3 r / (δ * e1) := by
  intro δ d3
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hd3 : 0 < d3 := by unfold d3; positivity
  let a := d3 + c + e3
  let b := (c + e1) * d3 + δ
  let a' := a + e3 ^ 2
  let b' := (c + e1 + e1 ^ 2) * d3 + (1 + e1 + e3) * δ
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha' : 0 < a' := by unfold a'; positivity
  have hb' : 0 < b' := by unfold b'; positivity
  have hdet : a * b' - a' * b = (e1 * d3 + δ) ^ 2 := by
    dsimp [a, b, a', b', δ, i3VDel]
    ring
  have hk : 0 < a * b' - a' * b := by rw [hdet]; positivity
  have hk' : (e1 * d3 + δ) ^ 2 = δ ^ 2 / r ^ 2 := by
    dsimp only [d3]
    field_simp [he1.ne', hr0.ne']
    ring
  change δ / e1 / r ^ 2 *
    (i3ePhotonPrimitive a a' ((e1 * d3 + δ) ^ 2) (a / a') -
      i3ePhotonPrimitive a a' ((e1 * d3 + δ) ^ 2) (b / b')) = _
  rw [← hdet, i3e_reflect_primitive ha hb ha' hb' hk, hdet, hk']
  have hcompact :
      i3eCompactPhoton c e1 e3 r =
      Li₂ ((δ ^ 2 / r ^ 2) / (a * b')) +
        log (a * b' / (a' * b)) * (2 * log (a / a') + 2 * log b - log b') := by
    have hg : δ / e1 * (1 - r) = r * d3 := by
      dsimp only [d3]
      field_simp [hr0.ne']
    have hA : δ / e1 * (1 - r) + (c + e3) * r = r * a := by
      rw [hg]; dsimp only [a]; ring
    have hB : (c + e1) * (δ / e1 * (1 - r)) + δ * r = r * b := by
      rw [hg]; dsimp only [b]; ring
    have hC : δ / e1 * (1 - r) + (c + e3) * r + e3 ^ 2 * r = r * a' := by
      rw [hA]; dsimp only [a']; ring
    have hD : (c + e1 + e1 ^ 2) * (δ / e1 * (1 - r)) + (1 + e1 + e3) * δ * r =
        r * b' := by
      rw [hg]; dsimp only [b']; ring
    unfold i3eCompactPhoton
    dsimp only
    change Li₂ (δ ^ 2 / ((_ + _) * (_ + _))) + _ = _
    rw [hC, hA, hB, hD]
    have harg : δ ^ 2 / (r * a * (r * b')) = (δ ^ 2 / r ^ 2) / (a * b') := by
      field_simp [hr0.ne', ha.ne', hb'.ne']
    have hratio : r * a * (r * b') / (r * a' * (r * b)) = a * b' / (a' * b) := by
      field_simp [hr0.ne', ha'.ne', hb.ne']
    have hrA : r * a / (r * a') = a / a' := by
      field_simp [hr0.ne', ha'.ne']
    rw [harg, hratio, hrA, log_mul hr0.ne' hb.ne', log_mul hr0.ne' hb'.ne']
    ring
  rw [hcompact]
  field_simp [hδ.ne', he1.ne', hr0.ne']

/-- The remaining photon integral is over a finite interval with affine factors. -/
theorem integral_i3e_photon_d3_compact {c e1 e3 : ℝ} (hc : 0 < c) (he1 : 0 < e1)
    (he3 : 0 < e3) :
    ∫ d3 in Ioi (0 : ℝ), i3eAfterFirstPhoton c e1 d3 e3 =
    (∫ r in Ioo (0 : ℝ) 1, i3eCompactPhoton c e1 e3 r) / (i3VDel c e1 e3 * e1) := by
  let δ := i3VDel c e1 e3
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  let y := fun r : ℝ => δ / e1 / r - δ / e1
  have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt y (-(δ / e1 / r ^ 2)) (Ioo 0 1) r := by
    have h := ((hasDerivAt_inv hr.1.ne').const_mul (δ / e1)).sub_const (δ / e1)
    refine (h.congr_deriv ?_).hasDerivWithinAt.congr_of_mem (fun z _ => ?_) hr
    · ring
    · unfold y; rw [div_eq_mul_inv (δ / e1)]
  have hInj : InjOn y (Ioo 0 1) := by
    intro x hx z hz h
    have h₀ : δ / e1 / x = δ / e1 / z := sub_left_inj.mp h
    rwa [div_eq_div_iff hx.1.ne' hz.1.ne', mul_right_inj' (div_pos hδ he1).ne', eq_comm] at h₀
  have hImg : y '' Ioo 0 1 = Ioi 0 := by
    ext d
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < δ / e1 / r - δ / e1
      refine sub_pos.mpr ((lt_div_iff₀ hr.1).mpr ?_)
      exact mul_lt_of_lt_one_right (div_pos hδ he1) hr.2
    · intro hd
      have hd0 : 0 < d := hd
      have hk := div_pos hδ he1
      refine ⟨(δ / e1) / (d + δ / e1), ⟨div_pos hk (add_pos hd0 hk), ?_⟩, ?_⟩
      · exact (div_lt_one (add_pos hd0 hk)).mpr (lt_add_of_pos_left _ hd0)
      · unfold y; field_simp [hk.ne', (add_pos hd0 hk).ne']; ring
  rw [← hImg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD hInj,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hy : y r = δ / e1 * (1 - r) / r := by
    unfold y; field_simp [hr.1.ne']
  rw [abs_neg, abs_of_pos (div_pos (div_pos hδ he1) (pow_pos hr.1 2)), smul_eq_mul, hy]
  exact i3e_photon_compact_eq hc he1 he3 hr

end QED.ThreeLoopE
