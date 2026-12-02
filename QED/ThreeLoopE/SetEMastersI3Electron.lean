/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3Period

/-!
# Partial fractions for the remaining electron integral

After the photon integrations, the endpoint differences are multiplied by
rational factors with poles at 0, -q and p. The point p is only needed away
from the coincidence locus already excluded almost everywhere.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The subtracted density with the electron denominators in partial fractions. -/
@[expose] noncomputable def i3eElectronPartialFractions (c e f : ℝ) : ℝ :=
  let δ := i3VDel c e f
  let j := δ / e
  let p := c / e
  let q := c * e / (c + e)
  let A := (j, c + f - j)
  let B := ((c + e) * j, δ - (c + e) * j)
  let C := (j, c + f - j + f ^ 2)
  let D := ((c + e + e ^ 2) * j, (1 + e + f) * δ - (c + e + e ^ 2) * j)
  let R : ℝ × ℝ := (0, 1)
  let N := fun (P Q : ℝ × ℝ) => Q.2 * i3ePhotonQuotient P.1 P.2 Q.1 Q.2
  (c / δ * i3eCompactPhoton c e f 1 -
    (3 * N A A + N B A - 3 * N C A - N R A) / f -
    (-4 * N B B + 3 * N D B + N R B) / (f + q) +
    ((f - p)⁻¹ - f⁻¹) * (-4 * N A C + 4 * N C C - N D C + N R C) +
    ((f - p)⁻¹ - (f + q)⁻¹) * (4 * N B D - 3 * N D D - N R D)) / (c * e)

/-- Partial fractions of the four slopes in the two-photon formula. -/
theorem i3ePhotonLogPeriod_eq_partialFractions {c e f : ℝ} (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hne : c ≠ e * f) :
    i3ePhotonLogPeriod c e f = i3eElectronPartialFractions c e f := by
  let δ := i3VDel c e f
  let j := δ / e
  let p := c / e
  let q := c * e / (c + e)
  let a := c + e + e ^ 2
  have hd : 0 < δ := by unfold δ i3VDel; positivity
  have hce : 0 < c + e := add_pos hc he
  have hq : 0 < q := by unfold q; positivity
  have hfq : 0 < f + q := add_pos hf hq
  have hfp : f - p ≠ 0 := by
    intro h
    apply hne
    have hh := sub_eq_zero.mp h
    change f = c / e at hh
    field_simp [he.ne'] at hh
    linarith only [hh, mul_comm f e]
  have hδeq : δ = (c + e) * (f + q) := by
    dsimp [δ, q, i3VDel]
    field_simp [hce.ne']
    ring
  have hpq : p + q = c * a / (e * (c + e)) := by
    unfold p q a
    field_simp [he.ne', hce.ne']
  have hsA : c + f - j = -(c * f / e) := by
    dsimp [j, δ, i3VDel]
    field_simp [he.ne']
    ring
  have hsB : δ - (c + e) * j = -(c * δ / e) := by
    unfold j
    field_simp [he.ne']
    ring
  have hsC : c + f - j + f ^ 2 = f * (f - p) := by
    rw [hsA]
    unfold p
    ring
  have hsD : (1 + e + f) * δ - a * j = δ * (f - p) := by
    unfold a j p
    field_simp [he.ne']
    ring
  have hA : c * j / δ / (c + f - j) = -f⁻¹ := by
    rw [hsA]
    unfold j
    field_simp [hc.ne', he.ne', hf.ne', hd.ne']
  have hB : c * ((c + e) * j) / δ / (δ - (c + e) * j) = -(f + q)⁻¹ := by
    rw [hsB]
    unfold j
    rw [hδeq]
    field_simp [hc.ne', he.ne', hce.ne', hfq.ne']
  have hC : c * j / δ / (c + f - j + f ^ 2) = (f - p)⁻¹ - f⁻¹ := by
    rw [hsC]
    unfold j
    field_simp [he.ne', hd.ne', hf.ne', hfp]
    simp only [p]
    field_simp [he.ne']
    ring
  have hD : c * (a * j) / δ / ((1 + e + f) * δ - a * j) = (f - p)⁻¹ - (f + q)⁻¹ := by
    rw [hsD]
    unfold j
    rw [hδeq]
    field_simp [he.ne', hce.ne', hfq.ne', hfp]
    have hh := (eq_div_iff (mul_pos he hce).ne').1 hpq
    rw [show f + q - (f - p) = p + q by ring, ← hh]
    ring
  have ha0 : c + f - j ≠ 0 := by
    rw [hsA]
    exact neg_ne_zero.mpr (div_pos (mul_pos hc hf) he).ne'
  have hb0 : δ - (c + e) * j ≠ 0 := by
    rw [hsB]
    exact neg_ne_zero.mpr (div_pos (mul_pos hc hd) he).ne'
  have hc0 : c + f - j + f ^ 2 ≠ 0 := by rw [hsC]; exact mul_ne_zero hf.ne' hfp
  have hd0 : (1 + e + f) * δ - a * j ≠ 0 := by rw [hsD]; exact mul_ne_zero hd.ne' hfp
  let A := (j, c + f - j)
  let B := ((c + e) * j, δ - (c + e) * j)
  let C := (j, c + f - j + f ^ 2)
  let D := (a * j, (1 + e + f) * δ - a * j)
  let R : ℝ × ℝ := (0, 1)
  let Q := fun (P T : ℝ × ℝ) => i3ePhotonQuotient P.1 P.2 T.1 T.2
  let u := 3 * Q A A + Q B A - 3 * Q C A - Q R A
  let v := -4 * Q B B + 3 * Q D B + Q R B
  let w := -4 * Q A C + 4 * Q C C - Q D C + Q R C
  let t := 4 * Q B D - 3 * Q D D - Q R D
  have hL : i3ePhotonLogPeriod c e f =
      (i3eCompactPhoton c e f 1 + A.1 * u + B.1 * v + C.1 * w + D.1 * t) / (δ * e) := by
    dsimp [i3ePhotonLogPeriod, A, B, C, D, Q, R, u, v, w, t, a, j, δ]
    ring
  have hR : i3eElectronPartialFractions c e f =
      (c / δ * i3eCompactPhoton c e f 1 +
        (-f⁻¹) * (A.2 * u) + (-(f + q)⁻¹) * (B.2 * v) +
        ((f - p)⁻¹ - f⁻¹) * (C.2 * w) +
        ((f - p)⁻¹ - (f + q)⁻¹) * (D.2 * t)) / (c * e) := by
    dsimp [i3eElectronPartialFractions, A, B, C, D, Q, R, u, v, w, t, a, j, δ, p, q]
    ring
  rw [hL, hR, ← hA, ← hB, ← hC, ← hD]
  change _ = (c / δ * i3eCompactPhoton c e f 1 +
      (c * A.1 / δ / A.2) * (A.2 * u) +
      (c * B.1 / δ / B.2) * (B.2 * v) +
      (c * C.1 / δ / C.2) * (C.2 * w) +
      (c * D.1 / δ / D.2) * (D.2 * t)) / (c * e)
  field_simp [hc.ne', he.ne', hd.ne', show A.2 ≠ 0 from ha0, show B.2 ≠ 0 from hb0,
    show C.2 ≠ 0 from hc0, show D.2 ≠ 0 from hd0]

private theorem ae_i3eElectron_partial_fractions :
    (fun z : ℝ × ℝ × ℝ => i3ePhotonLogPeriod (z.1 * (1 - z.1)) z.2.1 z.2.2)
      =ᵐ[volume.restrict i3eElectronDom]
    (fun z => i3eElectronPartialFractions (z.1 * (1 - z.1)) z.2.1 z.2.2) := by
  have hd : MeasurableSet i3eElectronDom :=
    measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) hd, ae_i3eElectron_noncoincident] with z hz hne
  exact i3ePhotonLogPeriod_eq_partialFractions
    (mul_pos hz.1.1 (sub_pos.mpr hz.1.2)) hz.2.1 hz.2.2 hne

/-- The combined expression is integrable, including the removable coincidence. -/
theorem integrableOn_i3eElectronPartialFractions :
    IntegrableOn (fun z => i3eElectronPartialFractions (z.1 * (1 - z.1)) z.2.1 z.2.2)
      i3eElectronDom :=
  integrableOn_i3ePhotonLogPeriod.congr ae_i3eElectron_partial_fractions

/-- The derivative reduced to the electron partial fractions. -/
theorem deriv_setDI3F_zero_eq_partialFractions :
    deriv setDI3F 0 = 2 * (π : ℂ) ^ 4 / 15 +
      ((∫ z in i3eElectronDom,
        i3eElectronPartialFractions (z.1 * (1 - z.1)) z.2.1 z.2.2) : ℝ) / 2 := by
  rw [deriv_setDI3F_zero_eq_log_period, integral_congr_ae ae_i3eElectron_partial_fractions]

end QED.ThreeLoopE
