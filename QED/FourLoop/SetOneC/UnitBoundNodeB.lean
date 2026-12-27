/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.UnitBoundNodeA

/-!
# The vertex class of the two-loop density at a point

At a point `(r, b, w)` of the cube, the inner vertex point is `ksUPtB r b` and the integrand of the
vertex class is `ksDYB 1 u (ksUPtB r b) s w`. Its derivative in `s` is
`r leadB w s / u + layerB r b w s u + remB r b w s u` (`hasDerivAt_nodeB`). The integral of `layerB`
over `r` is of order `1/u` and comes from `1 - r` of order `1/u`; `remB` is bounded by a multiple of
`(1 - r) ^ (-3/4) u ^ (-3/2)`, uniformly in `s ≥ 0` (`tail_remB`).
-/

@[expose] public section

open Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.UnitBound

noncomputable section

/-- The shift of the inner loop. -/
def shiftB (r b w : ℝ) : ℝ := (1 - r * b) * (1 - w) + r * (1 - b) * w

/-- The numerator of the quadratic denominator. -/
def numE (r b w : ℝ) : ℝ :=
  16 * (w ^ 2 - 3 * w + 1) + 16 * (4 * w - 3) * shiftB r b w + 16 * shiftB r b w ^ 2

/-- The numerator of the linear denominator. -/
def numH (r b w : ℝ) : ℝ :=
  32 * (shiftB r b w * (shiftB r b w - 1) +
    (1 - r) * (2 * w * shiftB r b w - w - shiftB r b w) + (1 - r) ^ 2 * (w * (w - 1)))

/-- The quotient in `r² numH = -32 b (1 - b) r (2 - r) + r (1 - r) numK`. -/
def numK (r b w : ℝ) : ℝ :=
  32 * r * ((2 * b - 1) * (w - b) + (1 - r) * (w - b) ^ 2 +
    (2 * w * shiftB r b w - w - shiftB r b w) + (1 - r) * (w * (w - 1))) + 64 * hump b

theorem numK_eq (r b w : ℝ) :
    r ^ 2 * numH r b w = -32 * hump b * (r * (2 - r)) + r * (1 - r) * numK r b w := by
  unfold numH numK shiftB hump
  ring

/-- The coefficient of `r / u` in the derivative in `s` of the vertex class. -/
def leadB (w s : ℝ) : ℝ := 16 * hump w ^ 2 / loopA w s

/-- The part of the derivative in `s` of the vertex class that is concentrated near `r = 1`. -/
def layerB (r b w s u : ℝ) : ℝ :=
  16 * hump b ^ 2 * ksDYmax b w * (r * (2 - r) / denQ r (loopA b) s u ^ 2)

/-- The coefficient of the two terms of the simple moment. -/
def coefB (r b w : ℝ) : ℝ := hump w * numH r b w / 2 - 16 * hump w * hump b * r ^ 2

/-- The derivative in `s` of the vertex class without its terms of order `1/u`. -/
def remB (r b w s u : ℝ) : ℝ :=
  -(numE r b w * (hump w / loopA w s)) *
      (ksDYmax b w ^ 2 / (r * (1 - r) * denS r (ksDYmax b w) (loopA b) (loopA w) s u ^ 2)) +
    -coefB r b w * (r * (1 - r) * denL r (ksDYmax b w) (loopA b) (loopA w) s u /
      denQ r (loopA b) s u ^ 2) +
    coefB r b w * (ksDYmax b w /
      (denQ r (loopA b) s u * denS r (ksDYmax b w) (loopA b) (loopA w) s u)) +
    -(16 * hump w * r * (hump w * loopA b s / loopA w s)) *
      (r ^ 2 / (u * denQ r (loopA b) s u)) +
    -(16 * hump w) * (r * (1 - r) * hump w /
      (denQ r (loopA b) s u * denS r (ksDYmax b w) (loopA b) (loopA w) s u)) +
    (-2 * numE r b w * (hump b / loopA b s) +
        numH r b w * (hump b * loopA w s / loopA b s)) *
      (loopA b s * (r ^ 3 * (1 - r) * denL r (ksDYmax b w) (loopA b) (loopA w) s u) /
        denQ r (loopA b) s u ^ 3) +
    (2 * numE r b w * (hump b / loopA b s) -
        numH r b w / 2 * (hump b * loopA w s / loopA b s)) *
      (loopA b s * (r ^ 2 * ksDYmax b w) /
        (denQ r (loopA b) s u ^ 2 * denS r (ksDYmax b w) (loopA b) (loopA w) s u)) +
    numE r b w * hump b * (r * ksDYmax b w ^ 2 /
      ((1 - r) * denQ r (loopA b) s u * denS r (ksDYmax b w) (loopA b) (loopA w) s u ^ 2)) +
    -(hump b * numK r b w / 2) * (r * (1 - r) * ksDYmax b w / denQ r (loopA b) s u ^ 2)

variable {r b w : ℝ}

theorem nodeB (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    Node r (ksDYmax b w) (loopA b) (loopA w) where
  mem := hr
  pos := ksU_ksDYmax_pos hb hw
  le := ksU_ksDYmax_le_one hb
  cont := (continuous_loopA b).continuousOn
  cont' := (continuous_loopA w).continuousOn
  one _ hs := loopA_ge hb hs
  one' _ hs := loopA_ge hw hs

/-! ### The derivative -/

/-- The derivative of the elementary moments along a path of their parameters. -/
theorem hasDerivAt_moments {A c : ℝ → ℝ} {A' c' Y s : ℝ} (m e h g : ℝ)
    (dA : HasDerivAt A A' s) (dc : HasDerivAt c c' s) (hA : 0 < A s) (hc : 0 < c s) (hY : 0 < Y) :
    HasDerivAt (fun s => m * (e * ksDJ2 (A s) (c s) Y 1) + m / 2 * (h * ksDJ1 (A s) (c s) Y 1) +
        g * ksDJ1 (A s) (c s) Y 0)
      (-(m * e * A' * (Y ^ 2 / (A s * (A s + c s * Y) ^ 2))) -
        m * e * c' * (2 * (Real.log ((A s + c s * Y) / A s) / c s ^ 3) -
          2 * (Y / (c s ^ 2 * (A s + c s * Y))) - Y ^ 2 / (c s * (A s + c s * Y) ^ 2)) -
        m / 2 * h * A' * (Real.log ((A s + c s * Y) / A s) / c s ^ 2 -
          Y / (c s * (A s + c s * Y))) -
        m / 2 * h * c' * (Y / c s ^ 2 - 2 * A s * (Real.log ((A s + c s * Y) / A s) / c s ^ 3) +
          A s * (Y / (c s ^ 2 * (A s + c s * Y)))) -
        g * A' * (Y / (A s * (A s + c s * Y))) -
        g * c' * (Real.log ((A s + c s * Y) / A s) / c s ^ 2 -
          Y / (c s * (A s + c s * Y)))) s := by
  have hS : 0 < A s + c s * Y := by positivity
  have dS := dA.fun_add (dc.mul_const Y)
  have dL := (dS.fun_div dA hA.ne').log (div_pos hS hA).ne'
  have d0 := dL.fun_div dc hc.ne'
  have dr := dA.fun_div dc hc.ne'
  have d1 := ((hasDerivAt_const s (Y ^ (0 + 1))).fun_div
    (dc.const_mul (((0 : ℕ) : ℝ) + 1)) (by simpa using hc.ne')).fun_sub (dr.fun_mul d0)
  have d2 := (d0.fun_div dc hc.ne').fun_sub (dr.fun_mul
    ((hasDerivAt_const s Y).fun_div (dA.fun_mul dS) (mul_pos hA hS).ne'))
  have H := (((d2.const_mul e).const_mul m).fun_add ((d1.const_mul h).const_mul (m / 2))).fun_add
    (d0.const_mul g)
  refine H.congr_deriv ?_
  generalize Real.log ((A s + c s * Y) / A s) = L
  push_cast
  field_simp
  ring

/-- The algebra behind `hasDerivAt_nodeB`. -/
theorem nodeB_algebra {r p q u k l a A Y e h K L S : ℝ} (hr : r ≠ 0) (hp : p ≠ 0)
    (hq : q ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hA : A ≠ 0) (hS : S ≠ 0)
    (eq : q = r ^ 2 * a + p * u) (eS : S = A + q / (r * p) * Y)
    (eK : r ^ 2 * h = -32 * l * (r * (2 - r)) + r * p * K) :
    -((r * p)⁻¹ * e * k * (Y ^ 2 / (A * S ^ 2))) -
        (r * p)⁻¹ * e * (r * l / p) * (2 * (L / (q / (r * p)) ^ 3) -
          2 * (Y / ((q / (r * p)) ^ 2 * S)) - Y ^ 2 / (q / (r * p) * S ^ 2)) -
        (r * p)⁻¹ / 2 * h * k * (L / (q / (r * p)) ^ 2 - Y / (q / (r * p) * S)) -
        (r * p)⁻¹ / 2 * h * (r * l / p) * (Y / (q / (r * p)) ^ 2 -
          2 * A * (L / (q / (r * p)) ^ 3) + A * (Y / ((q / (r * p)) ^ 2 * S))) -
        -(16 * k) * k * (Y / (A * S)) -
        -(16 * k) * (r * l / p) * (L / (q / (r * p)) ^ 2 - Y / (q / (r * p) * S)) =
      r * (16 * k ^ 2 / A) / u + 16 * l ^ 2 * Y * (r * (2 - r) / q ^ 2) +
      (-(e * (k / A)) * (Y ^ 2 / (r * p * S ^ 2)) +
        -(k * h / 2 - 16 * k * l * r ^ 2) * (r * p * L / q ^ 2) +
        (k * h / 2 - 16 * k * l * r ^ 2) * (Y / (q * S)) +
        -(16 * k * r * (k * a / A)) * (r ^ 2 / (u * q)) +
        -(16 * k) * (r * p * k / (q * S)) +
        (-2 * e * (l / a) + h * (l * A / a)) * (a * (r ^ 3 * p * L) / q ^ 3) +
        (2 * e * (l / a) - h / 2 * (l * A / a)) * (a * (r ^ 2 * Y) / (q ^ 2 * S)) +
        e * l * (r * Y ^ 2 / (p * q * S ^ 2)) +
        -(l * K / 2) * (r * p * Y / q ^ 2)) := by
  have P2 : (r * p)⁻¹ * (L / (q / (r * p)) ^ 2 - Y / (q / (r * p) * S)) =
      r * p * L / q ^ 2 - Y / (q * S) := by field_simp
  have P3 : (r * p)⁻¹ * (r / p) * (2 * (L / (q / (r * p)) ^ 3) -
      2 * (Y / ((q / (r * p)) ^ 2 * S)) - Y ^ 2 / (q / (r * p) * S ^ 2)) =
      2 * (r ^ 3 * p * L / q ^ 3) - 2 * (r ^ 2 * Y / (q ^ 2 * S)) -
        r * Y ^ 2 / (p * q * S ^ 2) := by field_simp
  have P4 : (r * p)⁻¹ * (r / p) * (Y / (q / (r * p)) ^ 2 -
      2 * A * (L / (q / (r * p)) ^ 3) + A * (Y / ((q / (r * p)) ^ 2 * S))) =
      r ^ 2 * (Y / q ^ 2) - 2 * A * (r ^ 3 * p * L / q ^ 3) + A * (r ^ 2 * Y / (q ^ 2 * S)) := by
    field_simp
  have P5 : Y / (A * S) = r * (1 / A / u) - r * a / A * (r ^ 2 / (u * q)) - r * p / (q * S) := by
    have h1 : 1 / A - 1 / S = q / (r * p) * Y / (A * S) := by
      rw [div_sub_div _ _ hA hS]
      congr 1
      rw [eS]
      ring
    have h2 : Y / (A * S) = r * p / q * (1 / A - 1 / S) := by
      rw [h1]
      field_simp
    have h3 : p / q = 1 / u - r ^ 2 * a / (u * q) := by
      field_simp
      linarith
    calc _ = r * (p / q) / A - r * p / (q * S) := by rw [h2]; ring
      _ = _ := by rw [h3]; ring
  have P6 : r / p * (L / (q / (r * p)) ^ 2 - Y / (q / (r * p) * S)) =
      r ^ 2 * (r * p * L / q ^ 2 - Y / (q * S)) := by field_simp
  have P7 : r ^ 2 * h * (Y / q ^ 2) = -32 * l * Y * (r * (2 - r) / q ^ 2) +
      K * (r * p * Y / q ^ 2) := by
    rw [eK]
    ring
  have Q6 : (-2 * e * (l / a) + h * (l * A / a)) * (a * (r ^ 3 * p * L) / q ^ 3) =
      (-2 * e * l + h * l * A) * (r ^ 3 * p * L / q ^ 3) := by field_simp
  have Q7 : (2 * e * (l / a) - h / 2 * (l * A / a)) * (a * (r ^ 2 * Y) / (q ^ 2 * S)) =
      (2 * e * l - h / 2 * l * A) * (r ^ 2 * Y / (q ^ 2 * S)) := by field_simp
  rw [Q6, Q7]
  linear_combination (-(h * k / 2)) * P2 - e * l * P3 - (h * l / 2) * P4 + 16 * k ^ 2 * P5 +
    16 * k * l * P6 - l / 2 * P7

/-- The slope of the outer denominator in the coordinates of the cube. -/
theorem slope_ptB (hr : r ∈ Ioo (0 : ℝ) 1) (b u s : ℝ) :
    ksDbB 1 u (ksUPtB r b) s = denR r (loopA b) s u := by
  have hr0 := hr.1.ne'
  have hp : 1 - r ≠ 0 := by linarith [hr.2]
  rw [ksU_ksDbB_ptB hr, ksU_ksDbB_zero_ptB hr, ksDA_loopA]
  unfold denR denQ
  field_simp

/-- **The integrand of the vertex class** in the coordinates of the cube. -/
theorem ksDYB_eq (hr : r ∈ Ioo (0 : ℝ) 1) (b w u s : ℝ) :
    ksDYB 1 u (ksUPtB r b) s w =
      (r * (1 - r))⁻¹ * (numE r b w * ksDJ2 (loopA w s) (denR r (loopA b) s u) (ksDYmax b w) 1) +
        (r * (1 - r))⁻¹ / 2 *
          (numH r b w * ksDJ1 (loopA w s) (denR r (loopA b) s u) (ksDYmax b w) 1) +
        -(16 * hump w) * ksDJ1 (loopA w s) (denR r (loopA b) s u) (ksDYmax b w) 0 := by
  have e2 : ksUPtB r b 2 = 1 - r := rfl
  have e1 : ksUPtB r b 1 = r * b := rfl
  have e0 : ksUPtB r b 0 = r * (1 - b) := rfl
  have E0 : ksDEc 1 (ksUPtB r b) w 0 = numE r b w := by
    simp only [ksDEc, ksDcv, ksDc0, e0, e1, Matrix.cons_val_zero]
    unfold numE shiftB
    ring
  have H0 : ksDHc (ksUPtB r b) w 0 = numH r b w := by
    simp only [ksDHc, ksDcv, ksDc0, e0, e1, e2, Matrix.cons_val_zero]
    unfold numH shiftB
    ring
  have z := ksU_ksDc1_ptB (β := b) hr.1.ne'
  have E1 : ksDEc 1 (ksUPtB r b) w 1 = 0 := by simp [ksDEc, ksDcv, z]
  have E2 : ksDEc 1 (ksUPtB r b) w 2 = 0 := by simp [ksDEc, ksDcv, z]
  have H1 : ksDHc (ksUPtB r b) w 1 = 0 := by simp [ksDHc, ksDcv, z]
  have H2 : ksDHc (ksUPtB r b) w 2 = 0 := by simp [ksDHc, ksDcv, z]
  rw [ksDYB, ksU_ksUPtB_beta' hr, E0, E1, E2, H0, H1, H2, ksDA_loopA, slope_ptB hr, e2]
  rw [show (1 - r) * (1 - (1 - r)) = r * (1 - r) by ring,
    show (2 * (r * (1 - r)))⁻¹ = (r * (1 - r))⁻¹ / 2 by rw [mul_inv]; ring]
  unfold hump
  ring

/-- **The derivative of the vertex class at a point.** -/
theorem hasDerivAt_nodeB (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    HasDerivAt (fun s => ksDYB 1 u (ksUPtB r b) s w)
      (r * leadB w s / u + layerB r b w s u + remB r b w s u) s := by
  have n := nodeB hr hb hw
  have hA : 0 < loopA w s := zero_lt_one.trans_le (loopA_ge hw hs)
  have ha : 0 < loopA b s := zero_lt_one.trans_le (loopA_ge hb hs)
  have hq := n.q_pos hs hu
  have hS := n.S_pos hs hu
  have hR := n.R_pos hs hu
  have hr0 := hr.1.ne'
  have hp := n.p_pos.ne'
  have dc : HasDerivAt (fun s => denR r (loopA b) s u) (r * hump b / (1 - r)) s := by
    have := (((hasDerivAt_loopA b s).const_mul (r ^ 2)).add_const ((1 - r) * u)).div_const
      (r * (1 - r))
    refine this.congr_deriv ?_
    field_simp
  have hL : Real.log ((loopA w s + denR r (loopA b) s u * ksDYmax b w) / loopA w s) =
      denL r (ksDYmax b w) (loopA b) (loopA w) s u := by
    rw [denL]
    congr 1
    field_simp
  have H := hasDerivAt_moments (r * (1 - r))⁻¹ (numE r b w) (numH r b w) (-(16 * hump w))
    (hasDerivAt_loopA w s) dc hA hR n.pos
  rw [funext fun s => ksDYB_eq hr b w u s]
  refine H.congr_deriv ?_
  rw [hL]
  exact nodeB_algebra (q := denQ r (loopA b) s u) hr0 hp hq.ne' hu.ne' ha.ne' hA.ne' hS.ne'
    rfl rfl (numK_eq r b w)

/-! ### The bound -/

theorem shiftB_mem (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    0 ≤ shiftB r b w ∧ shiftB r b w ≤ 1 := by
  obtain ⟨r0, r1⟩ := hr
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨w0, w1⟩ := hw
  have h1 : 0 ≤ r * b := by positivity
  have h2 : r * b ≤ 1 := by nlinarith
  have h3 : 0 ≤ r * (1 - b) := mul_nonneg r0.le (by linarith)
  have h4 : r * (1 - b) ≤ 1 := by nlinarith
  unfold shiftB
  constructor
  · have := mul_nonneg (by linarith : 0 ≤ 1 - r * b) (by linarith : 0 ≤ 1 - w)
    have := mul_nonneg h3 w0.le
    linarith
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 - w),
      mul_nonneg (by linarith : 0 ≤ 1 - r * (1 - b)) w0.le]

/-- Bounds on the polynomials that enter the numerators, for arguments in `[0, 1]`. -/
theorem quad_bounds {w t : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    |t * (t - 1)| ≤ 1 ∧ |2 * w * t - w - t| ≤ 2 ∧ |(4 * w - 3) * t| ≤ 3 ∧
      |w ^ 2 - 3 * w + 1| ≤ 1 := by
  obtain ⟨w0, w1⟩ := hw
  obtain ⟨t0, t1⟩ := ht
  have h1 := mul_nonneg w0 t0
  have h2 := mul_nonneg w0 (sub_nonneg.2 t1)
  have h3 := mul_nonneg t0 (sub_nonneg.2 w1)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem numE_bound (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |numE r b w| ≤ 80 := by
  obtain ⟨t0, t1⟩ := shiftB_mem hr hb hw
  obtain ⟨-, -, h3, h4⟩ := quad_bounds ⟨hw.1.le, hw.2.le⟩ ⟨t0, t1⟩
  have h5 : shiftB r b w ^ 2 ≤ 1 := by nlinarith
  have h6 := sq_nonneg (shiftB r b w)
  rw [abs_le] at h3 h4 ⊢
  unfold numE
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem unit_mul {c x B : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : |x| ≤ B) : |c * x| ≤ B := by
  rw [abs_mul, abs_of_nonneg hc]
  exact (mul_le_of_le_one_left (abs_nonneg x) hc1).trans h

theorem numH_bound (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |numH r b w| ≤ 128 := by
  have ht := shiftB_mem hr hb hw
  have p0 : 0 ≤ 1 - r := by linarith [hr.2]
  have p1 : 1 - r ≤ 1 := by linarith [hr.1]
  obtain ⟨h1, h2, -, -⟩ := quad_bounds ⟨hw.1.le, hw.2.le⟩ ht
  obtain ⟨h4, -, -, -⟩ := quad_bounds ⟨hw.1.le, hw.2.le⟩ ⟨hw.1.le, hw.2.le⟩
  have h5 := unit_mul p0 p1 h2
  have h6 := unit_mul (sq_nonneg (1 - r)) (by nlinarith) h4
  rw [abs_le] at h1 h5 h6 ⊢
  unfold numH
  constructor <;> linarith [h1.1, h1.2, h5.1, h5.2, h6.1, h6.2]

theorem numK_bound (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |numK r b w| ≤ 224 := by
  have ht := shiftB_mem hr hb hw
  have p0 : 0 ≤ 1 - r := by linarith [hr.2]
  have p1 : 1 - r ≤ 1 := by linarith [hr.1]
  obtain ⟨-, h2, -, -⟩ := quad_bounds ⟨hw.1.le, hw.2.le⟩ ht
  obtain ⟨h4, -, -, -⟩ := quad_bounds ⟨hw.1.le, hw.2.le⟩ ⟨hw.1.le, hw.2.le⟩
  have h6 := unit_mul p0 p1 h4
  have d1 : |w - b| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2, hb.1, hb.2]
  have d2 : |2 * b - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  have h7 : |(2 * b - 1) * (w - b)| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (2 * b - 1), abs_nonneg (w - b)]
  have h8 : |(1 - r) * (w - b) ^ 2| ≤ 1 :=
    unit_mul p0 p1 (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) d1)
  obtain ⟨k0, k1⟩ := hump_mem hb
  have h9 : |(2 * b - 1) * (w - b) + (1 - r) * (w - b) ^ 2 +
      (2 * w * shiftB r b w - w - shiftB r b w) + (1 - r) * (w * (w - 1))| ≤ 5 := by
    rw [abs_le] at h2 h6 h7 h8 ⊢
    constructor <;> linarith [h2.1, h2.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  have h10 := unit_mul hr.1.le hr.2.le h9
  rw [abs_le] at h10 ⊢
  unfold numK
  constructor <;> linarith [h10.1, h10.2]

theorem hump_le_ksDYmax (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    hump w ≤ ksDYmax b w := by
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨w0, w1⟩ := hw
  have hb' : 0 < 1 - b := by linarith
  refine le_min ?_ ?_
  · rw [le_div_iff₀ b0]
    calc hump w * b = w * ((1 - w) * b) := by unfold hump; ring
      _ ≤ w * 1 := by gcongr; nlinarith
      _ = w := mul_one w
  · rw [le_div_iff₀ hb']
    calc hump w * (1 - b) = (1 - w) * (w * (1 - b)) := by unfold hump; ring
      _ ≤ (1 - w) * 1 := by gcongr; nlinarith
      _ = 1 - w := mul_one _

/-- `w (1 - w) (1 + b (1 - b) s) ≤ 1 + w (1 - w) s`: the ratio of two denominators. -/
theorem ratio_mem (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ hump w * loopA b s / loopA w s ∧ hump w * loopA b s / loopA w s ≤ 1 := by
  have ha := loopA_ge hb hs
  have hA := loopA_ge hw hs
  obtain ⟨k0, k1⟩ := hump_mem hw
  obtain ⟨l0, l1⟩ := hump_mem hb
  refine ⟨by positivity, (div_le_one (by linarith)).2 ?_⟩
  have := mul_le_mul_of_nonneg_left l1 (mul_nonneg k0.le hs)
  unfold loopA
  linarith

theorem hump_div_mem (hb : b ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ hump b / loopA b s ∧ hump b / loopA b s ≤ 1 := by
  have ha := loopA_ge hb hs
  obtain ⟨l0, l1⟩ := hump_mem hb
  exact ⟨by positivity, (div_le_one (by linarith)).2 (l1.trans ha)⟩

theorem coefB_bound (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    |coefB r b w| ≤ 80 := by
  obtain ⟨k0, k1⟩ := hump_mem hw
  obtain ⟨l0, l1⟩ := hump_mem hb
  have h1 := unit_mul k0.le k1 (numH_bound hr hb hw)
  have h2 : hump w * hump b * r ^ 2 ≤ 1 * 1 * 1 := by
    have : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    gcongr
  have h3 : 0 ≤ hump w * hump b * r ^ 2 := by positivity
  rw [abs_le] at h1 ⊢
  unfold coefB
  constructor <;> linarith [h1.1, h1.2]

/-- **The remainder of the vertex class at a point**, uniformly in `s ≥ 0`. -/
theorem tail_remB (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    Tail (2080 * edge r) (remB r b w) := by
  have n := nodeB hr hb hw
  obtain ⟨k0, k1⟩ := hump_mem hw
  obtain ⟨l0, l1⟩ := hump_mem hb
  have bE := numE_bound hr hb hw
  have bH := numH_bound hr hb hw
  have bK := numK_bound hr hb hw
  have bC := coefB_bound hr hb hw
  have cA := (continuous_loopA w).continuousOn (s := Ici 0)
  have ca := (continuous_loopA b).continuousOn (s := Ici 0)
  have nA : ∀ s ∈ Ici (0 : ℝ), loopA w s ≠ 0 := fun s hs =>
    (zero_lt_one.trans_le (loopA_ge hw hs)).ne'
  have na : ∀ s ∈ Ici (0 : ℝ), loopA b s ≠ 0 := fun s hs =>
    (zero_lt_one.trans_le (loopA_ge hb hs)).ne'
  have cl : ContinuousOn (fun s => hump b / loopA b s) (Ici 0) := continuousOn_const.div ca na
  have cr : ContinuousOn (fun s => hump b * loopA w s / loopA b s) (Ici 0) :=
    (continuousOn_const.mul cA).div ca na
  have bl : ∀ s, 0 ≤ s → |numE r b w * (hump b / loopA b s)| ≤ 80 := fun s hs => by
    rw [mul_comm]
    exact unit_mul (hump_div_mem hb hs).1 (hump_div_mem hb hs).2 bE
  have br : ∀ s, 0 ≤ s → |numH r b w * (hump b * loopA w s / loopA b s)| ≤ 128 := fun s hs => by
    rw [mul_comm]
    exact unit_mul (ratio_mem hw hb hs).1 (ratio_mem hw hb hs).2 bH
  have h1 := n.atom₁.coef (c := fun s => -(numE r b w * (hump w / loopA w s))) (K := 80)
    (continuousOn_const.mul (continuousOn_const.div cA nA)).neg fun s hs => by
      rw [abs_neg, mul_comm]
      exact unit_mul (hump_div_mem hw hs).1 (hump_div_mem hw hs).2 bE
  have h2 := n.atom₂.coef (c := fun _ => -coefB r b w) (K := 80) continuousOn_const
    fun s hs => by rwa [abs_neg]
  have h3 := n.atom₃.coef (c := fun _ => coefB r b w) (K := 80) continuousOn_const fun s hs => bC
  have h4 := n.atom₄.coef (c := fun s => -(16 * hump w * r * (hump w * loopA b s / loopA w s)))
    (K := 16) (continuousOn_const.mul ((continuousOn_const.mul ca).div cA nA)).neg fun s hs => by
      obtain ⟨m0, m1⟩ := ratio_mem hb hw hs
      have hr0 := hr.1
      have h0 : 0 ≤ 16 * hump w * r * (hump w * loopA b s / loopA w s) :=
        mul_nonneg (by positivity) m0
      rw [abs_neg, abs_of_nonneg h0]
      have h' : hump w * r * (hump w * loopA b s / loopA w s) ≤ 1 * 1 * 1 := by
        gcongr
        exact hr.2.le
      linarith
  have h5 := (n.atom₅ k0.le (hump_le_ksDYmax hb hw)).coef (c := fun _ => -(16 * hump w)) (K := 16)
    continuousOn_const fun s hs => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith
  have h6 := n.atom₆.coef (c := fun s => -2 * numE r b w * (hump b / loopA b s) +
      numH r b w * (hump b * loopA w s / loopA b s)) (K := 288)
    ((continuousOn_const.mul cl).add (continuousOn_const.mul cr)) fun s hs => by
      have b1 := bl s hs
      have b2 := br s hs
      rw [abs_le] at b1 b2 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have h7 := n.atom₇.coef (c := fun s => 2 * numE r b w * (hump b / loopA b s) -
      numH r b w / 2 * (hump b * loopA w s / loopA b s)) (K := 224)
    ((continuousOn_const.mul cl).sub (continuousOn_const.mul cr)) fun s hs => by
      have b1 := bl s hs
      have b2 := br s hs
      rw [abs_le] at b1 b2 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have h8 := n.atom₈.coef (c := fun _ => numE r b w * hump b) (K := 80) continuousOn_const
    fun s hs => by
      rw [mul_comm]
      exact unit_mul l0.le l1 bE
  have h9 := n.atom₉.coef (c := fun _ => -(hump b * numK r b w / 2)) (K := 112)
    continuousOn_const fun s hs => by
      have := unit_mul l0.le l1 bK
      rw [abs_le] at this
      rw [abs_neg, abs_le]
      constructor <;> linarith [this.1, this.2]
  have h := (((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9
  rw [show 80 * edge r + 80 * (4 * edge r) + 80 * edge r + 16 * edge r + 16 * edge r +
    288 * (4 * edge r) + 224 * edge r + 80 * edge r + 112 * edge r = 2080 * edge r by ring] at h
  exact h

end

end QED.FourLoop.DressedLoop.UnitBound

end
