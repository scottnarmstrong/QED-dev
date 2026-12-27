/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenCounter
public import QED.FourLoop.SetFour.OpenPhotonSize
public import QED.FourLoop.SetFour.OpenPhotonSelf

/-!
# Group IV(c): the renormalized self-energies at a large photon parameter

The self-energy of an electron with the denominator `D`, minus the mass shift, is given by two
integrals over one electron parameter `b`. For a photon parameter `s ≥ 1` and `0 ≤ Re D`:

* `selfB_bound`, `selfF_bound`: both are at most a constant times `s ^ (-3 / 2)`;
* `selfF_linear`: the coefficient of the double pole is at most a constant times `|D| / s`;
* `selfF_mixed`: hence it is at most a constant times
  `|D| (min 1 |D|) ^ (-1 / 8) s ^ (-17 / 16)`, which is integrable at large `s`;
* `selfEnergy_large`: the resulting bound of the two self-energy places of the inner photon.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator
open QED.TotalProof.Lbl (pauliE electronDen electronLine sqE_nonneg)
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.OpenPhoton

/-! ### Elementary bounds -/

theorem gauss_half_le {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    Real.exp (-(b ^ 2 / (s + b))) ≤ waveMajor s b :=
  (Real.exp_le_exp.mpr (by linarith [(slack_le hs hb).1])).trans (exp_half_le hs hb)

theorem linear_gauss_le {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    b * Real.exp (-(b ^ 2 / (s + b))) ≤ √(s + b) * waveMajor s b := by
  have hu : 0 < s + b := add_pos hs hb
  have hq := Real.sq_sqrt hu.le
  have hq0 := Real.sqrt_pos.mpr hu
  set z := b ^ 2 / (s + b) with hz
  have h1 : b ≤ √(s + b) * (1 + z / 2) := by
    have e : √(s + b) * (1 + z / 2) - b = ((√(s + b) - b) ^ 2 + √(s + b) ^ 2) /
        (2 * √(s + b)) := by
      rw [hz]; nth_rewrite 2 [← hq]; field_simp; ring
    have : 0 ≤ √(s + b) * (1 + z / 2) - b := by rw [e]; positivity
    linarith
  have h2 : (1 + z / 2) * Real.exp (-(z / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (z / 2)]
  have e : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
    rw [← Real.exp_add]; ring_nf
  calc _ ≤ √(s + b) * (1 + z / 2) * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = √(s + b) * ((1 + z / 2) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by rw [e]; ring
    _ ≤ √(s + b) * 1 * Real.exp (-(z / 2)) := by gcongr
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (exp_half_le hs hb) hq0.le

theorem norm_exp_shift_le {D : ℂ} (hD : 0 ≤ D.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (-(x : ℂ) * D)‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, neg_re, re_ofReal_mul]
  linarith [mul_nonneg hx hD]

theorem norm_exp_sub_one_le {z : ℂ} (hz : z.re ≤ 0) : ‖cexp z - 1‖ ≤ ‖z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := cexp) (C := 1)
    (s := {z : ℂ | z.re ≤ 0}) (fun x _ => differentiableAt_exp)
    (fun x (hx : x.re ≤ 0) => by
      rw [Complex.deriv_exp, norm_exp]; exact Real.exp_le_one_iff.mpr hx)
    (convex_halfSpace_re_le 0) (x := 0) (y := z) (by simp) hz
  simpa using h

/-! ### The three bounds -/

private theorem integral_bound {s A : ℝ} (h1 : 1 ≤ s) (hA : 0 ≤ A) {g : ℝ → ℂ}
    (h : ∀ b : ℝ, 0 < b → ‖g b‖ ≤ A * waveMajor s b) :
    ‖∫ b in Ioi (0 : ℝ), g b‖ ≤ A * (6 * √s) := by
  refine (norm_integral_le_of_norm_le ((waveMajor_integrable (one_pos.trans_le h1)).const_mul A)
    ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb using h b hb
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (waveMajor_integral_le h1) hA

private theorem sqrt_div {s : ℝ} (hs : 0 < s) : 1 / s ^ 2 * √s = s ^ (-(3 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
  norm_num

/-- The coefficient of the single pole. -/
theorem selfB_bound {s : ℝ} (h1 : 1 ≤ s) {D : ℂ} (hD : 0 ≤ D.re) :
    ‖∫ b in Ioi (0 : ℝ), ((s / (s + b) ^ 3 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) *
      cexp (-((b * s / (s + b) : ℝ) : ℂ) * D)‖ ≤ 6 * s ^ (-(3 / 2) : ℝ) := by
  have hs : 0 < s := one_pos.trans_le h1
  refine (integral_bound h1 (A := 1 / s ^ 2) (by positivity) fun b hb => ?_).trans_eq ?_
  · have hu : 0 < s + b := add_pos hs hb
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) (norm_exp_shift_le hD (by positivity))).trans ?_
    refine mul_le_mul ?_ (gauss_half_le hs hb) (Real.exp_pos _).le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : s ^ 3 ≤ (s + b) ^ 3 := pow_le_pow_left₀ hs.le (by linarith) 3
    linarith
  · rw [← sqrt_div hs]; ring

private theorem kernel_le {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    (2 * s + 4 * b) / (s + b) ^ 3 ≤ 4 / (s + b) ^ 2 := by
  have hu : 0 < s + b := add_pos hs hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hu 2, mul_pos (pow_pos hu 2) hs]

/-- The coefficient of the double pole. -/
theorem selfF_bound {s : ℝ} (h1 : 1 ≤ s) {D : ℂ} (hD : 0 ≤ D.re) :
    ‖∫ b in Ioi (0 : ℝ), (((2 * s + 4 * b) / (s + b) ^ 3 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) *
      (cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1)‖ ≤ 48 * s ^ (-(3 / 2) : ℝ) := by
  have hs : 0 < s := one_pos.trans_le h1
  refine (integral_bound h1 (A := 8 * (1 / s ^ 2)) (by positivity) fun b hb => ?_).trans_eq ?_
  · have hu : 0 < s + b := add_pos hs hb
    have h2 : ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [norm_exp_shift_le hD (x := b * s / (s + b)) (by positivity)]
    have h3 : (2 * s + 4 * b) / (s + b) ^ 3 ≤ 4 * (1 / s ^ 2) := by
      refine (kernel_le hs hb).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hs.le (by linarith) 2)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 4 * (1 / s ^ 2) * waveMajor s b * 2 := by
          refine mul_le_mul (mul_le_mul h3 (gauss_half_le hs hb) (Real.exp_pos _).le
            (by positivity)) h2 (norm_nonneg _) ?_
          have := (Real.exp_pos _).le.trans (gauss_half_le hs hb)
          positivity
      _ = _ := by ring
  · rw [← sqrt_div hs]; ring

/-- The coefficient of the double pole vanishes with the denominator. -/
theorem selfF_linear {s : ℝ} (h1 : 1 ≤ s) {D : ℂ} (hD : 0 ≤ D.re) :
    ‖∫ b in Ioi (0 : ℝ), (((2 * s + 4 * b) / (s + b) ^ 3 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) *
      (cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1)‖ ≤ 24 * (‖D‖ / s) := by
  have hs : 0 < s := one_pos.trans_le h1
  have hq := Real.sq_sqrt hs.le
  have hq0 := Real.sqrt_pos.mpr hs
  refine (integral_bound h1 (A := 4 * ‖D‖ / (s * √s)) (by positivity) fun b hb => ?_).trans_eq ?_
  · have hu : 0 < s + b := add_pos hs hb
    have hv := Real.sq_sqrt hu.le
    have hv0 := Real.sqrt_pos.mpr hu
    have hw := (Real.exp_pos _).le.trans (gauss_half_le hs hb)
    have h2 : ‖cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1‖ ≤ b * s / (s + b) * ‖D‖ := by
      have hx : 0 ≤ b * s / (s + b) := by positivity
      refine (norm_exp_sub_one_le ?_).trans_eq ?_
      · simp only [neg_mul, neg_re, re_ofReal_mul]
        linarith [mul_nonneg hx hD]
      · rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx]
    have h4 : 4 / (s + b) ^ 2 * (s / (s + b)) * √(s + b) ≤ 4 / (s * √s) := by
      have h5 : s / (s + b) ≤ 1 := (div_le_one hu).mpr (by linarith)
      have h6 : √s ≤ √(s + b) := Real.sqrt_le_sqrt (by linarith)
      calc _ ≤ 4 / (s + b) ^ 2 * 1 * √(s + b) := by gcongr
        _ = 4 / ((s + b) * √(s + b)) := by
          rw [mul_one, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination 4 * (s + b) * hv
        _ ≤ _ := by gcongr; linarith
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 4 / (s + b) ^ 2 * Real.exp (-(b ^ 2 / (s + b))) * (b * s / (s + b) * ‖D‖) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (kernel_le hs hb) (Real.exp_pos _).le) h2
            (norm_nonneg _) (by positivity)
      _ = 4 / (s + b) ^ 2 * (s / (s + b)) * ‖D‖ * (b * Real.exp (-(b ^ 2 / (s + b)))) := by ring
      _ ≤ 4 / (s + b) ^ 2 * (s / (s + b)) * ‖D‖ * (√(s + b) * waveMajor s b) := by
          exact mul_le_mul_of_nonneg_left (linear_gauss_le hs hb) (by positivity)
      _ = 4 / (s + b) ^ 2 * (s / (s + b)) * √(s + b) * (‖D‖ * waveMajor s b) := by ring
      _ ≤ 4 / (s * √s) * (‖D‖ * waveMajor s b) := by gcongr
      _ = _ := by ring
  · field_simp
    ring

/-! ### The two bounds together -/

/-- Between the two bounds, for a small denominator. -/
theorem power_mixed {s d x C : ℝ} (h1 : 1 ≤ s) (hd : 0 < d) (hx : 0 ≤ x)
    (ha : x ≤ C * s ^ (-(3 / 2) : ℝ)) (hb : x ≤ C * (d / s)) :
    x ≤ C * (d * (min 1 d) ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)) := by
  have hs : 0 < s := one_pos.trans_le h1
  have hC : 0 ≤ C := by
    by_contra h
    have : C * (d / s) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    linarith
  rcases le_total 1 d with h | h
  · rw [min_eq_left h, Real.one_rpow, mul_one]
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ hC)
    calc _ ≤ s ^ (-(17 / 16) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h
  · rw [min_eq_right h]
    have h2 : x = x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]; norm_num
    have e : (C * s ^ (-(3 / 2) : ℝ)) ^ (1 / 8 : ℝ) * (C * (d / s)) ^ (7 / 8 : ℝ) =
        C * (d * d ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)) := by
      rw [Real.mul_rpow hC (by positivity), Real.mul_rpow hC (by positivity), div_eq_mul_inv d s,
        Real.mul_rpow hd.le (by positivity), Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
        ← Real.rpow_mul hs.le]
      have c1 : C ^ (1 / 8 : ℝ) * C ^ (7 / 8 : ℝ) = C := by
        rw [← Real.rpow_add_of_nonneg hC (by norm_num) (by norm_num)]; norm_num
      have c2 : d * d ^ (-(1 / 8) : ℝ) = d ^ (7 / 8 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one d]
        rw [← Real.rpow_add hd]; norm_num
      have c3 : s ^ (-(3 / 2) * (1 / 8) : ℝ) * s ^ (-(7 / 8) : ℝ) = s ^ (-(17 / 16) : ℝ) := by
        rw [← Real.rpow_add hs]; norm_num
      rw [c2, ← c3]
      nth_rewrite 3 [← c1]
      ring
    rw [← e, h2]
    exact mul_le_mul (Real.rpow_le_rpow hx ha (by norm_num))
      (Real.rpow_le_rpow hx hb (by norm_num)) (by positivity) (by positivity)

/-- The coefficient of the double pole, with one power of the denominator and an integrable power
of the photon parameter. -/
theorem selfF_mixed {s : ℝ} (h1 : 1 ≤ s) {D : ℂ} (hD : 0 ≤ D.re) (h0 : D ≠ 0) :
    ‖∫ b in Ioi (0 : ℝ), (((2 * s + 4 * b) / (s + b) ^ 3 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) *
      (cexp (-((b * s / (s + b) : ℝ) : ℂ) * D) - 1)‖ ≤
        48 * (‖D‖ * (min 1 ‖D‖) ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)) := by
  have hs : 0 < s := one_pos.trans_le h1
  refine power_mixed h1 (norm_pos_iff.2 h0) (norm_nonneg _) (selfF_bound h1 hD)
    ((selfF_linear h1 hD).trans ?_)
  have : 0 ≤ ‖D‖ / s := by positivity
  linarith

/-! ### One segment -/

/-- The two coefficients with a double pole that is reduced to a single one. Here `L` is the line,
`W` the line without the propagator `D`, and `m` the infrared scale. -/
theorem segment_bound {s m A Z W₀ : ℝ} (h1 : 1 ≤ s) {D F B L W : ℂ} (h0 : D ≠ 0) (hm : 0 < m)
    (hm1 : m ≤ min 1 ‖D‖) (hA : 0 ≤ A)
    (hF : ‖F‖ ≤ A * s ^ (-(3 / 2) : ℝ))
    (hF' : ‖F‖ ≤ A * (‖D‖ * (min 1 ‖D‖) ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)))
    (hB : ‖B‖ ≤ A * s ^ (-(3 / 2) : ℝ)) (hL : ‖L‖ ≤ Z) (hW : ‖W‖ ≤ W₀)
    (hWZ : W₀ / ‖D‖ ≤ Z) :
    ‖F * (D⁻¹ * (2 * L - W)) + B * L‖ ≤
      4 * A * (Z * m ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)) := by
  have hs : 0 < s := one_pos.trans_le h1
  have hd : 0 < ‖D‖ := norm_pos_iff.2 h0
  have p1 : (min 1 ‖D‖) ^ (-(1 / 8) : ℝ) ≤ m ^ (-(1 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hm hm1 (by norm_num)
  have p2 : 1 ≤ m ^ (-(1 / 8) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm (hm1.trans (min_le_left _ _)) (by norm_num)
  have p3 : s ^ (-(3 / 2) : ℝ) ≤ m ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) p2)
  set X := m ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have e : F * (D⁻¹ * (2 * L - W)) + B * L = 2 * (F * D⁻¹) * L - F * (W * D⁻¹) + B * L := by ring
  have t1 : ‖2 * (F * D⁻¹) * L‖ ≤ 2 * (A * X) * Z := by
    have : ‖F * D⁻¹‖ ≤ A * X := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hd]
      refine hF'.trans ?_
      calc _ ≤ A * (‖D‖ * m ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)) := by gcongr
        _ = _ := by rw [hX]; ring
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    gcongr
  have t2 : ‖F * (W * D⁻¹)‖ ≤ A * X * Z := by
    rw [norm_mul]
    refine mul_le_mul (hF.trans (by gcongr)) ?_ (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hW hd.le).trans hWZ
  have t3 : ‖B * L‖ ≤ A * X * Z := by
    rw [norm_mul]
    exact mul_le_mul (hB.trans (by gcongr)) hL (norm_nonneg _) (by positivity)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  calc _ ≤ 2 * (A * X) * Z + A * X * Z + A * X * Z := by linarith
    _ = _ := by rw [hX]; ring

/-! ### The two places of the inner photon -/

/-- The line without an inner photon, and with one inner segment left out. -/
private theorem words_le : ∃ P : ℝ, 0 ≤ P ∧ ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ,
    ‖electronLine 1 k₁ k₃ a u ρ‖ ≤ P * lineSize k₁ k₃ ∧
    ‖cutOne k₃ a u ρ‖ ≤ P * ((1 + ‖k₃‖) / ‖electronDen 1 k₃‖) ∧
    ‖cutTwo k₁ a u ρ‖ ≤ P * ((1 + ‖k₁‖) / ‖electronDen 1 k₁‖) := by
  obtain ⟨C, hC, hp⟩ := exists_pauli_bound
  refine ⟨900 * C, by positivity, fun k₁ k₃ h₁ h₃ a u ρ => ?_⟩
  have s₁ (k : E4) (hk : k ≠ 0) : ‖lineProp k‖ ≤ 15 * ((1 + ‖k‖) / ‖electronDen 1 k‖) := by
    linarith [norm_lineProp k, propSize_le hk]
  have hn (k : E4) : 0 ≤ (1 + ‖k‖) / ‖electronDen 1 k‖ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : electronLine 1 k₁ k₃ a u ρ = lineWord ![1, lineProp k₁, lineProp k₃, 1] a u ρ := by
      simp [electronLine_eq, lineWord]
    rw [e]
    refine (lineWord_le hp _ a u ρ).trans ?_
    simp only [Fin.prod_univ_four, Matrix.cons_val, norm_one, one_mul, mul_one]
    calc _ ≤ 4 * C * ((15 * ((1 + ‖k₁‖) / ‖electronDen 1 k₁‖)) *
          (15 * ((1 + ‖k₃‖) / ‖electronDen 1 k₃‖))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (s₁ k₁ h₁) (s₁ k₃ h₃) (norm_nonneg _) (by positivity)
      _ = _ := by rw [lineSize, mul_div_mul_comm]; ring
  · have e : cutOne k₃ a u ρ = lineWord ![1, 1, lineProp k₃, 1] a u ρ := by
      simp [cutOne, lineWord]
    rw [e]
    refine (lineWord_le hp _ a u ρ).trans ?_
    simp only [Fin.prod_univ_four, Matrix.cons_val, norm_one, one_mul, mul_one]
    refine (mul_le_mul_of_nonneg_left (s₁ k₃ h₃) (by positivity)).trans ?_
    linarith [mul_nonneg hC (hn k₃)]
  · have e : cutTwo k₁ a u ρ = lineWord ![1, lineProp k₁, 1, 1] a u ρ := by
      simp [cutTwo, lineWord]
    rw [e]
    refine (lineWord_le hp _ a u ρ).trans ?_
    simp only [Fin.prod_univ_four, Matrix.cons_val, norm_one, one_mul, mul_one]
    refine (mul_le_mul_of_nonneg_left (s₁ k₁ h₁) (by positivity)).trans ?_
    linarith [mul_nonneg hC (hn k₁)]

private theorem coefficients_le {s : ℝ} (h1 : 1 ≤ s) {k : E4} (hk : k ≠ 0) :
    ‖selfF s (electronDen 1 k)‖ ≤ 12 * s ^ (-(3 / 2) : ℝ) ∧
    ‖selfF s (electronDen 1 k)‖ ≤ 12 * (‖electronDen 1 k‖ *
      (min 1 ‖electronDen 1 k‖) ^ (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ)) ∧
    ‖selfB s (electronDen 1 k)‖ ≤ 12 * s ^ (-(3 / 2) : ℝ) := by
  have hD : 0 ≤ (electronDen 1 k).re := by rw [electronDen_re]; exact sqE_nonneg k
  have hs : 0 < s := one_pos.trans_le h1
  have hp : 0 < s ^ (-(3 / 2) : ℝ) := by positivity
  have n4 : ‖-(1 / 4 : ℂ)‖ = 1 / 4 := by simp
  have n2 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [selfF, norm_mul, n4]; linarith [selfF_bound h1 hD]
  · rw [selfF, norm_mul, n4]; linarith [selfF_mixed h1 hD (electronDen_ne hk)]
  · rw [selfB, norm_mul, n2]; linarith [selfB_bound h1 hD]

/-- **The two self-energies with the mass shift at a large photon parameter.** The double poles
cancel up to an eighth of a power, and the bound is integrable in `s`. -/
theorem selfEnergy_large : ∃ C : ℝ, ∀ k₁ k₃ : E4, k₁ ≠ 0 → k₃ ≠ 0 → ∀ a u ρ, ∀ s : ℝ, 1 ≤ s →
    ‖chordLine s (1, 1) k₁ k₃ a u ρ + chordLine s (2, 2) k₁ k₃ a u ρ -
      massOne s * massLine k₁ k₃ a u ρ‖ ≤
        C * lineSize k₁ k₃ * (min 1 ‖electronDen 1 k₁‖ * min 1 ‖electronDen 1 k₃‖) ^
          (-(1 / 8) : ℝ) * s ^ (-(17 / 16) : ℝ) := by
  obtain ⟨P, hP, hw⟩ := words_le
  refine ⟨96 * P, fun k₁ k₃ h₁ h₃ a u ρ s h1 => ?_⟩
  have hs : 0 < s := one_pos.trans_le h1
  obtain ⟨hL, hW₁, hW₂⟩ := hw k₁ k₃ h₁ h₃ a u ρ
  obtain ⟨f₁, g₁, b₁⟩ := coefficients_le h1 h₁
  obtain ⟨f₃, g₃, b₃⟩ := coefficients_le h1 h₃
  have d₁ := den_pos h₁
  have d₃ := den_pos h₃
  have m₁ : 0 < min 1 ‖electronDen 1 k₁‖ := lt_min one_pos d₁
  have m₃ : 0 < min 1 ‖electronDen 1 k₃‖ := lt_min one_pos d₃
  have t₁ := segment_bound h1 (electronDen_ne h₁) (mul_pos m₁ m₃)
    (mul_le_of_le_one_right m₁.le (min_le_left _ _)) (by norm_num) f₁ g₁ b₁ hL hW₁ (by
      rw [lineSize, mul_div_assoc, div_div, mul_comm ‖electronDen 1 k₃‖]
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg k₁]))
  have t₃ := segment_bound h1 (electronDen_ne h₃) (mul_pos m₁ m₃)
    (mul_le_of_le_one_left m₃.le (min_le_left _ _)) (by norm_num) f₃ g₃ b₃ hL hW₂ (by
      rw [lineSize, mul_div_assoc, div_div]
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg k₃]))
  rw [← massPart_one h₁, ← selfEnergy_one hs h₁] at t₁
  rw [← massPart_two k₁ h₃, ← selfEnergy_two hs k₁ h₃] at t₃
  rw [massLine_eq, mul_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add t₁ t₃).trans_eq ?_)
  ring

end QED.FourLoop.OpenPhoton

end
