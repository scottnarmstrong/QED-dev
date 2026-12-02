/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3IdentifyI13Uniform
public import QED.ThreeLoopD.SetDMastersI13RemAnalytic

/-!
# Integrable subtraction for the I₁₃ radial integral on the positive strip

The terms of the squared bubble weight that can fail to be integrable
are integrated as explicit powers. The residual is locally dominated by
the inverse square of the radial variable.
-/

@[expose] public section

open Complex MeasureTheory Set Topology QED.DimReg

namespace QED.ThreeLoopD

/-- The six powers removed from the radial integrand. -/
noncomputable def i13AsymStrip (ε : ℂ) (t : ℝ) : ℂ :=
  i13Al0Strip ε ^ 2 * (t : ℂ) ^ (1 - 3 * ε) + 2 * i13Al0Strip ε * i13Al1 ε * (t : ℂ) ^ (-3 * ε) +
    2 * i13Al0Strip ε * i13Be0 ε * (t : ℂ) ^ (-2 * ε) +
    (i13Al1 ε ^ 2 + 2 * i13Al0Strip ε * i13Al2 ε) * (t : ℂ) ^ (-1 - 3 * ε) +
    2 * (i13Al1 ε * i13Be0 ε + i13Al0Strip ε * i13Be1 ε) * (t : ℂ) ^ (-1 - 2 * ε) +
    i13Be0 ε ^ 2 * (t : ℂ) ^ (-1 - ε)

/-- The continued integrals `∫₁^∞` of the six terms of `QED.ThreeLoopD.i13AsymStrip`,
`∫₁^∞ t ^ a dt = -1/(a + 1)`. -/
noncomputable def i13TailStrip (ε : ℂ) : ℂ :=
  i13Al0Strip ε ^ 2 / (3 * ε - 2) - 2 * i13Al0Strip ε * i13Al1 ε / (1 - 3 * ε) -
    2 * i13Al0Strip ε * i13Be0 ε / (1 - 2 * ε) +
    (i13Al1 ε ^ 2 + 2 * i13Al0Strip ε * i13Al2 ε) / (3 * ε) +
    2 * (i13Al1 ε * i13Be0 ε + i13Al0Strip ε * i13Be1 ε) / (2 * ε) + i13Be0 ε ^ 2 / ε

/-- The subtracted radial integrand on the positive strip. -/
noncomputable def i13RemInt2Strip (t : ℝ) (ε : ℂ) : ℂ :=
  (t : ℂ) ^ (1 - ε) * i13Bub ε t ^ 2 - i13AsymStrip ε t

theorem i13RemInt2Strip_eq_old {ε : ℂ} (h : 1 - 2 * ε ≠ 0) (t : ℝ) :
    i13RemInt2Strip t ε = i13RemInt2 t ε := by
  simp only [i13RemInt2Strip, i13RemInt2, i13AsymStrip, i13Asym, i13Al0Strip_eq h]

theorem i13RemInt2Strip_eq {t : ℝ} (ht : 0 < t) (ε : ℂ) :
    i13RemInt2Strip t ε = t * (t : ℂ) ^ (-ε) * (i13Bub ε t - i13BubAsymStrip ε t) *
        (i13Bub ε t + i13BubAsymStrip ε t) +
      (t : ℂ) ^ (-ε) * (2 * (i13Al1 ε * (t : ℂ) ^ (-ε) + i13Be0 ε) *
        (i13Al2 ε * (t : ℂ) ^ (-ε) + i13Be1 ε) / t ^ 2 +
        (i13Al2 ε * (t : ℂ) ^ (-ε) + i13Be1 ε) ^ 2 / t ^ 3) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have c1 := i13_cpow_lin ht 1 1 ε
  have c2 := i13_cpow_lin ht 1 3 ε
  have c3 := i13_cpow_lin ht 0 3 ε
  have c4 := i13_cpow_lin ht 0 2 ε
  have c5 := i13_cpow_lin ht (-1) 3 ε
  have c6 := i13_cpow_lin ht (-1) 2 ε
  have c7 := i13_cpow_lin ht (-1) 1 ε
  simp only [cpow_one, cpow_zero, cpow_neg_one, Nat.cast_one, Nat.cast_ofNat, one_mul,
    pow_one] at c1 c2 c3 c4 c5 c6 c7
  unfold i13RemInt2Strip i13AsymStrip i13BubAsymStrip
  rw [show 1 - ε = 1 + -ε by ring, c1, show 1 - 3 * ε = 1 + 3 * -ε by ring, c2,
    show -3 * ε = 0 + 3 * -ε by ring, c3, show -2 * ε = 0 + 2 * -ε by ring, c4,
    show -1 - 3 * ε = -1 + 3 * -ε by ring, c5, show -1 - 2 * ε = -1 + 2 * -ε by ring, c6,
    show -1 - ε = -1 + -ε by ring, c7]
  field_simp
  ring

private theorem i13RadialCoeffBound {K : Set ℂ} (hK : IsCompact K)
    (hε : ∀ z ∈ K, z.re < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K,
      ‖i13Al0Strip z‖ ≤ B ∧ ‖i13Al1 z‖ ≤ B ∧ ‖i13Al2 z‖ ≤ B ∧
        ‖i13Be0 z‖ ≤ B ∧ ‖i13Be1 z‖ ≤ B := by
  let f (z : ℂ) := ‖i13Al0Strip z‖ + ‖i13Al1 z‖ + ‖i13Al2 z‖ +
    ‖i13Be0 z‖ + ‖i13Be1 z‖
  have hf : ContinuousOn f K := by
    intro z hz
    have hG := (analyticAt_i13G_strip (hε z hz)).continuousAt
    have hA := (analyticAt_i13Al0Strip (hε z hz)).continuousAt
    have h1 : z - 1 ≠ 0 := by
      intro h; have H := congrArg Complex.re h; simp [sub_re] at H; linarith [hε z hz]
    have h2 : z - 2 ≠ 0 := by
      intro h; have H := congrArg Complex.re h; norm_num [sub_re] at H; linarith [hε z hz]
    have hd := mul_ne_zero h1 h2
    apply ContinuousAt.continuousWithinAt
    unfold f i13Al1 i13Al2 i13Be0 i13Be1
    fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro z hz
  have h : f z ≤ B := by
    have hh := hB z hz
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hh)
  have he := h.trans (le_max_left B 1)
  unfold f at he
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [norm_nonneg (i13Al0Strip z), norm_nonneg (i13Al1 z),
    norm_nonneg (i13Al2 z), norm_nonneg (i13Be0 z), norm_nonneg (i13Be1 z)]

/-- A single integrable radial bound on each compact subset of the positive strip. -/
theorem norm_i13RemInt2Strip_le {K : Set ℂ} (hK : IsCompact K) {b : ℝ} (hb : b < 1)
    (hb' : 1 / 2 ≤ b) (hε : ∀ z ∈ K, 0 ≤ z.re ∧ z.re ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
      ‖i13RemInt2Strip t z‖ ≤ C / t ^ 2 := by
  obtain ⟨D,hD,hE⟩ := norm_i13BubSub_strip_le hK hb hb' hε
  obtain ⟨B,hB,hcoef⟩ := i13RadialCoeffBound hK fun z hz => (hε z hz).2.trans_lt hb
  refine ⟨D * (1 + 5 * B) + 12 * B ^ 2, by positivity, ?_⟩
  intro z hz t ht
  have ht0 : 0 < t := by linarith
  have htp (n : ℕ) : ‖(t : ℂ) ^ n‖ = t ^ n := by
    rw [norm_pow, norm_real, Real.norm_of_nonneg ht0.le]
  have hti : (t ^ 3 : ℝ)⁻¹ ≤ (t ^ 2 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ ht (by norm_num))
  obtain ⟨h0,h1,h2,h3,h4⟩ := hcoef z hz
  let u := (t : ℂ) ^ (-z)
  let X := i13Al1 z * u + i13Be0 z
  let Y := i13Al2 z * u + i13Be1 z
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_cpow_eq_rpow_re_of_pos ht0, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr (hε z hz).1)
  have hmul {x : ℂ} (hx : ‖x‖ ≤ B) : ‖x * u‖ ≤ B := by
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul hx hu (norm_nonneg _) hB.le
  have hX : ‖X‖ ≤ 2 * B := by
    have H := (norm_add_le _ _).trans (add_le_add (hmul h1) h3)
    change ‖X‖ ≤ B + B at H
    linarith
  have hY : ‖Y‖ ≤ 2 * B := by
    have H := (norm_add_le _ _).trans (add_le_add (hmul h2) h4)
    change ‖Y‖ ≤ B + B at H
    linarith
  have hAs : ‖i13BubAsymStrip z t‖ ≤ 5 * B := by
    change ‖i13Al0Strip z * u + X / (t : ℂ) + Y / (t : ℂ) ^ 2‖ ≤ _
    have HX : ‖X / (t : ℂ)‖ ≤ 2 * B := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht0.le]
      exact (div_le_div_of_nonneg_right hX ht0.le).trans (div_le_self (by positivity) ht)
    have HY : ‖Y / (t : ℂ) ^ 2‖ ≤ 2 * B := by
      rw [norm_div, htp]
      exact (div_le_div_of_nonneg_right hY (by positivity)).trans
        (div_le_self (by positivity) (one_le_pow₀ ht))
    exact (norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add (hmul h0) HX)) HY).trans (by linarith))
  have hs : ‖i13Bub z t + i13BubAsymStrip z t‖ ≤ 1 + 5 * B :=
    (norm_add_le _ _).trans (add_le_add (norm_i13Bub_le_one_of_re_nonneg (hε z hz).1 ht0.le) hAs)
  have hT1 : ‖(t : ℂ) * u * (i13Bub z t - i13BubAsymStrip z t) *
      (i13Bub z t + i13BubAsymStrip z t)‖ ≤ D * (1 + 5 * B) / t ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
    calc
      _ ≤ t * 1 * (D / t ^ 3) * (1 + 5 * B) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu ht0.le) (hE z hz t ht)
          (norm_nonneg _) (by positivity)) hs (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hA : ‖2 * X * Y / (t : ℂ) ^ 2‖ ≤ 2 * (2 * B) * (2 * B) / t ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, htp, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num)) hY (norm_nonneg _) (by positivity))
      (by positivity)
  have hB' : ‖Y ^ 2 / (t : ℂ) ^ 3‖ ≤ (2 * B) ^ 2 / t ^ 2 := by
    rw [norm_div, norm_pow, htp, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY 2) hti (by positivity) (by positivity)
  have hT2 : ‖u * (2 * X * Y / (t : ℂ) ^ 2 + Y ^ 2 / (t : ℂ) ^ 3)‖ ≤ 12 * B ^ 2 / t ^ 2 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (2 * (2 * B) * (2 * B) / t ^ 2 + (2 * B) ^ 2 / t ^ 2) :=
        mul_le_mul hu ((norm_add_le _ _).trans (add_le_add hA hB')) (norm_nonneg _) one_pos.le
      _ = _ := by ring
  rw [i13RemInt2Strip_eq ht0]
  exact (norm_add_le _ _).trans ((add_le_add hT1 hT2).trans (by ring_nf; rfl))

end QED.ThreeLoopD
