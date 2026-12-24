/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Root6

/-!
# The gaps with the last letter of `a_6`

The relations `SlGap` for the pairs of the last letter `lk6L` of `a_6` with the other letters of
the terms with `r_6`. The denominator of `lk6L` is kept as a product, so the relations are short.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

variable {h D k y : ℝ}

/-- The two factors of the denominator of `lk6L`, and their kernels. -/
theorem lk6_den (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hy : 0 < y) : 0 < h * (h + D) + y * lkQ h D k ∧
      0 < k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) ∧
      (y + h * (h + D) / lkQ h D k)⁻¹ = lkQ h D k / (h * (h + D) + y * lkQ h D k) ∧
      (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k))⁻¹ =
        (D + k) * k / (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) := by
  have hQ := lkQ_pos hh hH hG
  exact ⟨by positivity, by positivity, by field_simp; ring, by field_simp; ring⟩

theorem lk6L_val : (lk6L h D k).val y =
    (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + y) / ((h * (h + D) + y * lkQ h D k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k))) := by
  sl_unfold [lk6L]
  congr 1
  · ring
  · simp only [lkQ]; ring

theorem lk6L_val' : (lk6L h D k).val' y =
    ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * ((h * (h + D) + y * lkQ h D k) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k))) -
      (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) * (1 + y) * (lkQ h D k *
        (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) +
          (h * (h + D) + y * lkQ h D k) * ((D + k) * k))) /
      ((h * (h + D) + y * lkQ h D k) *
        (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k))) ^ 2 := by
  sl_unfold [lk6L]
  congr 1
  · simp only [lkQ]; ring
  · simp only [lkQ]; ring

/-- The kernel with the root `r_b`. -/
theorem lk6_W (hH : 0 < h + D) (hG : 0 < D + k) (hW : y ≠ h * k / ((h + D) * (D + k))) :
    y * ((h + D) * (D + k)) - h * k ≠ 0 ∧ (y + -(h * k / ((h + D) * (D + k))))⁻¹ =
      (h + D) * (D + k) / (y * ((h + D) * (D + k)) - h * k) := by
  refine ⟨fun e => hW (by rw [eq_div_iff (by positivity)]; linarith), ?_⟩
  rw [inv_eq_iff_eq_inv, inv_div]; field_simp; ring

/-- The letter with the denominator `h (h + D) + u Q`. -/
noncomputable def lk6L5 (h D k : ℝ) : RatLetter :=
  ⟨0, 0, [(h + D) * (h + (D + k)), (h + D) * (h + (D + k))], [h * (h + D), lkQ h D k]⟩

/-- The letter with the other factor in the denominator. -/
noncomputable def lk6LS (h D k : ℝ) : RatLetter :=
  ⟨0, 0, [(h + (D + k)) * ((h + D) * (D + k) + h * k)], [h * (k ^ 2 + (h + D) * k + (h + D) * (D +
      k)),
    h * (D + k) * k]⟩

/-- The letter `(h + D + k) / (h + u (D + k))`. -/
noncomputable def lk6LT (h D k : ℝ) : RatLetter :=
  ⟨0, 0, [h + (D + k)], [h, D + k]⟩

/-- The pair with the letter `0`. -/
theorem lk6_gap_zero (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hy : 0 < y) :
    ((y + 1)⁻¹ - (y + h * (h + D) / lkQ h D k)⁻¹ - (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) /
        ((D + k) * k))⁻¹) * (0 - (lk6L h D k).val y) =
      0 - (lk6L h D k).val' y := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨m1, m2, e1, e2⟩ := lk6_den hh hH hG hk hy
  rw [lk6L_val, lk6L_val', e1, e2]
  generalize h * (h + D) + y * lkQ h D k = M at *
  generalize k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) = N at *
  field_simp
  ring
/-- The pair with the letter `(h + D) / h`. -/
theorem lk6_gap_tb (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hy : 0 < y) (hW : y ≠ h * k / ((h + D) * (D + k))) :
    ((y + -(h * k / ((h + D) * (D + k))))⁻¹ + (y + ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) +
        h * k ^ 2 + 2 * h * (h + D) * k) / (k * lkQ h D k))⁻¹ -
      (y + h * (h + D) / lkQ h D k)⁻¹ - (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) *
          k))⁻¹) * ((h + D) / h - (lk6L h D k).val y) =
      0 - (lk6L h D k).val' y := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨m1, m2, e1, e2⟩ := lk6_den hh hH hG hk hy
  obtain ⟨nW, eW⟩ := lk6_W hH hG hW
  have m3 : 0 < y * (k * lkQ h D k) + ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 +
      2 * h * (h + D) * k) := by
    positivity
  have e3 : (y + ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k)
      / (k * lkQ h D k))⁻¹ = k * lkQ h D k / (y * (k * lkQ h D k) + ((h + D) * (D + k) * k + (h +
      D) ^ 2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k)) := by
    field_simp
  have r1 : h * ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k)) * (1 + y) = (h + D) *
      ((h * (h + D) + y * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) *
          k))) -
      (y * ((h + D) * (D + k)) - h * k) * (y * (k * lkQ h D k) + ((h + D) * (D + k) * k + (h + D) ^
          2 * (D + k) + h * k ^ 2 + 2 * h * (h + D) * k)) := by
    simp only [lkQ]; ring
  have r2 : h * ((h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k)) = (h + D) *
      (lkQ h D k * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) + (h * (h + D) + y
          * lkQ h D k) * ((D + k) * k)) -
      ((h + D) * (D + k) * (y * (k * lkQ h D k) + ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) +
          h * k ^ 2 + 2 * h * (h + D) * k)) +
        (y * ((h + D) * (D + k)) - h * k) * (k * lkQ h D k)) := by
    simp only [lkQ]; ring
  rw [lk6L_val, lk6L_val', e1, e2, e3, eW]
  generalize (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) = a at *
  generalize y * (k * lkQ h D k) + ((h + D) * (D + k) * k + (h + D) ^ 2 * (D + k) + h * k ^ 2 + 2 *
      h * (h + D) * k) = V at *
  generalize h * (h + D) + y * lkQ h D k = M at *
  generalize k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) = N at *
  generalize y * ((h + D) * (D + k)) - h * k = w at *
  obtain ⟨g, hg⟩ : ∃ g, g = (h + D) / h - a * (1 + y) / (M * N) := ⟨_, rfl⟩
  have hg' : g = w * V / (h * (M * N)) := by
    rw [hg]; field_simp; linear_combination -r1
  have hv : (a * (M * N) - a * (1 + y) * (lkQ h D k * N + M * ((D + k) * k))) / (M * N) ^ 2 =
      ((h + D) * (lkQ h D k * N + M * ((D + k) * k)) - ((h + D) * (D + k) * V +
        w * (k * lkQ h D k))) / (h * (M * N)) - ((h + D) * (M * N) - w * V) *
          (lkQ h D k * N + M * ((D + k) * k)) / (h * (M * N) ^ 2) := by
    rw [← r1, ← r2]; field_simp
  rw [← hg, hg', hv]
  field_simp
  ring
/-- The pair with the letter `lk6L5`. -/
theorem lk6_gap_five (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hy : 0 < y) (hW : y ≠ h * k / ((h + D) * (D + k))) :
    ((y + 1)⁻¹ + (y + -(h * k / ((h + D) * (D + k))))⁻¹ - (y + (k ^ 2 + (h + D) * k + (h + D) * (D
        + k)) / ((D + k) * k))⁻¹ - (y + h * (h + D) / lkQ h D k)⁻¹) * ((lk6L5 h D k).val y - (lk6L
        h D k).val y) =
      (lk6L5 h D k).val' y - (lk6L h D k).val' y := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨m1, m2, e1, e2⟩ := lk6_den hh hH hG hk hy
  obtain ⟨nW, eW⟩ := lk6_W hH hG hW
  have r1 : (h + (D + k)) ^ 2 * ((h + D) * (D + k) + h * k) = (h + D) * (h + (D + k)) *
      (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) - (h + (D + k)) * k * (y * ((h
          + D) * (D + k)) - h * k) := by
    ring
  have v : (lk6L5 h D k).val y =
      (h + D) * (h + (D + k)) * (1 + y) / (h * (h + D) + y * lkQ h D k) := by
    sl_unfold [lk6L5]; congr 1; ring
  have v' : (lk6L5 h D k).val' y = ((h + D) * (h + (D + k)) * (h * (h + D) + y * lkQ h D k) -
      (h + D) * (h + (D + k)) * (1 + y) * lkQ h D k) / (h * (h + D) + y * lkQ h D k) ^ 2 := by
    sl_unfold [lk6L5]; congr 1; ring
  rw [v, v', lk6L_val, lk6L_val', e1, e2, eW, r1]
  generalize h * (h + D) + y * lkQ h D k = M at *
  generalize k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) = N at *
  generalize y * ((h + D) * (D + k)) - h * k = w at *
  field_simp
  ring
/-- The pair with the letter `lk6LS`. -/
theorem lk6_gap_S (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hy : 0 < y) (hW : y ≠ h * k / ((h + D) * (D + k))) :
    ((y + -(h * k / ((h + D) * (D + k))))⁻¹ - (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D
        + k) * k))⁻¹ - (y + h * (h + D) / lkQ h D k)⁻¹) * ((lk6LS h D k).val y - (lk6L h D k).val
        y) =
      (lk6LS h D k).val' y - (lk6L h D k).val' y := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨m1, m2, e1, e2⟩ := lk6_den hh hH hG hk hy
  obtain ⟨nW, eW⟩ := lk6_W hH hG hW
  have r1 : (h + (D + k)) * h * (1 + y) = h * (h + D) + y * lkQ h D k -
      (y * ((h + D) * (D + k)) - h * k) := by simp only [lkQ]; ring
  have r2 : (h + (D + k)) * h = lkQ h D k - (h + D) * (D + k) := by simp only [lkQ]; ring
  have v : (lk6LS h D k).val y = (h + (D + k)) * ((h + D) * (D + k) + h * k) /
      (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k))) := by
    sl_unfold [lk6LS]; congr 1; ring
  have v' : (lk6LS h D k).val' y = -((h + (D + k)) * ((h + D) * (D + k) + h * k) *
      ((D + k) * k)) / (h * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) ^ 2) := by
    sl_unfold [lk6LS]
    rw [show h * (k ^ 2 + (h + D) * k + (h + D) * (D + k)) + y * (h * (D + k) * k) = h * (k ^ 2 +
        (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) by ring]
    field_simp
  have hE : 0 < (h + D) * (D + k) + h * k := by positivity
  rw [v, v', lk6L_val, lk6L_val', e1, e2, eW]
  generalize (h + D) * (D + k) + h * k = b at *
  have r3 : (h + D) * (D + k) = lkQ h D k - (h + (D + k)) * h := by linear_combination r2
  generalize h * (h + D) + y * lkQ h D k = M at *
  generalize k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k) = N at *
  generalize y * ((h + D) * (D + k)) - h * k = w at *
  rw [r3]
  have m4 : 0 < h + (D + k) := by positivity
  have r4 : 1 + y = (M - w) / ((h + (D + k)) * h) := by
    rw [eq_div_iff (by positivity)]; linear_combination r1
  rw [r4]
  field_simp
  ring

/-- The pair with the letter `lk6LT`. -/
theorem lk6_gap_T (hh : 0 < h) (hH : 0 < h + D) (hG : 0 < D + k) (hk : 0 < k)
    (hy : 0 < y) (hW : y ≠ h * k / ((h + D) * (D + k))) :
    (2 * (y + -(h * k / ((h + D) * (D + k))))⁻¹ - (y + h / (D + k))⁻¹ - (y + h * (h + D) / lkQ h D
        k)⁻¹ -
      (y + (k ^ 2 + (h + D) * k + (h + D) * (D + k)) / ((D + k) * k))⁻¹) * ((lk6LT h D k).val y -
          (lk6L h D k).val y) =
      (lk6LT h D k).val' y - (lk6L h D k).val' y := by
  have hQ := lkQ_pos hh hH hG
  obtain ⟨m1, m2, e1, e2⟩ := lk6_den hh hH hG hk hy
  obtain ⟨nW, eW⟩ := lk6_W hH hG hW
  have m3 : 0 < h + y * (D + k) := by positivity
  have e3 : (y + h / (D + k))⁻¹ = (D + k) / (h + y * (D + k)) := by field_simp; ring
  have v : (lk6LT h D k).val y = (h + (D + k)) / (h + y * (D + k)) := by sl_unfold [lk6LT]
  have v' : (lk6LT h D k).val' y = -((h + (D + k)) * (D + k)) / (h + y * (D + k)) ^ 2 := by
    sl_unfold [lk6LT]
  have hE : 0 < (h + D) * (D + k) + h * k := by positivity
  have r1 : (h + (D + k)) * ((h + D) * (D + k) + h * k) * ((1 + y) * (h + y * (D + k))) =
      (h * (h + D) + y * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k))
          +
        (y * ((h + D) * (D + k)) - h * k) ^ 2 := by
    simp only [lkQ]; ring
  have r2 : lkQ h D k * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) +
      (h * (h + D) + y * lkQ h D k) * ((D + k) * k) =
      (h + (D + k)) * ((h + D) * (D + k) + h * k) * (h + y * (D + k) + (1 + y) * (D + k)) -
        2 * (y * ((h + D) * (D + k)) - h * k) * ((h + D) * (D + k)) := by
    simp only [lkQ]; ring
  have r3 : 2 * ((h + D) * (D + k) / (y * ((h + D) * (D + k)) - h * k)) -
      (D + k) / (h + y * (D + k)) - lkQ h D k / (h * (h + D) + y * lkQ h D k) -
      (D + k) * k / (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k)) =
      2 * ((h + D) * (D + k) / (y * ((h + D) * (D + k)) - h * k)) -
      (D + k) / (h + y * (D + k)) - (lkQ h D k * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D
          + k) * k)) +
      (h * (h + D) + y * lkQ h D k) * ((D + k) * k)) / ((h * (h + D) + y * lkQ h D k) *
        (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D + k) * k))) := by
    field_simp; ring
  rw [v, v', lk6L_val, lk6L_val', e1, e2, e3, eW, r3, r2]
  have mP := mul_pos m1 m2
  generalize (h * (h + D) + y * lkQ h D k) * (k ^ 2 + (h + D) * k + (h + D) * (D + k) + y * ((D +
      k) * k)) = P at *
  generalize y * ((h + D) * (D + k)) - h * k = w at *
  generalize (h + D) * (D + k) + h * k = b at *
  have m4 : 0 < h + (D + k) := by positivity
  generalize h + y * (D + k) = T at *
  obtain rfl : b = (P + w ^ 2) / ((h + (D + k)) * ((1 + y) * T)) := by
    rw [eq_div_iff (by positivity)]; linear_combination r1
  clear r1 r2 r3 e1 e2 e3 eW v v'
  field_simp
  ring

end QED.ThreeLoopE
