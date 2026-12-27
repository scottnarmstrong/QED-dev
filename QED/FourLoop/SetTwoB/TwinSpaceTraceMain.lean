/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTraceBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The trace polynomials of the four graphs as Gaussian averages

For the ladder, self-energy, corner and crossed graphs, the exponent and the polynomial part of the
parametric integrand agree with the Gaussian averages of the numerators in the tables.
-/

@[expose] public section

open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph
open QED.TwoLoop.UnitSCGraph
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCUnitM
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Trace

/-! ### The determinant of the exponent -/

theorem det_wide (w : Fin 4 → ℝ) :
    det₂ (coefficient (wide w)) = gU (w 0) (w 1) (w 2) (w 3) := by
  simp only [det₂, coefficient, wide, gU, ga, gS, gc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem det_corner (q : Fin 5 → ℝ) :
    det₂ (coefficient q) = gCU (q 0) (q 1) (q 2) (q 3) (q 4) := by
  simp only [det₂, coefficient, gCU, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem det_cross (z : Fin 5 → ℝ) :
    det₂ (coefficient z) = gXU (z 0) (z 1) (z 2) (z 3) (z 4) := by
  simp only [det₂, coefficient, gXU, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem wide_pos {w : Fin 4 → ℝ} (h : ∀ i, 0 < w i) : 0 < gU (w 0) (w 1) (w 2) (w 3) := by
  have := h 0; have := h 1; have := h 2; have := h 3
  simp only [gU, ga, gS, gc]; positivity

theorem cross_pos {z : Fin 5 → ℝ} (h : ∀ i, 0 < z i) : 0 < gXU (z 0) (z 1) (z 2) (z 3) (z 4) := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  simp only [gXU]; positivity

theorem corner_pos {q : Fin 5 → ℝ} (h : ∀ i, 0 < q i) :
    0 < gCU (q 0) (q 1) (q 2) (q 3) (q 4) := by
  have e : gCU (q 0) (q 1) (q 2) (q 3) (q 4) = gXU (q 0) (q 1) (q 2) (q 3) (q 4) := by
    simp only [gCU, gXU]; ring
  rw [e]; exact cross_pos h

/-! ### The exponents -/

theorem energy_wide (w : Fin 4 → ℝ) : gE (w 0) (w 1) (w 2) (w 3) = energy (wide w) := by
  rw [energy, det_wide, gE]
  congr 1
  simp only [adj₂, coefficient, wide, ga, gS, gc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem energy_corner (q : Fin 5 → ℝ) : gCE (q 0) (q 1) (q 2) (q 3) (q 4) = energy q := by
  rw [energy, det_corner, gCE]
  congr 1
  simp only [adj₂, coefficient, gCEn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem energy_cross (z : Fin 5 → ℝ) : gXE (z 0) (z 1) (z 2) (z 3) (z 4) = energy z := by
  rw [energy, det_cross, gXE]
  congr 1
  simp only [adj₂, coefficient, gXEn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### The crossed graph -/

theorem quartic_scale (d a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    psiT1h (d * a0) (d * a1) (d * a2) (d * a3) (d * b0) (d * b1) (d * b2) (d * b3) d =
      d ^ 4 * psiT1h a0 a1 a2 a3 b0 b1 b2 b3 1 := by
  simp only [psiT1h]; ring

theorem cubic_scale (d a0 a1 a2 a3 b0 b1 b2 b3 c1 c2 c3 c4 c5 c6 : ℝ) :
    psiT2h (d * a0) (d * a1) (d * a2) (d * a3) (d * b0) (d * b1) (d * b2) (d * b3)
      (d * c1) (d * c2) (d * c3) (d * c4) (d * c5) (d * c6) d =
      d ^ 3 * psiT2h a0 a1 a2 a3 b0 b1 b2 b3 c1 c2 c3 c4 c5 c6 1 := by
  simp only [psiT2h]; ring

/-- Slot `0` of the crossed graph with half of the split pair. -/
def slot0 (k m Q R D : ℝ) : ℝ :=
  k * Q * R * D - m * R ^ 2 * D - 1 / 2 * Q * R * D + 1 / 2 * R ^ 2 * D - m + 1

/-- Slot `1` of the crossed graph with half of the split pair. -/
def slot1 (k m P Q R D : ℝ) : ℝ :=
  -m * P * R * D + k * Q * R * D + k * R ^ 2 * D - m * R ^ 2 * D + 1 / 2 * P * R * D - 1 / 2 * Q *
    R * D - m + 1

/-- Slot `2` of the crossed graph with half of the split pair. -/
def slot2 (k m P Q R D : ℝ) : ℝ :=
  -m * P * R * D + k * Q * R * D + k * R ^ 2 * D - m * R ^ 2 * D + 1 / 2 * P * R * D - 1 / 2 * Q *
    R * D - m

/-- Slot `3` of the crossed graph with half of the split pair. -/
def slot3 (k m P R D : ℝ) : ℝ :=
  -m * P * R * D + k * R ^ 2 * D + 1 / 2 * P * R * D - 1 / 2 * R ^ 2 * D

theorem cross_key (k m : ℝ) {P Q R D : ℝ} (h : D * (P * Q - R ^ 2) = 1) :
    2 * (psiT1h (1 - m) (1 - k - m) (1 - k - m) (1 - k) (slot0 k m Q R D) (slot1 k m P Q R D)
        (slot2 k m P Q R D) (slot3 k m P R D) 1 -
      psiT2h (1 - m) (1 - k - m) (1 - k - m) (1 - k) (slot0 k m Q R D) (slot1 k m P Q R D)
        (slot2 k m P Q R D) (slot3 k m P R D) (Q + R) (Q + R) R (P + Q + 2 * R) (P + R)
        (P + R) 1) =
      (4 * k ^ 3 * m + 8 * k ^ 2 * m ^ 2 + 4 * k * m ^ 3 - 3 * k ^ 3 - 19 * k ^ 2 * m - 19 * k * m
        ^ 2 - 3 * m ^ 3 - 4 * k * m * P - 4 * m ^ 2 * P - 4 * k ^ 2 * Q - 4 * k * m * Q - 12 * k ^
        2 * R - 24 * k * m * R - 12 * m ^ 2 * R + 6 * k ^ 2 + 20 * k * m + 6 * m ^ 2 + k * P + 6 *
        m * P + 6 * k * Q + m * Q + 27 * k * R + 27 * m * R - 4 * k - 4 * m - 2 * P - 2 * Q - 16 *
        R) +
      (D * (Q * k - R * m) + R * D) * (-k ^ 2 * P - 2 * k * m * P - m ^ 2 * P + k ^ 2 * R + 2 * k
        * m * R + m ^ 2 * R + 2 * k * P + 2 * m * P + 3 * P ^ 2 - 2 * P * Q - 2 * k * R - 2 * m *
        R + 3 * P * R - 3 * Q * R - R ^ 2) +
      (D * (P * m - R * k) + R * D) * (-k ^ 2 * Q - 2 * k * m * Q - m ^ 2 * Q + k ^ 2 * R + 2 * k
        * m * R + m ^ 2 * R + 2 * k * Q + 2 * m * Q - 2 * P * Q + 3 * Q ^ 2 - 2 * k * R - 2 * m *
        R - 3 * P * R + 3 * Q * R - R ^ 2) := by
  simp only [psiT1h, psiT2h, slot0, slot1, slot2, slot3]
  linear_combination (k ^ 3 + 3 * k ^ 2 * m + 3 * k * m ^ 2 + m ^ 3 - 2 * k ^ 2 - 4 * k * m - 2 *
    m ^ 2 - 3 * k * P + 2 * m * P + 2 * k * Q - 3 * m * Q - k * R - m * R) * h

/-- The four parameters of the crossed graph in the five quantities. -/
theorem params {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    let D := det₂ (coefficient z)
    z 0 = D * (Q * k - R * m) + R * D ∧ z 1 = -R * D ∧ z 2 = D * (P * m - R * k) + R * D ∧
      z 3 = Q * D - D * (Q * k - R * m) ∧ z 4 = P * D - D * (P * m - R * k) := by
  have e0 := h.zero
  have e1 := h.one
  have e2 := h.two
  have e3 := h.three
  have e4 := h.four
  intro D
  simp only [coefficient, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [D, coefficient] <;> linarith

theorem upper_0 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXan (z 0) (z 1) (z 2) (z 3) (z 4) 0 = det₂ (coefficient z) * (1 - m) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXan, h0, h1, h2, h3, h4, Matrix.cons_val_zero]
  linear_combination (-m * D + D) * r

theorem lower_0 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXbn (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) 0 =
      det₂ (coefficient z) * slot0 k m Q R (det₂ (coefficient z)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXbn, slot0, h0, h1, h2, h3, h4, Matrix.cons_val_zero]
  linear_combination (-m * D + D) * r

theorem upper_1 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXan (z 0) (z 1) (z 2) (z 3) (z 4) 1 = det₂ (coefficient z) * (1 - k - m) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXan, h0, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-k * D - m * D + D) * r

theorem lower_1 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXbn (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) 1 =
      det₂ (coefficient z) * slot1 k m P Q R (det₂ (coefficient z)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXbn, slot1, h0, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-m * D + D) * r

theorem upper_2 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXan (z 0) (z 1) (z 2) (z 3) (z 4) 2 = det₂ (coefficient z) * (1 - k - m) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXan, h0, h1, h2, h3, h4, Matrix.cons_val]
  linear_combination (-k * D - m * D + D) * r

theorem lower_2 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXbn (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) 2 =
      det₂ (coefficient z) * slot2 k m P Q R (det₂ (coefficient z)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXbn, slot2, h0, h1, h2, h3, h4, Matrix.cons_val]
  linear_combination (-m * D) * r

theorem upper_3 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXan (z 0) (z 1) (z 2) (z 3) (z 4) 3 = det₂ (coefficient z) * (1 - k) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXan, h0, h1, h2, h3, h4, Matrix.cons_val]
  linear_combination (-k * D + D) * r

theorem lower_3 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    gXbn (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) 3 =
      det₂ (coefficient z) * slot3 k m P R (det₂ (coefficient z)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [gXbn, slot3, h0, h1, h2, h3, h4, Matrix.cons_val]
  linear_combination (0) * r

theorem cross_core {z : Fin 5 → ℝ} (hz : ∀ i, 0 < z i) :
    4 * coreX z = symbol crossTerms z := by
  have hd : det₂ (coefficient z) ≠ 0 := by rw [det_cross]; exact (cross_pos hz).ne'
  have h := atoms hd
  have key := cross_key (shift₁ (coefficient z)) (shift₂ (coefficient z)) h.unit
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have hs : symbol crossTerms z = (z 1 * weight crossTerms[0] (coefficient z) +
      (z 0 * z 1 * weight crossTerms[1] (coefficient z) +
        z 1 * z 2 * weight crossTerms[2] (coefficient z))) / det₂ (coefficient z) ^ 2 := by
    rw [symbol_eq]
    simp [crossTerms, load, slot]
  have c1 : z 0 + z 3 = det₂ (coefficient z) * (invQ (coefficient z) + invR (coefficient z)) := by
    linear_combination h0 + h3
  have c2 : -z 1 = det₂ (coefficient z) * invR (coefficient z) := by linear_combination -h1
  have c3 : z 0 + z 2 + z 3 + z 4 = det₂ (coefficient z) *
      (invP (coefficient z) + invQ (coefficient z) + 2 * invR (coefficient z)) := by
    linear_combination h0 + h2 + h3 + h4
  have c4 : z 2 + z 4 = det₂ (coefficient z) * (invP (coefficient z) + invR (coefficient z)) := by
    linear_combination h2 + h4
  rw [hs, cross_0 h, cross_1 h, cross_2 h, coreX, gPsi1, gPsi2, upper_0 h, upper_1 h, upper_2 h,
    upper_3 h, lower_0 h, lower_1 h, lower_2 h, lower_3 h, c1, c2, c3, c4, ← det_cross,
    quartic_scale, cubic_scale]
  rw [← h0, ← h2] at key
  field_simp
  linear_combination 2 * z 1 * key

/-! ### The corner graph -/

/-- The eight parameters with equal split of the doubled line and one photon in each pair. -/
def split (q : Fin 5 → ℝ) : Fin 8 → ℝ := ![q 0 / 2, q 0 / 2, q 1, q 2, q 3, q 4, 0, 0]

theorem split_det (q : Fin 5 → ℝ) : cpU (split q) = det₂ (coefficient q) := by
  rw [det_corner]
  simp only [cpU, spza, spzb, split, gCU, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A slot of the corner graph with half of the doubled line. -/
def tailT0 (k m P Q R D : ℝ) : ℝ :=
  1 / 2 * m * P * R * D - 1 / 2 * k * Q * R * D - 1 / 2 * k * R ^ 2 * D + 1 / 2 * m * R ^ 2 * D -
    1 / 2 * P * R * D - 1 / 2 * R ^ 2 * D + 1 / 2 * k + m

/-- A slot of the corner graph with half of the doubled line. -/
def tailT1 (k m Q R D : ℝ) : ℝ :=
  1 / 2 * k * Q * R * D - 1 / 2 * m * R ^ 2 * D + 1 / 2 * R ^ 2 * D - m

theorem corner_S0 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    cpS0 (split z) = k + m := by
  have hd := h.det
  rw [cpS0_eq, split_det, inv_mul_eq_iff_eq_mul₀ hd]
  clear hd
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [cpS0n, split, spza, spzb, h0, h1, h2, h3, h4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (k * D + m * D) * r

theorem corner_S1 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    cpS1 (split z) = -m := by
  have hd := h.det
  rw [cpS1_eq, split_det, inv_mul_eq_iff_eq_mul₀ hd]
  clear hd
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [cpS1n, split, spza, h0, h1, h2, h3, h4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (-m * D) * r

theorem corner_T0 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    cpT0 (split z) = tailT0 k m P Q R (det₂ (coefficient z)) := by
  have hd := h.det
  rw [cpT0_eq, split_det, inv_mul_eq_iff_eq_mul₀ hd]
  clear hd
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [cpT0n, split, spza, spzb, h0, h1, h2, h3, h4, tailT0, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (1 / 2 * k * D + m * D) * r

theorem corner_T1 {z : Fin 5 → ℝ} {k m P Q R : ℝ} (h : Atoms (coefficient z) k m P Q R) :
    cpT1 (split z) = tailT1 k m Q R (det₂ (coefficient z)) := by
  have hd := h.det
  rw [cpT1_eq, split_det, inv_mul_eq_iff_eq_mul₀ hd]
  clear hd
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have r := h.unit
  generalize det₂ (coefficient z) = D at *
  simp only [cpT1n, split, spza, h0, h1, h2, h3, h4, tailT1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-m * D) * r

theorem corner_key (k m : ℝ) {P Q R D : ℝ} (h : D * (P * Q - R ^ 2) = 1) :
    4 * (-512 * (k + m) ^ 3 * (-m) - 1024 * (k + m) ^ 2 * (-m) ^ 2 + 512 * (k + m) ^ 2 * (-m) -
      512 * (k + m) ^ 2 * tailT0 k m P Q R D + 512 * (k + m) ^ 2 * tailT1 k m Q R D - 512 * (k +
      m) ^ 2 - 512 * (k + m) * (-m) ^ 3 + 512 * (k + m) * (-m) ^ 2 - 1024 * (k + m) * (-m) *
      tailT0 k m P Q R D + 1024 * (k + m) * (-m) * tailT1 k m Q R D + 1024 * (k + m) * tailT0 k m
      P Q R D - 1024 * (k + m) * tailT1 k m Q R D - 512 * (-m) ^ 2 * tailT0 k m P Q R D + 512 *
      (-m) ^ 2 * tailT1 k m Q R D + 512 * (-m) ^ 2 + 1024 * (-m) * tailT0 k m P Q R D - 1024 *
      (-m) * tailT1 k m Q R D) +
    2 * (-1024 * (Q + R) * (k + m) ^ 2 - 2048 * (Q + R) * (k + m) * (-m) + 1024 * (Q + R) * (k +
      m) - 1024 * (Q + R) * (-m) ^ 2 + 1024 * (Q + R) * (-m) - 2048 * R * (k + m) ^ 2 - 2048 * R *
      (k + m) * (-m) + 1024 * R * (k + m) + 1024 * R * (-m) + 2048 * R * tailT0 k m P Q R D - 1024
      * R - 2048 * R * (k + m) ^ 2 - 2048 * R * (k + m) * (-m) + 3072 * R * (k + m) + 1024 * R *
      tailT0 k m P Q R D + 2048 * R * tailT1 k m Q R D - 2048 * R - 1024 * (P + R) * (k + m) *
      tailT1 k m Q R D - 2048 * (P + R) * (k + m) + 1024 * (P + R) * (-m) * tailT0 k m P Q R D -
      2048 * (P + R) * (-m) + 1024 * (P + R) * tailT0 k m P Q R D + 1024 * (P + R) * tailT1 k m Q
      R D + 1024 * (P + R) + 1024 * (P + R) * (k + m) * tailT1 k m Q R D - 1024 * (P + R) * (k +
      m) - 1024 * (P + R) * (-m) * tailT0 k m P Q R D + 1024 * (P + R) * tailT0 k m P Q R D + 2048
      * (P + R) * tailT1 k m Q R D + 2048 * (P + R) - 1024 * P * (k + m) * (-m) - 1024 * P * (k +
      m) + 1024 * P * (-m) + 1024 * P * tailT0 k m P Q R D - 1024 * P * tailT1 k m Q R D - 1024 *
      P) =
      1024 * ((2 * k ^ 3 * m + 2 * k ^ 2 * m ^ 2 - k ^ 3 - 4 * k ^ 2 * m - 2 * k * m ^ 2 + 2 * k *
        m * P + 2 * m ^ 2 * P - 2 * k ^ 2 * Q - 10 * k ^ 2 * R - 8 * k * m * R - 5 * k * P - 5 * m
        * P + 2 * k * Q + 9 * k * R + 4 * m * R + 4 * P) +
      (-R * D) * (-k ^ 2 * P - 2 * k ^ 2 * Q - 3 * k ^ 2 * R + 2 * k * P + 3 * P ^ 2 + 4 * k * Q +
        P * Q + 6 * k * R + 9 * P * R + 5 * R ^ 2) +
      (D * (P * m - R * k) + R * D) * (-2 * k ^ 2 * Q - k ^ 2 * R + 4 * k * Q + P * Q + 2 * k * R
        + 3 * P * R + 5 * R ^ 2)) := by
  simp only [tailT0, tailT1]
  linear_combination 1024 * (2 * k ^ 2 * m - 4 * k * m - m * P) * h

theorem corner_core {z : Fin 5 → ℝ} (hz : ∀ i, 0 < z i) :
    4 * coreC z = symbol cornerTerms z := by
  have hd : det₂ (coefficient z) ≠ 0 := by rw [det_corner]; exact (corner_pos hz).ne'
  have h := atoms hd
  have key := corner_key (shift₁ (coefficient z)) (shift₂ (coefficient z)) h.unit
  have hU : cpU (split z) ≠ 0 := by rw [split_det]; exact hd
  have i1 := cpPsi1_identity hU
  have i2 := cpPsi2_identity hU
  obtain ⟨h0, h1, h2, h3, h4⟩ := params h
  have hs : symbol cornerTerms z = (z 0 * weight cornerTerms[0] (coefficient z) +
      (z 0 * z 1 * weight cornerTerms[1] (coefficient z) +
        z 0 * z 2 * weight cornerTerms[2] (coefficient z))) / det₂ (coefficient z) ^ 2 := by
    rw [symbol_eq]
    simp [cornerTerms, load, slot]
  have c1 : (split z 0 + split z 1 + spza (split z)) / det₂ (coefficient z) =
      invQ (coefficient z) + invR (coefficient z) := by
    rw [div_eq_iff hd]
    simp only [split, spza, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
    linear_combination h0 + h3
  have c2 : -split z 2 / det₂ (coefficient z) = invR (coefficient z) := by
    rw [div_eq_iff hd]
    simp only [split, Matrix.cons_val]
    linear_combination -h1
  have c3 : (split z 3 + spzb (split z)) / det₂ (coefficient z) =
      invP (coefficient z) + invR (coefficient z) := by
    rw [div_eq_iff hd]
    simp only [split, spzb, Matrix.cons_val]
    linear_combination h2 + h4
  have c4 : (split z 2 + split z 3 + spzb (split z)) / det₂ (coefficient z) =
      invP (coefficient z) := by
    rw [div_eq_iff hd]
    simp only [split, spzb, Matrix.cons_val]
    linear_combination h1 + h2 + h4
  have m1 : cpM1 (split z) = gCM1 (z 0) (z 0 / 2) (z 1) (z 2) (z 3) (z 4) := by
    have e : z 0 - z 0 / 2 = z 0 / 2 := by ring
    simp only [cpM1, gCM1, e, split, spza, spzb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero]
  have m2 : cpM2 (split z) = gCM2 (z 0) (z 0 / 2) (z 1) (z 2) (z 3) (z 4) := by
    have e : z 0 - z 0 / 2 = z 0 / 2 := by ring
    simp only [cpM2, gCM2, e, split, spza, spzb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero]
  have w1 : cpW (split z) = gCW (z 0) (z 1) (z 2) (z 4) := by
    simp only [cpW, gCW, split, spzb, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [split_det, corner_S0 h, corner_S1 h, corner_T0 h, corner_T1 h, m1, w1] at i1
  rw [split_det, corner_S0 h, corner_S1 h, corner_T0 h, corner_T1 h, c1, c2, c3, c4, m2] at i2
  rw [i1, i2, ← h1, ← h2] at key
  rw [hs, corner_0 h, corner_1 h, corner_2 h, coreC, ← det_corner]
  linear_combination z 0 / (1024 * det₂ (coefficient z) ^ 2) * key

/-! ### The ladder and the self-energy graph -/

theorem ladder_core {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    4 * coreL w = symbol ladderTerms (wide w) := by
  have hu := (wide_pos hw).ne'
  have hd : det₂ (coefficient (wide w)) ≠ 0 := by rw [det_wide]; exact hu
  have h := atoms hd
  have hs : symbol ladderTerms (wide w) = w 0 * w 1 *
      weight ladderTerms[0] (coefficient (wide w)) / det₂ (coefficient (wide w)) ^ 2 := by
    rw [symbol_eq]
    simp [ladderTerms, load, slot, wide]
  rw [hs, ladder_0 h, coreL]
  simp only [invP, invQ, invR, shift₁, shift₂, det_wide]
  simp only [coefficient, wide, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [gQ, gU, ga, gS, gc]
  ring

theorem self_core {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    4 * coreS w = symbol selfRaw (wide w) := by
  have hu := (wide_pos hw).ne'
  have hd : det₂ (coefficient (wide w)) ≠ 0 := by rw [det_wide]; exact hu
  have h := atoms hd
  have hs : symbol selfRaw (wide w) = (w 0 ^ 2 / 2 * weight selfRaw[0] (coefficient (wide w)) +
      (w 0 ^ 3 / 6 * weight selfRaw[1] (coefficient (wide w)) +
        w 0 ^ 2 / 2 * w 1 * weight selfRaw[2] (coefficient (wide w)))) /
          det₂ (coefficient (wide w)) ^ 2 := by
    rw [symbol_eq]
    simp [selfRaw, load, slot, wide, Nat.factorial]
  rw [hs, self_0 h, self_1 h, self_2 h, coreS, selfCoef1, selfCoef2]
  simp only [invP, invQ, invR, shift₁, shift₂, det_wide]
  simp only [coefficient, wide, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  simp only [selfN1, selfN2, gU, ga, gS, gc]
  ring
end Trace

/-- The ladder integrand is a Gaussian moment. -/
theorem traceL : TraceL := fun w hw => ⟨Trace.energy_wide w, Trace.ladder_core hw⟩
/-- The self-energy integrand is a Gaussian moment. -/
theorem traceS : TraceS := fun w hw => ⟨Trace.energy_wide w, Trace.self_core hw⟩
/-- The corner integrand is a Gaussian moment. -/
theorem traceC : TraceC := fun q hq => ⟨Trace.energy_corner q, Trace.corner_core hq⟩
/-- The crossed integrand is a Gaussian moment. -/
theorem traceX : TraceX := fun z hz => ⟨Trace.energy_cross z, Trace.cross_core hz⟩
end
end QED.ChainPilot.Twin.Space
end
