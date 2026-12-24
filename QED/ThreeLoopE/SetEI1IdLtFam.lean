/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1IdLtTab
public import QED.ThreeLoopE.SetEI1IdTab
public import QED.ThreeLoopE.SetEI1USliceFamily

/-!
# The families of the steps in `s` and `g`, chart `lt`

* `idLt_familyS`, `idLt_familyG`: the tables `idLtS`, `idLtG` belong to families of rational
  letters. A gap is proved from the factorization of the difference of two letters
  (`idLt_gap_of_prod`), not from the derivatives.
* `idLt_lim`: the letters in `s` are the letters `i1IdLim` in the chart.
* `idLtKerS_eq`, `idLtKerG_eq`: the kernels of the letters of `WB1`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

/-- The letters of the step in `s`, as ratios of polynomials. -/
def idLtRatS (g : ℝ) : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 1, [(g + 1) ^ 6 * (2 * g + 1), g ^ 2 * (g + 1) ^ 4 * (2 * g ^ 2 + 6 * g + 3), g ^ 4 *
      (g + 1) ^ 2 * (4 * g ^ 2 + 6 * g + 3), g ^ 6 * (2 * g ^ 2 + 2 * g + 1)], [g ^ 2 * (g + 1) ^ 4
      * (2 * g + 1), g ^ 4 * (g ^ 4 + 8 * g ^ 3 + 12 * g ^ 2 + 8 * g + 2), g ^ 6 * (2 * g ^ 2 + 2 *
      g + 1)]⟩
  | 3 => ⟨0, 1, [(g + 1) ^ 2, g ^ 2], [g ^ 2]⟩
  | 4 => ⟨0, 0, [(g + 1) ^ 6 * (2 * g + 1), g ^ 2 * (g + 1) ^ 4 * (2 * g ^ 2 + 6 * g + 3), g ^ 4 *
      (g + 1) ^ 2 * (4 * g ^ 2 + 6 * g + 3), g ^ 6 * (2 * g ^ 2 + 2 * g + 1)], [g ^ 4 * (g + 1) ^
      4]⟩
  | 5 => ⟨1, 0, [g ^ 6], [(g + 1) ^ 4 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 4, g ^ 4 * (2 * g ^ 2 +
      2 * g + 1)]⟩
  | 6 => ⟨0, 1, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4], [g ^ 2 * (2 * g + 1),
      g ^ 4]⟩
  | 7 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4], [g ^ 2 * (g + 1) ^ 2]⟩
  | 8 => ⟨1, 0, [g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4]⟩
  | 9 => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (2 * g ^ 2 + 2 * g + 1)], [(g + 1) ^ 4, g ^ 2 *
      (2 * g ^ 2 + 2 * g + 1)]⟩
  | 10 => ⟨1, 0, [g ^ 2 * (2 * g + 1), g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2,
      g ^ 4]⟩
  | 11 => ⟨1, 0, [g ^ 4 * (2 * g + 1), g ^ 6], [(g + 1) ^ 4 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 4,
      g ^ 4 * (2 * g ^ 2 + 2 * g + 1)]⟩
  | 12 => ⟨0, 1, [(g + 1) ^ 4 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 4, g ^ 4 * (2 * g ^ 2 + 2 * g +
      1)], [g ^ 2 * (g + 1) ^ 4, g ^ 4 * (2 * g ^ 2 + 2 * g + 1)]⟩
  | 13 => ⟨0, 1, [(g + 1) ^ 4 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 4, g ^ 4 * (2 * g ^ 2 + 2 * g +
      1)], [g ^ 4 * (2 * g + 1), g ^ 6]⟩
  | 14 => ⟨0, 0, [2 * g + 1, g ^ 2], [g ^ 2]⟩
  | 15 => ⟨0, 0, [(g + 1) ^ 2, g ^ 2], [g ^ 2]⟩
  | 16 => ⟨0, 0, [(g + 1) ^ 2, g ^ 2], [2 * g + 1, g ^ 2]⟩
  | 17 => ⟨0, 1, [2 * g + 1, g ^ 2], [g ^ 2]⟩
  | 18 => ⟨1, 0, [g ^ 2], [(g + 1) ^ 2, g ^ 2]⟩
  | 19 => ⟨1, 0, [g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (2 * g ^ 2 + 2 * g + 1)]⟩
  | 20 => ⟨1, 0, [g ^ 2 * (g + 1) ^ 2, g ^ 4], [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2,
      g ^ 4]⟩
  | 21 => ⟨0, 0, [(g + 1) ^ 4, 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4], [g ^ 4]⟩
  | 22 => ⟨0, 1, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4], [g ^ 2 * (g + 1) ^ 2,
      g ^ 4]⟩
  | 23 => ⟨0, 0, [2 * g + 1, g ^ 2], [(g + 1) ^ 2, g ^ 2]⟩
  | 24 => ⟨0, 1, [(g + 1) ^ 2 * (2 * g + 1), g ^ 2 * (2 * g ^ 2 + 2 * g + 1)], [g ^ 4]⟩
  | _ => ⟨0, 0, [(g + 1) ^ 2 * (2 * g + 1), 2 * g ^ 2 * (g + 1) ^ 2, g ^ 4], [(g + 1) ^ 4, 2 * g ^
      2 * (g + 1) ^ 2, g ^ 4]⟩

/-- The letters of the step in `g`, as ratios of polynomials. -/
def idLtRatG : ℕ → RatLetter
  | 0 => ⟨0, 0, [], [1]⟩
  | 1 => ⟨0, 0, [1], [1]⟩
  | 2 => ⟨0, 2, [1, 2, 1], [1]⟩
  | 3 => ⟨0, 4, [1, 4, 5, 2], [1]⟩
  | 4 => ⟨6, 0, [1], [1, 6, 14, 16, 9, 2]⟩
  | 5 => ⟨0, 2, [1, 2], [1]⟩
  | 6 => ⟨4, 0, [1], [1, 4, 5, 2]⟩
  | 7 => ⟨0, 0, [1, 2], [1, 2, 1]⟩
  | 8 => ⟨2, 0, [1], [1, 2, 1]⟩
  | 9 => ⟨4, 0, [1], [1, 4, 6, 4, 1]⟩
  | 10 => ⟨0, 4, [1, 4, 6, 4, 1], [1]⟩
  | 11 => ⟨0, 0, [1, 2, 1], [1, 2]⟩
  | _ => ⟨2, 0, [1], [1, 2]⟩

/-- The kernels of the step in `s`, except the last, are `1 / (y + idLtRootS g k)`. -/
noncomputable def idLtRootS (g : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (g + 1) ^ 2 / (g ^ 2)
  | 2 => (g + 1) / (g ^ 2)
  | 3 => (g + 1) * (2 * g + 1) / (g ^ 2)
  | 4 => (g + 1) ^ 2 * (2 * g + 1) / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1))
  | 5 => (2 * g + 1) / (g ^ 2)
  | 6 => (g + 1) ^ 3 / (g ^ 2 * (g ^ 2 + g + 1))
  | 7 => (g + 1) ^ 3 * (2 * g + 1) / (g ^ 2 * (3 * g ^ 2 + 3 * g + 1))
  | 8 => (g + 1) ^ 4 / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1))
  | 9 => (2 * g + 1) / (2 * g ^ 2)
  | 10 => (g + 1) ^ 4 * (2 * g + 1) / (g ^ 2 * (g ^ 4 + 6 * g ^ 3 + 7 * g ^ 2 + 4 * g + 1))
  | _ => (g + 1) ^ 4 / (g ^ 2 * (3 * g ^ 2 + 2 * g + 1))

/-- The quadratic polynomial of the last kernel in `s`. -/
def idLtQ (g y : ℝ) : ℝ :=
  g ^ 4 * (3 * g ^ 2 + 2 * g + 1) * y ^ 2 + g ^ 2 * (g ^ 2 + 4 * g + 2) * (2 * g ^ 2 + 2 * g + 1) *
    y + (g + 1) ^ 4 * (2 * g + 1)

/-- The kernels of the step in `s`. -/
noncomputable def idLtKerS (g : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if k < 12 then (y + idLtRootS g k)⁻¹ else
    (2 * g ^ 4 * (3 * g ^ 2 + 2 * g + 1) * y + g ^ 2 * (g ^ 2 + 4 * g + 2) * (2 * g ^ 2 + 2 * g +
      1)) / idLtQ g y

/-- The roots of the step in `g`. -/
noncomputable def idLtRootG : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 1 / 2

/-- The kernels of the step in `g`. -/
noncomputable def idLtKerG (k : ℕ) (y : ℝ) : ℝ := (y + idLtRootG k)⁻¹

/-- The limits of the letters at `g = 0`. -/
def idLtLimG : ℕ → ℝ
  | 0 => 0
  | _ => 1

variable {g y : ℝ}

/-! ### The values of the letters -/

theorem idLtS_val0 : (idLtRatS g 0).val y = 0 := by sl_unfold [idLtRatS]

theorem idLtS_val1 : (idLtRatS g 1).val y = 1 := by
  sl_unfold [idLtRatS]

theorem idLtS_val2 : (idLtRatS g 2).val y = (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 * (2
    * g + 1)) * (g ^ 2 * y + (g + 1) ^ 2) ^ 2 / (y * g ^ 2 * (g ^ 2 * y + (2 * g + 1)) * (g ^ 2 *
    (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 4)) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val3 : (idLtRatS g 3).val y = (g ^ 2 * y + (g + 1) ^ 2) / (y * g ^ 2) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val4 : (idLtRatS g 4).val y = (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 * (2
    * g + 1)) * (g ^ 2 * y + (g + 1) ^ 2) ^ 2 / (g ^ 4 * (g + 1) ^ 4) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val5 : (idLtRatS g 5).val y = y * g ^ 6 / ((g ^ 2 * y + (g + 1) ^ 2) * (g ^ 2 * (2 *
    g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 * (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val6 : (idLtRatS g 6).val y = (g ^ 2 * y + (g + 1)) * (g ^ 2 * y + (g + 1) * (2 * g +
    1)) / (y * g ^ 2 * (g ^ 2 * y + (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val7 : (idLtRatS g 7).val y = (g ^ 2 * y + (g + 1)) * (g ^ 2 * y + (g + 1) * (2 * g +
    1)) / (g ^ 2 * (g + 1) ^ 2) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val8 : (idLtRatS g 8).val y = y * g ^ 4 / ((g ^ 2 * y + (g + 1)) * (g ^ 2 * y + (g +
    1) * (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val9 : (idLtRatS g 9).val y = (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 * (2
    * g + 1)) / ((g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 4)) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val10 : (idLtRatS g 10).val y = y * g ^ 2 * (g ^ 2 * y + (2 * g + 1)) / ((g ^ 2 * y +
    (g + 1)) * (g ^ 2 * y + (g + 1) * (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val11 : (idLtRatS g 11).val y = y * g ^ 4 * (g ^ 2 * y + (2 * g + 1)) / ((g ^ 2 * y +
    (g + 1) ^ 2) * (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 * (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val12 : (idLtRatS g 12).val y = (g ^ 2 * y + (g + 1) ^ 2) * (g ^ 2 * (2 * g ^ 2 + 2 *
    g + 1) * y + (g + 1) ^ 2 * (2 * g + 1)) / (y * g ^ 2 * (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y +
    (g + 1) ^ 4)) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val13 : (idLtRatS g 13).val y = (g ^ 2 * y + (g + 1) ^ 2) * (g ^ 2 * (2 * g ^ 2 + 2 *
    g + 1) * y + (g + 1) ^ 2 * (2 * g + 1)) / (y * g ^ 4 * (g ^ 2 * y + (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val14 : (idLtRatS g 14).val y = (g ^ 2 * y + (2 * g + 1)) / (g ^ 2) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val15 : (idLtRatS g 15).val y = (g ^ 2 * y + (g + 1) ^ 2) / (g ^ 2) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val16 : (idLtRatS g 16).val y = (g ^ 2 * y + (g + 1) ^ 2) / ((g ^ 2 * y + (2 * g +
    1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val17 : (idLtRatS g 17).val y = (g ^ 2 * y + (2 * g + 1)) / (y * g ^ 2) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val18 : (idLtRatS g 18).val y = y * g ^ 2 / ((g ^ 2 * y + (g + 1) ^ 2)) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val19 : (idLtRatS g 19).val y = y * g ^ 4 / ((g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y +
    (g + 1) ^ 2 * (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val20 : (idLtRatS g 20).val y = y * g ^ 2 * (g ^ 2 * y + (g + 1) ^ 2) / ((g ^ 2 * y +
    (g + 1)) * (g ^ 2 * y + (g + 1) * (2 * g + 1))) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val21 : (idLtRatS g 21).val y = (g ^ 2 * y + (g + 1) ^ 2) ^ 2 / (g ^ 4) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val22 : (idLtRatS g 22).val y = (g ^ 2 * y + (g + 1)) * (g ^ 2 * y + (g + 1) * (2 * g
    + 1)) / (y * g ^ 2 * (g ^ 2 * y + (g + 1) ^ 2)) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val23 : (idLtRatS g 23).val y = (g ^ 2 * y + (2 * g + 1)) / ((g ^ 2 * y + (g + 1) ^
    2)) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val24 : (idLtRatS g 24).val y = (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 *
    (2 * g + 1)) / (y * g ^ 4) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtS_val25 : (idLtRatS g 25).val y = (g ^ 2 * y + (g + 1)) * (g ^ 2 * y + (g + 1) * (2 * g
    + 1)) / ((g ^ 2 * y + (g + 1) ^ 2) ^ 2) := by
  sl_unfold [idLtRatS]
  ring

theorem idLtG_val0 : (idLtRatG 0).val y = 0 := by sl_unfold [idLtRatG]

theorem idLtG_val1 : (idLtRatG 1).val y = 1 := by
  sl_unfold [idLtRatG]

theorem idLtG_val2 : (idLtRatG 2).val y = (y + 1) ^ 2 / (y ^ 2) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val3 : (idLtRatG 3).val y = (2 * y + 1) * (y + 1) ^ 2 / (y ^ 4) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val4 : (idLtRatG 4).val y = y ^ 6 / ((2 * y + 1) * (y + 1) ^ 4) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val5 : (idLtRatG 5).val y = (2 * y + 1) / (y ^ 2) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val6 : (idLtRatG 6).val y = y ^ 4 / ((2 * y + 1) * (y + 1) ^ 2) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val7 : (idLtRatG 7).val y = (2 * y + 1) / ((y + 1) ^ 2) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val8 : (idLtRatG 8).val y = y ^ 2 / ((y + 1) ^ 2) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val9 : (idLtRatG 9).val y = y ^ 4 / ((y + 1) ^ 4) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val10 : (idLtRatG 10).val y = (y + 1) ^ 4 / (y ^ 4) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val11 : (idLtRatG 11).val y = (y + 1) ^ 2 / ((2 * y + 1)) := by
  sl_unfold [idLtRatG]
  ring

theorem idLtG_val12 : (idLtRatG 12).val y = y ^ 2 / ((2 * y + 1)) := by
  sl_unfold [idLtRatG]
  ring

/-! ### The kernels -/

theorem idLtQ_pos (hg : 0 < g) (hy : 0 ≤ y) : 0 < idLtQ g y := by unfold idLtQ; positivity

theorem idLtRootS_pos (hg : 0 < g) (k : ℕ) (h : 0 < k) : 0 < idLtRootS g k := by
  match k, h with
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | _ + 11, _ =>
    simp only [idLtRootS]; positivity

theorem idLtRootG_pos (k : ℕ) (h : 0 < k) : 0 < idLtRootG k := by
  match k, h with
  | 1, _ | _ + 2, _ => simp only [idLtRootG]; positivity

theorem idLtKerS_good (hg : 0 < g) (B : ℝ) (k : ℕ) : MwordGood (idLtKerS g) 0 B k := by
  by_cases hk : k < 12
  · have e : idLtKerS g k = mwordKernel (idLtRootS g k) := by
      funext y; simp [idLtKerS, hk, mwordKernel]
    have h0 : 0 ≤ idLtRootS g k := by
      rcases k.eq_zero_or_pos with rfl | h
      · exact le_rfl
      · exact (idLtRootS_pos hg k h).le
    have hG := mwordGood_real (B := B) (Or.inl h0)
    refine ⟨fun h t => by simp [h, idLtKerS, idLtRootS], e ▸ hG.cont, fun h b hb => ?_⟩
    rw [e]
    exact hG.bdd (idLtRootS_pos hg k (Nat.pos_of_ne_zero h)).ne' b hb
  · have hc (b : ℝ) : ContinuousOn (idLtKerS g k) (Icc 0 b) := by
      have e : idLtKerS g k = fun y =>
          (2 * g ^ 4 * (3 * g ^ 2 + 2 * g + 1) * y +
            g ^ 2 * (g ^ 2 + 4 * g + 2) * (2 * g ^ 2 + 2 * g + 1)) / idLtQ g y := by
        funext y; simp [idLtKerS, hk]
      rw [e]
      exact ContinuousOn.div (by fun_prop) (by unfold idLtQ; fun_prop)
        fun y hy => (idLtQ_pos hg hy.1).ne'
    refine ⟨fun h => absurd (h ▸ (by simp : 0 < 12)) hk,
      (hc B).mono Ioo_subset_Icc_self, fun _ b _ => ?_⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc b)
    exact ⟨M, fun t ht => hM t ⟨ht.1.le, ht.2⟩⟩

theorem idLtKerG_good (B : ℝ) (k : ℕ) : MwordGood idLtKerG 0 B k := by
  have h0 : 0 ≤ idLtRootG k := by
    rcases k.eq_zero_or_pos with rfl | h
    · exact le_rfl
    · exact (idLtRootG_pos k h).le
  have hG := mwordGood_real (B := B) (Or.inl h0)
  exact ⟨fun h t => by simp [h, idLtKerG, idLtRootG], hG.cont,
    fun h b hb => hG.bdd (idLtRootG_pos k (Nat.pos_of_ne_zero h)).ne' b hb⟩

/-! ### The gaps -/

/-- A function that is a constant times a product of powers has the logarithmic derivative given
by the exponents. -/
theorem idLt_gap_of_prod {K p : ℕ → ℝ → ℝ} {l : List (ℕ × ℤ)} {f : ℝ → ℝ} {f' C y : ℝ}
    (hp : ∀ k, p k y ≠ 0 ∧ HasDerivAt (p k) (K k y * p k y) y)
    (hf : ∀ᶠ z in 𝓝 y, f z = C * (l.map fun k => p k.1 z ^ k.2).prod) (hd : HasDerivAt f f' y) :
    (l.map fun k => (k.2 : ℝ) * K k.1 y).sum * f y = f' := by
  have h (l : List (ℕ × ℤ)) : HasDerivAt (fun z => (l.map fun k => p k.1 z ^ k.2).prod)
      ((l.map fun k => (k.2 : ℝ) * K k.1 y).sum * (l.map fun k => p k.1 y ^ k.2).prod) y := by
    induction l with
    | nil => simpa using hasDerivAt_const y (1 : ℝ)
    | cons a l ih =>
      have h1 := ((hasDerivAt_zpow a.2 _ (.inl (hp a.1).1)).comp y (hp a.1).2).mul ih
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine h1.congr_deriv ?_
      simp only [Function.comp, zpow_sub_one₀ (hp a.1).1]
      field_simp [(hp a.1).1]
  rw [← (((h l).const_mul C).congr_of_eventuallyEq hf).unique hd, hf.self_of_nhds]
  ring

/-- The functions whose logarithmic derivatives are the kernels in `s`. -/
noncomputable def idLtPS (g : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  if k < 12 then y + idLtRootS g k else idLtQ g y

theorem idLtPS_deriv (hg : 0 < g) (hy : 0 < y) (k : ℕ) :
    idLtPS g k y ≠ 0 ∧ HasDerivAt (idLtPS g k) (idLtKerS g k y * idLtPS g k y) y := by
  by_cases hk : k < 12
  · have e : idLtPS g k = fun y => y + idLtRootS g k := by funext y; simp [idLtPS, hk]
    have h : y + idLtRootS g k ≠ 0 := by
      rcases k.eq_zero_or_pos with rfl | h
      · simpa [idLtRootS] using hy.ne'
      · exact (add_pos hy (idLtRootS_pos hg k h)).ne'
    rw [e]
    refine ⟨h, ((hasDerivAt_id y).add_const _).congr_deriv ?_⟩
    simp [idLtKerS, hk, inv_mul_cancel₀ h]
  · have e : idLtPS g k = idLtQ g := by funext y; simp [idLtPS, hk]
    have h := (idLtQ_pos hg hy.le).ne'
    rw [e]
    refine ⟨h, ?_⟩
    have h1 := ((((hasDerivAt_id y).pow 2).const_mul (g ^ 4 * (3 * g ^ 2 + 2 * g + 1))).add
      ((hasDerivAt_id y).const_mul
        (g ^ 2 * (g ^ 2 + 4 * g + 2) * (2 * g ^ 2 + 2 * g + 1)))).add_const
        ((g + 1) ^ 4 * (2 * g + 1))
    refine (h1.congr_deriv ?_)
    simp only [idLtKerS, hk, ite_false, div_mul_cancel₀ _ h]
    simp only [id]
    push_cast
    ring

theorem idLtRatS_pos (hg : 0 < g) (hy : 0 < y) (i : ℕ) (h0 : 0 < i) (hi : i < 26) :
    0 < (idLtRatS g i).num y ∧ 0 < (idLtRatS g i).den y := by
  interval_cases i <;> sl_unfold [idLtRatS] <;> constructor <;> positivity

theorem idLtRatG_pos (hy : 0 < y) (i : ℕ) (h0 : 0 < i) (hi : i < 13) :
    0 < (idLtRatG i).num y ∧ 0 < (idLtRatG i).den y := by
  interval_cases i <;> sl_unfold [idLtRatG] <;> constructor <;> positivity

theorem idLtRatS_deriv (hg : 0 < g) (hy : 0 < y) (i : ℕ) (hi : i < 26) :
    HasDerivAt (idLtRatS g i).val ((idLtRatS g i).val' y) y := by
  refine RatLetter.val_hasDerivAt ?_
  rcases i.eq_zero_or_pos with rfl | h
  · sl_unfold [idLtRatS]; exact one_ne_zero
  · exact (idLtRatS_pos hg hy i h hi).2.ne'

theorem idLtRatG_deriv (hy : 0 < y) (i : ℕ) (hi : i < 13) :
    HasDerivAt (idLtRatG i).val ((idLtRatG i).val' y) y := by
  refine RatLetter.val_hasDerivAt ?_
  rcases i.eq_zero_or_pos with rfl | h
  · sl_unfold [idLtRatG]; exact one_ne_zero
  · exact (idLtRatG_pos hy i h hi).2.ne'

/-- One gap in `s` from the factorization of the difference of the letters. -/
theorem idLtS_gap (hg : 0 < g) (hy : 0 < y) {i j : ℕ} {l : List (ℕ × ℤ)} (C : ℝ) (hi : i < 26)
    (hj : j < 26) (h : ∀ z > 0, (idLtRatS g i).val z - (idLtRatS g j).val z =
      C * (l.map fun k => idLtPS g k.1 z ^ k.2).prod) :
    SlGap (idLtKerS g) (idLtRatS g) y (i, j, l) :=
  idLt_gap_of_prod (idLtPS_deriv hg hy) ((lt_mem_nhds hy).mono h)
    ((idLtRatS_deriv hg hy i hi).sub (idLtRatS_deriv hg hy j hj))

/-- One gap in `g` from the factorization of the difference of the letters. -/
theorem idLtG_gap (hy : 0 < y) {i j : ℕ} {l : List (ℕ × ℤ)} (C : ℝ) (hi : i < 13)
    (hj : j < 13) (h : ∀ z > 0, (idLtRatG i).val z - (idLtRatG j).val z =
      C * (l.map fun k => (z + idLtRootG k.1) ^ k.2).prod) :
    SlGap idLtKerG idLtRatG y (i, j, l) := by
  refine idLt_gap_of_prod (p := fun k z => z + idLtRootG k) (fun k => ?_) ((lt_mem_nhds hy).mono h)
    ((idLtRatG_deriv hy i hi).sub (idLtRatG_deriv hy j hj))
  have h : y + idLtRootG k ≠ 0 := by
    rcases k.eq_zero_or_pos with rfl | h
    · simpa [idLtRootG] using hy.ne'
    · exact (add_pos hy (idLtRootG_pos k h)).ne'
  refine ⟨h, ((hasDerivAt_id y).add_const _).congr_deriv ?_⟩
  simp [idLtKerG, inv_mul_cancel₀ h]

theorem idLtPS0 : idLtPS g 0 y = y := by
  simp [idLtPS, idLtRootS]

theorem idLtPS1 (hg : 0 < g) : idLtPS g 1 y = (g ^ 2 * y + (g + 1) ^ 2) / g ^ 2 := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS2 (hg : 0 < g) : idLtPS g 2 y = (g ^ 2 * y + (g + 1)) / g ^ 2 := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS3 (hg : 0 < g) : idLtPS g 3 y = (g ^ 2 * y + (g + 1) * (2 * g + 1)) / g ^ 2 := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS4 (hg : 0 < g) : idLtPS g 4 y = (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 2 *
    (2 * g + 1)) / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1)) := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS5 (hg : 0 < g) : idLtPS g 5 y = (g ^ 2 * y + (2 * g + 1)) / g ^ 2 := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS6 (hg : 0 < g) : idLtPS g 6 y = (g ^ 2 * (g ^ 2 + g + 1) * y + (g + 1) ^ 3) / (g ^ 2
    * (g ^ 2 + g + 1)) := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS7 (hg : 0 < g) : idLtPS g 7 y = (g ^ 2 * (3 * g ^ 2 + 3 * g + 1) * y + (g + 1) ^ 3 *
    (2 * g + 1)) / (g ^ 2 * (3 * g ^ 2 + 3 * g + 1)) := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS8 (hg : 0 < g) : idLtPS g 8 y = (g ^ 2 * (2 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 4) /
    (g ^ 2 * (2 * g ^ 2 + 2 * g + 1)) := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS9 (hg : 0 < g) : idLtPS g 9 y = (2 * g ^ 2 * y + (2 * g + 1)) / (2 * g ^ 2) := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS10 (hg : 0 < g) : idLtPS g 10 y = (g ^ 2 * (g ^ 4 + 6 * g ^ 3 + 7 * g ^ 2 + 4 * g +
    1) * y + (g + 1) ^ 4 * (2 * g + 1)) / (g ^ 2 * (g ^ 4 + 6 * g ^ 3 + 7 * g ^ 2 + 4 * g + 1)) :=
    by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS11 (hg : 0 < g) : idLtPS g 11 y = (g ^ 2 * (3 * g ^ 2 + 2 * g + 1) * y + (g + 1) ^ 4)
    / (g ^ 2 * (3 * g ^ 2 + 2 * g + 1)) := by
  rw [idLtPS, ite_eq_left (by norm_num)]; simp only [idLtRootS]; field_simp

theorem idLtPS12 : idLtPS g 12 y = idLtQ g y := by simp [idLtPS]

theorem idLtS_g0_1 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 1, []) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_nil, List.prod_nil, mul_one, idLtS_val0, idLtS_val1]
  field_simp
  ring

theorem idLtS_g0_2 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 2, [(0, -1), (1, 2), (4, 1), (5, -1), (8, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtS_val0, idLtS_val2, idLtPS0, idLtPS1 hg, idLtPS4 hg, idLtPS5 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g0_3 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 3, [(0, -1), (1, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val3, idLtPS0, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g0_4 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 4, [(1, 2), (4, 1)]) := by
  refine idLtS_gap hg hy (-(g ^ 2 * (2 * g ^ 2 + 2 * g + 1) / ((g + 1) ^ 4))) (by norm_num) (by
    norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_ofNat,
    idLtS_val0, idLtS_val4, idLtPS1 hg, idLtPS4 hg]
  field_simp
  ring

theorem idLtS_g0_5 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 5, [(0, 1), (1, -1), (4, -1)]) := by
  refine idLtS_gap hg hy (-(g ^ 2 / (2 * g ^ 2 + 2 * g + 1))) (by norm_num) (by norm_num) fun z hz
    => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val5, idLtPS0, idLtPS1 hg, idLtPS4 hg]
  field_simp
  ring

theorem idLtS_g0_6 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 6, [(0, -1), (2, 1), (3, 1), (5, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val6, idLtPS0, idLtPS2 hg, idLtPS3 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_7 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 7, [(2, 1), (3, 1)]) := by
  refine idLtS_gap hg hy (-(g ^ 2 / ((g + 1) ^ 2))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one,
    idLtS_val0, idLtS_val7, idLtPS2 hg, idLtPS3 hg]
  field_simp
  ring

theorem idLtS_g0_8 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 8, [(0, 1), (2, -1), (3, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val8, idLtPS0, idLtPS2 hg, idLtPS3 hg]
  field_simp
  ring

theorem idLtS_g0_9 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 9, [(4, 1), (8, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val9, idLtPS4 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g0_10 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 10, [(0, 1), (2, -1), (3, -1), (5, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val10, idLtPS0, idLtPS2 hg, idLtPS3 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_11 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 11, [(0, 1), (1, -1), (4, -1), (5, 1)]) := by
  refine idLtS_gap hg hy (-(g ^ 2 / (2 * g ^ 2 + 2 * g + 1))) (by norm_num) (by norm_num) fun z hz
    => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val11, idLtPS0, idLtPS1 hg, idLtPS4 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_12 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 12, [(0, -1), (1, 1), (4, 1), (8, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val12, idLtPS0, idLtPS1 hg, idLtPS4 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g0_13 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 13, [(0, -1), (1, 1), (4, 1), (5, -1)]) := by
  refine idLtS_gap hg hy (-((2 * g ^ 2 + 2 * g + 1) / (g ^ 2))) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val13, idLtPS0, idLtPS1 hg, idLtPS4 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_14 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 14, [(5, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one,
    idLtS_val0, idLtS_val14, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_15 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 15, [(1, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_one,
    idLtS_val0, idLtS_val15, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g0_16 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 16, [(1, 1), (5, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val16, idLtPS1 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 17, [(0, -1), (5, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val17, idLtPS0, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_18 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 18, [(0, 1), (1, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val18, idLtPS0, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g0_19 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 19, [(0, 1), (4, -1)]) := by
  refine idLtS_gap hg hy (-(g ^ 2 / (2 * g ^ 2 + 2 * g + 1))) (by norm_num) (by norm_num) fun z hz
    => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val19, idLtPS0, idLtPS4 hg]
  field_simp
  ring

theorem idLtS_g0_20 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 20, [(0, 1), (1, 1), (2, -1), (3, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val20, idLtPS0, idLtPS1 hg, idLtPS2 hg, idLtPS3 hg]
  field_simp
  ring

theorem idLtS_g0_21 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 21, [(1, 2)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_ofNat,
    idLtS_val0, idLtS_val21, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g0_22 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 22, [(0, -1), (1, -1), (2, 1), (3, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val22, idLtPS0, idLtPS1 hg, idLtPS2 hg, idLtPS3 hg]
  field_simp
  ring

theorem idLtS_g0_23 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 23, [(1, -1), (5, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val23, idLtPS1 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g0_24 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 24, [(0, -1), (4, 1)]) := by
  refine idLtS_gap hg hy (-((2 * g ^ 2 + 2 * g + 1) / (g ^ 2))) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val0, idLtS_val24, idLtPS0, idLtPS4 hg]
  field_simp
  ring

theorem idLtS_g0_25 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (0, 25, [(1, -2), (2, 1), (3, 1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtS_val0, idLtS_val25, idLtPS1 hg, idLtPS2 hg, idLtPS3 hg]
  field_simp
  ring

theorem idLtS_g1_2 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 2, [(0, -1), (5, -1), (6, 1), (7, 1), (8, -1)]) := by
  refine idLtS_gap hg hy (-((g ^ 2 + g + 1) * (3 * g ^ 2 + 3 * g + 1) / (g ^ 2 * (2 * g ^ 2 + 2 * g
    + 1)))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val2, idLtPS0, idLtPS5 hg, idLtPS6 hg, idLtPS7 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g1_3 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 3, [(0, -1)]) := by
  refine idLtS_gap hg hy (-((g + 1) ^ 2 / (g ^ 2))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val1, idLtS_val3, idLtPS0]
  field_simp
  ring

theorem idLtS_g1_5 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 5, [(1, -1), (4, -1), (5, 1), (8, 1)]) := by
  refine idLtS_gap hg hy 1 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val5, idLtPS1 hg, idLtPS4 hg, idLtPS5 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g1_6 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 6, [(0, -1), (4, 1), (5, -1)]) := by
  refine idLtS_gap hg hy (-((2 * g ^ 2 + 2 * g + 1) / (g ^ 2))) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val6, idLtPS0, idLtPS4 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g1_8 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 8, [(1, 1), (2, -1), (3, -1), (5, 1)]) := by
  refine idLtS_gap hg hy 1 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val8, idLtPS1 hg, idLtPS2 hg, idLtPS3 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g1_9 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 9, [(8, -1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1)) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val1, idLtS_val9, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g1_12 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 12, [(0, -1), (5, 1), (8, -1)]) := by
  refine idLtS_gap hg hy (-((g + 1) ^ 4 / (g ^ 2 * (2 * g ^ 2 + 2 * g + 1)))) (by norm_num) (by
    norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val12, idLtPS0, idLtPS5 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g1_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 17, [(0, -1)]) := by
  refine idLtS_gap hg hy (-((2 * g + 1) / (g ^ 2))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val1, idLtS_val17, idLtPS0]
  field_simp
  ring

theorem idLtS_g1_18 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 18, [(1, -1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (g ^ 2)) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val1, idLtS_val18, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g1_19 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 19, [(4, -1), (5, 1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1)) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val19, idLtPS4 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g1_20 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 20, [(2, -1), (3, -1), (5, 1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (g ^ 2)) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val20, idLtPS2 hg, idLtPS3 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g1_22 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 22, [(0, -1), (1, -1), (5, 1)]) := by
  refine idLtS_gap hg hy (-((g + 1) ^ 2 / (g ^ 2))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val1, idLtS_val22, idLtPS0, idLtPS1 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g1_23 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 23, [(1, -1)]) := by
  refine idLtS_gap hg hy 1 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val1, idLtS_val23, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g1_25 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (1, 25, [(1, -2)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (g ^ 2)) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtS_val1, idLtS_val25, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g2_3 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (2, 3, [(1, 1), (5, -1), (8, -1)]) := by
  refine idLtS_gap hg hy (g ^ 2 / (2 * g ^ 2 + 2 * g + 1)) (by norm_num) (by norm_num) fun z hz =>
    ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val2, idLtS_val3, idLtPS1 hg, idLtPS5 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g2_12 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (2, 12, [(0, -1), (1, 1), (4, 1), (5, -1), (8, -1)]) := by
  refine idLtS_gap hg hy 1 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val2, idLtS_val12, idLtPS0, idLtPS1 hg, idLtPS4 hg, idLtPS5 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g2_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (2, 17, [(12, 1), (0, -1), (5, -1), (8, -1)]) := by
  refine idLtS_gap hg hy (1 / (g ^ 4 * (2 * g ^ 2 + 2 * g + 1))) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val2, idLtS_val17, idLtPS0, idLtPS5 hg, idLtPS8 hg, idLtPS12]
  unfold idLtQ
  field_simp
  ring

theorem idLtS_g3_6 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (3, 6, [(5, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val3, idLtS_val6, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g3_9 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (3, 9, [(0, -1), (8, -1), (11, 1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 * (3 * g ^ 2 + 2 * g + 1) / (g ^ 2 * (2 * g ^ 2 + 2 * g +
    1))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val3, idLtS_val9, idLtPS0, idLtPS8 hg, idLtPS11 hg]
  field_simp
  ring

theorem idLtS_g3_12 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (3, 12, [(0, -1), (1, 1), (8, -1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (2 * g ^ 2 + 2 * g + 1)) (by norm_num) (by norm_num) fun z
    hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val3, idLtS_val12, idLtPS0, idLtPS1 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g3_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (3, 17, [(0, -1)]) := by
  refine idLtS_gap hg hy 1 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val3, idLtS_val17, idLtPS0]
  field_simp
  ring

theorem idLtS_g3_22 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (3, 22, [(0, -1), (1, -1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (g ^ 2)) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val3, idLtS_val22, idLtPS0, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g3_23 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (3, 23, [(0, -1), (1, -1), (8, 1)]) := by
  refine idLtS_gap hg hy ((2 * g ^ 2 + 2 * g + 1) / (g ^ 2)) (by norm_num) (by norm_num) fun z hz
    => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val3, idLtS_val23, idLtPS0, idLtPS1 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g6_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (6, 17, [(0, -1), (5, -1), (9, 1)]) := by
  refine idLtS_gap hg hy 2 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val6, idLtS_val17, idLtPS0, idLtPS5 hg, idLtPS9 hg]
  field_simp
  ring

theorem idLtS_g6_22 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (6, 22, [(0, -1), (1, -1), (2, 1), (3, 1), (5, -1)]) := by
  refine idLtS_gap hg hy 1 (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val6, idLtS_val22, idLtPS0, idLtPS1 hg, idLtPS2 hg, idLtPS3 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_g9_12 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (9, 12, [(0, -1), (4, 1), (8, -1)]) := by
  refine idLtS_gap hg hy (-((g + 1) ^ 2 / (g ^ 2))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val9, idLtS_val12, idLtPS0, idLtPS4 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g9_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (9, 17, [(0, -1), (8, -1), (10, 1)]) := by
  refine idLtS_gap hg hy (-((g ^ 4 + 6 * g ^ 3 + 7 * g ^ 2 + 4 * g + 1) / (g ^ 2 * (2 * g ^ 2 + 2 *
    g + 1)))) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val9, idLtS_val17, idLtPS0, idLtPS8 hg, idLtPS10 hg]
  field_simp
  ring

theorem idLtS_g9_23 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (9, 23, [(0, 1), (1, -1), (8, -1)]) := by
  refine idLtS_gap hg hy (g ^ 2 / (2 * g ^ 2 + 2 * g + 1)) (by norm_num) (by norm_num) fun z hz =>
    ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val9, idLtS_val23, idLtPS0, idLtPS1 hg, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g12_17 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (12, 17, [(8, -1)]) := by
  refine idLtS_gap hg hy (g ^ 2 / (2 * g ^ 2 + 2 * g + 1)) (by norm_num) (by norm_num) fun z hz =>
    ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val12, idLtS_val17, idLtPS8 hg]
  field_simp
  ring

theorem idLtS_g17_22 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (17, 22, [(1, -1)]) := by
  refine idLtS_gap hg hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    idLtS_val17, idLtS_val22, idLtPS1 hg]
  field_simp
  ring

theorem idLtS_g17_23 (hg : 0 < g) (hy : 0 < y) :
    SlGap (idLtKerS g) (idLtRatS g) y (17, 23, [(0, -1), (1, -1), (5, 1)]) := by
  refine idLtS_gap hg hy ((g + 1) ^ 2 / (g ^ 2)) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_one, idLtS_val17, idLtS_val23, idLtPS0, idLtPS1 hg, idLtPS5 hg]
  field_simp
  ring

theorem idLtS_gaps (hg : 0 < g) (hy : 0 < y) : ∀ p ∈ idLtS.gaps, SlGap (idLtKerS g) (idLtRatS g) y
    p := by
  simp only [idLtS, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨idLtS_g0_1 hg hy, idLtS_g0_2 hg hy, idLtS_g0_3 hg hy, idLtS_g0_4 hg hy, idLtS_g0_5 hg hy,
    idLtS_g0_6 hg hy, idLtS_g0_7 hg hy, idLtS_g0_8 hg hy, idLtS_g0_9 hg hy, idLtS_g0_10 hg hy,
    idLtS_g0_11 hg hy, idLtS_g0_12 hg hy, idLtS_g0_13 hg hy, idLtS_g0_14 hg hy, idLtS_g0_15 hg hy,
    idLtS_g0_16 hg hy, idLtS_g0_17 hg hy, idLtS_g0_18 hg hy, idLtS_g0_19 hg hy, idLtS_g0_20 hg hy,
    idLtS_g0_21 hg hy, idLtS_g0_22 hg hy, idLtS_g0_23 hg hy, idLtS_g0_24 hg hy, idLtS_g0_25 hg hy,
    idLtS_g1_2 hg hy, idLtS_g1_3 hg hy, idLtS_g1_5 hg hy, idLtS_g1_6 hg hy, idLtS_g1_8 hg hy,
    idLtS_g1_9 hg hy, idLtS_g1_12 hg hy, idLtS_g1_17 hg hy, idLtS_g1_18 hg hy, idLtS_g1_19 hg hy,
    idLtS_g1_20 hg hy, idLtS_g1_22 hg hy, idLtS_g1_23 hg hy, idLtS_g1_25 hg hy, idLtS_g2_3 hg hy,
    idLtS_g2_12 hg hy, idLtS_g2_17 hg hy, idLtS_g3_6 hg hy, idLtS_g3_9 hg hy, idLtS_g3_12 hg hy,
    idLtS_g3_17 hg hy, idLtS_g3_22 hg hy, idLtS_g3_23 hg hy, idLtS_g6_17 hg hy, idLtS_g6_22 hg hy,
    idLtS_g9_12 hg hy, idLtS_g9_17 hg hy, idLtS_g9_23 hg hy, idLtS_g12_17 hg hy, idLtS_g17_22 hg
    hy, idLtS_g17_23 hg hy⟩

theorem idLtG_g0_1 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 1, []) := by
  refine idLtG_gap hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_nil, List.prod_nil, mul_one, idLtG_val0, idLtG_val1]
  field_simp
  ring

theorem idLtG_g0_2 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 2, [(0, -2), (1, 2)]) := by
  refine idLtG_gap hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val2, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_3 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 3, [(0, -4), (1, 2), (2, 1)]) := by
  refine idLtG_gap hy (-2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val3, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_4 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 4, [(0, 6), (1, -4), (2, -1)]) := by
  refine idLtG_gap hy (-1 / 2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val4, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_5 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 5, [(0, -2), (2, 1)]) := by
  refine idLtG_gap hy (-2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val5, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_6 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 6, [(0, 4), (1, -2), (2, -1)]) := by
  refine idLtG_gap hy (-1 / 2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val6, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_7 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 7, [(1, -2), (2, 1)]) := by
  refine idLtG_gap hy (-2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val7, idLtRootG]
  field_simp
  ring

theorem idLtG_g0_8 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 8, [(0, 2), (1, -2)]) := by
  refine idLtG_gap hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val8, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_9 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 9, [(0, 4), (1, -4)]) := by
  refine idLtG_gap hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val9, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_10 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 10, [(0, -4), (1, 4)]) := by
  refine idLtG_gap hy (-1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val10, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g0_11 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 11, [(1, 2), (2, -1)]) := by
  refine idLtG_gap hy (-1 / 2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val11, idLtRootG]
  field_simp
  ring

theorem idLtG_g0_12 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (0, 12, [(0, 2), (2, -1)]) := by
  refine idLtG_gap hy (-1 / 2) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val0, idLtG_val12, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g1_7 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (1, 7, [(0, 2), (1, -2)]) := by
  refine idLtG_gap hy (1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg,
    zpow_ofNat, idLtG_val1, idLtG_val7, idLtRootG, add_zero]
  field_simp
  ring

theorem idLtG_g2_5 (hy : 0 < y) :
    SlGap idLtKerG idLtRatG y (2, 5, []) := by
  refine idLtG_gap hy (1) (by norm_num) (by norm_num) fun z hz => ?_
  simp only [List.map_nil, List.prod_nil, mul_one, idLtG_val2, idLtG_val5]
  field_simp
  ring

theorem idLtG_gaps (hy : 0 < y) : ∀ p ∈ idLtG.gaps, SlGap idLtKerG idLtRatG y p := by
  simp only [idLtG, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨idLtG_g0_1 hy, idLtG_g0_2 hy, idLtG_g0_3 hy, idLtG_g0_4 hy, idLtG_g0_5 hy, idLtG_g0_6 hy,
    idLtG_g0_7 hy, idLtG_g0_8 hy, idLtG_g0_9 hy, idLtG_g0_10 hy, idLtG_g0_11 hy, idLtG_g0_12 hy,
    idLtG_g1_7 hy, idLtG_g2_5 hy⟩

/-! ### The families -/

/-- **The step in `s`.** -/
theorem idLt_familyS (hg : 0 < g) (B : ℝ) : MwordFamily idLtS B 0 (fun i => (idLtRatS g i).val)
    (fun i => (idLtRatS g i).val') (idLtKerS g)
    fun i => (idLtRatG i).val g := by
  refine mwordFamily_ratio rfl (fun i hi h0 y hy => idLtRatS_pos hg hy i h0 hi)
    (idLtKerS_good hg B) (fun p hp y hy => idLtS_gaps hg hy p hp) ?_ (fun i hi h0 => ?_)
    (fun i hi h0 => ?_) (by simp [idLtS])
  · exact idLtG_val0
  · simp only [idLtS, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [idLtS, idLtRatG] <;> positivity
  · simp only [idLtS, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [idLtS, idLtRatS, idLtRatG] <;>
      refine ⟨by positivity, by norm_num, ?_⟩ <;>
      first | trivial | ring1 | (field_simp; done) | (field_simp; ring1)

/-- **The step in `g`.** -/
theorem idLt_familyG (B : ℝ) : MwordFamily idLtG B 0 (fun i => (idLtRatG i).val)
    (fun i => (idLtRatG i).val') idLtKerG idLtLimG := by
  refine mwordFamily_ratio rfl (fun i hi h0 y hy => idLtRatG_pos hy i h0 hi)
    (idLtKerG_good B) (fun p hp y hy => idLtG_gaps hy p hp) ?_ (fun i hi h0 => ?_)
    (fun i hi h0 => ?_) (by simp [idLtG])
  · rfl
  · simp only [idLtG, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [idLtG, idLtLimG] <;> positivity
  · simp only [idLtG, List.length_cons, List.length_nil] at hi
    interval_cases i <;> sl_unfold [idLtG, idLtLimG, idLtRatG] <;> norm_num

/-! ### The letters and kernels of the tables -/

/-- **The letters at `u = 0` in the chart are the letters of the step in `s`.** -/
theorem idLt_lim (hg : 0 < g) {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : j < 26) :
    i1IdLim (s * g ^ 2) (2 * g + 1) (g ^ 2) j = (idLtRatS g j).val s := by
  interval_cases j
  · rw [idLtS_val0]; simp only [i1IdLim]
  · rw [idLtS_val1]; simp only [i1IdLim]
  · rw [idLtS_val2, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val3, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val4, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val5, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val6, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val7, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val8, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val9, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val10, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val11, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val12, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val13, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val14, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val15, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val16, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val17, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val18, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val19, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val20, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val21, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val22, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val23, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val24, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [idLtS_val25, i1IdLim, div_eq_div_iff (by positivity) (by positivity)]; ring

/-- The kernels in `s` of the letters of `WB1`. -/
theorem idLtKerS_eq (j : ℕ) (hj : j < 9) (y : ℝ) :
    idLtKerS g (idLtRs.getD j 0 - 1) y = (y + i1BSLt g j)⁻¹ := by
  interval_cases j <;> simp [idLtRs, idLtKerS, idLtRootS, i1BSLt]

/-- The kernels in `g` of the letters of `WB1`. -/
theorem idLtKerG_eq (j : ℕ) (hj : j < 3) (y : ℝ) :
    idLtKerG (idLtRg.getD j 0 - 1) y = (y + i1BGLt j)⁻¹ := by
  interval_cases j <;> simp [idLtRg, idLtKerG, idLtRootG, i1BGLt]

end QED.ThreeLoopE
