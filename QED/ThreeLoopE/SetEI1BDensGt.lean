/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRho
public import QED.ThreeLoopE.SetEI1BChartGt
public import QED.ThreeLoopE.SetEI1TabCorr
public import QED.Polylog.FinitePartCut
import Mathlib.Tactic.FieldSimp

/-!
# Side B, chart `gt`: the density

`i1BGt s w` is side B at `q = s`, `p = s + (1 + s) w`, as a density for `dlog s dlog w`, with the
rows of the table grouped so that every prefactor except the one of `i1BA` is bounded:
row 5 is `-48` times row 6 (`i1BGt_row5`), and `i1BA` is row 4 plus `61` times row 6.

* `i1BGt_eq`: the density is the table `i1TabWB2`.
* `I1BGtLimH`, `I1BGtLimPhi`: the limits at the origin and at `w = ∞`, as propositions.
-/

@[expose] public section

open MeasureTheory Real Set QED.Polylog Filter Topology

namespace QED.ThreeLoopE

/-- A table of the chart `gt` as a function of `s` and `w`. -/
noncomputable def i1BGtRow (T : List I1TabTerm) (s w : ℝ) : ℝ :=
  i1TabSum (i1WB2SGt (i1BG w)) i1WB2GGt T s (i1BG w)

/-- The numerator of the prefactor of row 6. -/
noncomputable def i1BGtN (s g : ℝ) : ℝ :=
  96 * g ^ 4 * s - 13 * g ^ 4 * s ^ 2 - (24 * g ^ 3 + 8 * g ^ 2 - 4 * g - 1) * (s + 1) ^ 2

/-- The density of side B in the chart `gt`, for `dlog s dlog w`. -/
noncomputable def i1BGt (s w : ℝ) : ℝ :=
  (i1BG w ^ 2 / (i1BG w + 1) ^ 2 * i1BGtRow i1WB2Gt1 s w +
    s / (s + (1 + s) * w) * i1BGtRow i1WB2Gt2 s w +
    i1BG w ^ 2 * s / ((i1BG w + 1) ^ 2 * (s + 1) * (s + (1 + s) * w)) * i1BGtRow i1WB2Gt3 s w +
    s / (w * (1 + s)) * (s / (s + (1 + s) * w)) * i1BGtRow i1BA s w +
    i1BGtN s (i1BG w) / (i1BG w ^ 2 * (i1BG w + 1) ^ 2 * (s + 1) * (s + (1 + s) * w)) *
      i1BGtRow i1WB2Gt6 s w) / 4

/-- Row 5 plus `48` times row 6. -/
def i1BGtR5 : List I1TabTerm := i1WB2Gt5 ++ i1WB2Gt6.map fun c => (48 * c.1, c.2)

theorem i1BGtR5_zero : i1BZero 48 i1BGtR5 = true := by decide +kernel

/-- Row 5 is `-48` times row 6. -/
theorem i1BGt_row5 (S G : ℕ → ℝ) (s g : ℝ) :
    i1TabSum S G i1WB2Gt5 s g = -48 * i1TabSum S G i1WB2Gt6 s g := by
  have h1 := i1BZero_sound (S := S) (G := G) (s := s) (g := g) i1BGtR5_zero
  have h2 : i1TabSum S G (i1WB2Gt6.map fun c => (48 * c.1, c.2)) s g =
      48 * i1TabSum S G i1WB2Gt6 s g := by
    simp only [i1TabSum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [i1BGtR5, i1TabSum_append, h2] at h1
  linarith

theorem i1BA_sum (S G : ℕ → ℝ) (s g : ℝ) :
    i1TabSum S G i1BA s g = i1TabSum S G i1WB2Gt4 s g + 61 * i1TabSum S G i1WB2Gt6 s g := by
  rw [i1BA, i1TabSum_append]
  congr 1
  simp only [i1TabSum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **The density is the table**, with the factor of the change from `p` to `w`. -/
theorem i1BGt_eq {s w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    i1TabWB2 (s + (1 + s) * w) s * ((1 + s) * w / (s + (1 + s) * w)) = i1BGt s w := by
  have hg := i1BG_pos hw
  have e := i1BG_eq hw
  have h := i1TabWB2_gt hs hg
  have h5 := i1BGt_row5 (i1WB2SGt (i1BG w)) i1WB2GGt s (i1BG w)
  have hA := i1BA_sum (i1WB2SGt (i1BG w)) i1WB2GGt s (i1BG w)
  simp only [i1BGt, i1BGtRow, i1BGtN]
  generalize i1BG w = g at *
  subst e
  rw [show s + (1 + s) * ((2 * g + 1) / g ^ 2) = (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1 by
    field_simp; ring, h, i1WB2Gt, h5, hA]
  generalize i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt1 s g = c1
  generalize i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt2 s g = c2
  generalize i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt3 s g = c3
  generalize i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt4 s g = c4
  generalize i1TabSum (i1WB2SGt g) i1WB2GGt i1WB2Gt6 s g = c6
  have h1 : 0 < g ^ 2 * s + 2 * g * s + 2 * g + s + 1 := by positivity
  rw [show (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1 =
    (g ^ 2 * s + 2 * g * s + 2 * g + s + 1) / g ^ 2 by field_simp; ring]
  generalize hP : g ^ 2 * s + 2 * g * s + 2 * g + s + 1 = P at *
  field_simp
  rw [← hP]
  ring

/-- `CutGt.lim_H` for the density. -/
def I1BGtLimH : Prop := ∀ v, 0 < v → Tendsto (fun w => i1BGt (v * w) w -
  (cutPoly 2 fun k => i1CorrHGt k v).eval (log w)) (𝓝[>] 0) (𝓝 0)

/-- `CutGt.lim_φ` for the density. -/
def I1BGtLimPhi : Prop := ∀ s, 0 < s → Tendsto (fun w => i1BGt s w -
  (cutPoly 2 fun k => i1CorrPhiGt k s).eval (log w)) atTop (𝓝 0)

end QED.ThreeLoopE

end
