/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Points, regions and gates for a two-loop vertex block with a four-line core

`OvPt` collects the block coordinates: the sum `V` and the fractions of the core, the sum and the
electron fraction `W`, `y` of the second block, and `T`, `z` of the last block. The list `log` of
a point has twelve entries, the logarithms of `V, x₁, x₄, x₅, x₆, X, W, y, 1 - y, T, z, 1 - z`,
divided by `12`; so exponents are counted in units of `1 / 12`.

A region fixes a corner of the core (one fraction is at least `1 / 4`), a half for `y`, a half for
`z`, and a sector: either the last block dominates the second one (`none`), or `W` is comparable
with `V x_a x_b` for `a ∈ {1, 4}` and `b ∈ {5, 6}` (`some (a, b)`).
-/

public section

namespace QED.ThreeLoopE.SetEOv

/-- Block coordinates. -/
structure OvPt where
  /-- The sum of the core. -/
  V : ℝ
  /-- The fraction of the photon line of the core. -/
  x₁ : ℝ
  /-- The fraction of the first electron line of the core. -/
  x₄ : ℝ
  /-- The fraction of the second electron line of the core. -/
  x₅ : ℝ
  /-- The fraction of the third electron line of the core. -/
  x₆ : ℝ
  /-- The sum of the second block. -/
  W : ℝ
  /-- The electron fraction of the second block. -/
  y : ℝ
  /-- The sum of the last block. -/
  T : ℝ
  /-- The electron fraction of the last block. -/
  z : ℝ

namespace OvPt

/-- The logarithms of the twelve coordinates, divided by `12`. -/
@[expose] noncomputable def log (p : OvPt) : List ℝ :=
  [Real.log p.V / 12, Real.log p.x₁ / 12, Real.log p.x₄ / 12, Real.log p.x₅ / 12,
    Real.log p.x₆ / 12, Real.log (p.x₄ + (p.x₅ + p.x₆)) / 12, Real.log p.W / 12,
    Real.log p.y / 12, Real.log (1 - p.y) / 12, Real.log p.T / 12, Real.log p.z / 12,
    Real.log (1 - p.z) / 12]

/-- The conditions which hold at every point, whether the last block is shifted or not. -/
structure Ok (p : OvPt) : Prop where
  V : 0 < p.V
  x₁ : 0 < p.x₁
  x₄ : 0 < p.x₄
  x₅ : 0 < p.x₅
  x₆ : 0 < p.x₆
  sum : p.x₁ + (p.x₄ + (p.x₅ + p.x₆)) = 1
  W : 0 < p.W
  y₀ : 0 < p.y
  y₁ : p.y < 1
  T : 0 < p.T
  z₀ : 0 < p.z
  z₁ : p.z < 1
  w₄₅ : p.V * p.x₄ * p.x₅ ≤ p.W * (1 - p.y)
  w₄₆ : p.V * p.x₄ * p.x₆ ≤ p.W * (1 - p.y)
  w₁₆ : p.V * p.x₁ * p.x₆ ≤ p.W * p.y
  w₁₅ : p.V * p.x₁ * p.x₅ ≤ p.W * p.y

/-- The further conditions when the last block is shifted. -/
structure Shift (p : OvPt) : Prop where
  t₁ : p.V * p.x₁ * p.x₄ ≤ p.T * p.z
  t₂ : p.V * p.x₅ * p.x₆ ≤ p.T * (1 - p.z)
  t₃ : p.V * p.x₄ * p.x₅ * (p.V * p.x₄ * p.x₆) ≤ p.T * (1 - p.z) * p.W
  t₄ : p.V * p.x₁ * p.x₆ * (p.V * p.x₁ * p.x₅) ≤ p.T * (1 - p.z) * p.W
  t₅ : p.V * p.x₄ * p.x₅ * (p.V * p.x₁ * p.x₅) ≤ p.T * p.z * p.W
  t₆ : p.V * p.x₁ * p.x₆ * (p.V * p.x₄ * p.x₆) ≤ p.T * p.z * p.W

/-- The fraction with the largest share: `0, 1, 2, 3` stand for the lines `1, 4, 5, 6`. -/
@[expose] def frac (p : OvPt) : ℕ → ℝ
  | 0 => p.x₁
  | 1 => p.x₄
  | 2 => p.x₅
  | _ => p.x₆

/-- The core mass of a sector: `0, 1, 2, 3` stand for the pairs `15, 16, 45, 46`. -/
@[expose] def pair (p : OvPt) : ℕ → ℝ
  | 0 => p.V * p.x₁ * p.x₅
  | 1 => p.V * p.x₁ * p.x₆
  | 2 => p.V * p.x₄ * p.x₅
  | _ => p.V * p.x₄ * p.x₆

end OvPt

/-- A chart: corner, lower half for `y`, lower half for `z`. -/
structure OvChart where
  /-- The corner. -/
  co : ℕ
  /-- Whether `y ≤ 1 / 2`. -/
  yl : Bool
  /-- Whether `z ≤ 1 / 2`. -/
  zl : Bool

/-- The points of a chart. -/
@[expose] def OvChart.Mem (c : OvChart) (p : OvPt) : Prop :=
  1 / 4 ≤ p.frac c.co ∧ (if c.yl then p.y ≤ 1 / 2 else 1 / 2 ≤ p.y) ∧
    (if c.zl then p.z ≤ 1 / 2 else 1 / 2 ≤ p.z)

/-- The gates of a chart. -/
@[expose] def ovGateC (c : OvChart) : List (List ℤ) :=
  [(match c.co with
      | 0 => [0, 1] | 1 => [0, 0, 1] | 2 => [0, 0, 0, 1] | _ => [0, 0, 0, 0, 1]),
    (bif c.yl then [0, 0, 0, 0, 0, 0, 0, 0, 1] else [0, 0, 0, 0, 0, 0, 0, 1]),
    (bif c.zl then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] else [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
    (match c.co with | 0 => [] | _ => [0, 0, 0, 0, 0, 1])]

/-- The gates of the second block. -/
@[expose] def ovGateW : List (List ℤ) :=
  [[-1, 0, -1, -1, 0, 0, 1, 0, 1], [-1, 0, -1, 0, -1, 0, 1, 0, 1],
    [-1, -1, 0, 0, -1, 0, 1, 1], [-1, -1, 0, -1, 0, 0, 1, 1]]

/-- The gates of the shifted last block. -/
@[expose] def ovGateT : List (List ℤ) :=
  [[-1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1], [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0, 1],
    [-2, 0, -2, -1, -1, 0, 1, 0, 0, 1, 0, 1], [-2, -2, 0, -1, -1, 0, 1, 0, 0, 1, 0, 1],
    [-2, -1, -1, -2, 0, 0, 1, 0, 0, 1, 1], [-2, -1, -1, 0, -2, 0, 1, 0, 0, 1, 1]]

/-- The gate `T / W`. -/
@[expose] def ovGateTW : List ℤ := [0, 0, 0, 0, 0, 0, -1, 0, 0, 1]

/-- The gate `W / T`. -/
@[expose] def ovGateWT : List ℤ := [0, 0, 0, 0, 0, 0, 1, 0, 0, -1]

/-- The exponent vector of `pair s / W`. -/
@[expose] def ovPairW : ℕ → List ℤ
  | 0 => [1, 1, 0, 1, 0, 0, -1]
  | 1 => [1, 1, 0, 0, 1, 0, -1]
  | 2 => [1, 0, 1, 1, 0, 0, -1]
  | _ => [1, 0, 1, 0, 1, 0, -1]

/-- The constant of the gates. -/
@[expose] noncomputable def ovK : ℝ := Real.log 8 / 12

theorem ovK_nonneg : 0 ≤ ovK := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

private theorem log_gate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ 8 * b) :
    Real.log a ≤ Real.log 8 + Real.log b := by
  rw [← Real.log_mul (by norm_num) hb.ne']; exact Real.log_le_log ha h

private theorem log_gate' {a : ℝ} (ha : 1 / 8 ≤ a) : -Real.log 8 ≤ Real.log a := by
  rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)

section

variable {p : OvPt} (h : p.Ok)
include h

theorem ovGateC_ge {c : OvChart} (hc : c.Mem p) : ∀ g ∈ ovGateC c, -ovK ≤ ovDot g p.log := by
  obtain ⟨h1, h2, h3⟩ := hc
  have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  have L0 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  intro g hg
  simp only [ovGateC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rcases hco : c.co with _ | _ | _ | n <;> rw [hco] at h1 <;> simp only [OvPt.frac] at h1 <;>
      simp only [ovDot, OvPt.log, ovK] <;> have := log_gate' (le_trans (by norm_num) h1) <;>
      push_cast <;> linarith
  · cases hy : c.yl <;> simp only [hy, ite_true, Bool.false_eq_true, ite_false] at h2 <;>
      simp only [ovDot, OvPt.log, ovK, Bool.cond_true, Bool.cond_false] <;> push_cast
    · have := log_gate' (a := p.y) (by linarith); linarith
    · have := log_gate' (a := 1 - p.y) (by linarith); linarith
  · cases hy : c.zl <;> simp only [hy, ite_true, Bool.false_eq_true, ite_false] at h3 <;>
      simp only [ovDot, OvPt.log, ovK, Bool.cond_true, Bool.cond_false] <;> push_cast
    · have := log_gate' (a := p.z) (by linarith); linarith
    · have := log_gate' (a := 1 - p.z) (by linarith); linarith
  · rcases hco : c.co with _ | _ | _ | n <;> rw [hco] at h1 <;> simp only [OvPt.frac] at h1 <;>
      simp only [ovDot, OvPt.log, ovK] <;> push_cast
    · linarith
    all_goals
      have := log_gate' (a := p.x₄ + (p.x₅ + p.x₆)) (by linarith); linarith

theorem ovGateW_ge : ∀ g ∈ ovGateW, -ovK ≤ ovDot g p.log := by
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  have hW := h.W; have hy := h.y₀; have hy1 : 0 < 1 - p.y := sub_pos.2 h.y₁
  intro g hg
  simp only [ovGateW, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp only [ovDot, OvPt.log, ovK] <;> push_cast
  · have := log_gate (a := p.V * p.x₄ * p.x₅) (b := p.W * (1 - p.y)) (by positivity) (by positivity)
      (by have := h.w₄₅; have : 0 < p.W * (1 - p.y) := by positivity
          linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  · have := log_gate (a := p.V * p.x₄ * p.x₆) (b := p.W * (1 - p.y)) (by positivity) (by positivity)
      (by have := h.w₄₆; have : 0 < p.W * (1 - p.y) := by positivity
          linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  · have := log_gate (a := p.V * p.x₁ * p.x₆) (b := p.W * p.y) (by positivity) (by positivity)
      (by have := h.w₁₆; have : 0 < p.W * p.y := by positivity
          linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  · have := log_gate (a := p.V * p.x₁ * p.x₅) (b := p.W * p.y) (by positivity) (by positivity)
      (by have := h.w₁₅; have : 0 < p.W * p.y := by positivity
          linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith

omit h in
private theorem six {a b c d e f t s w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (ht : 0 < t) (hs : 0 < s) (hw : 0 < w)
    (H : a * b * c * (d * e * f) ≤ t * s * w) :
    Real.log a + Real.log b + Real.log c + (Real.log d + Real.log e + Real.log f) ≤
      Real.log 8 + (Real.log t + Real.log s + Real.log w) := by
  have := log_gate (a := a * b * c * (d * e * f)) (b := t * s * w) (by positivity) (by positivity)
    (by have : 0 < t * s * w := by positivity
        linarith)
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at this

theorem ovGateT_ge (hs : p.Shift) : ∀ g ∈ ovGateT, -ovK ≤ ovDot g p.log := by
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  have hW := h.W; have hT := h.T; have hz := h.z₀; have hz1 : 0 < 1 - p.z := sub_pos.2 h.z₁
  intro g hg
  simp only [ovGateT, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ovDot, OvPt.log, ovK] <;>
    push_cast
  · have := log_gate (a := p.V * p.x₁ * p.x₄) (b := p.T * p.z) (by positivity) (by positivity)
      (by have := hs.t₁; have : 0 < p.T * p.z := by positivity
          linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  · have := log_gate (a := p.V * p.x₅ * p.x₆) (b := p.T * (1 - p.z)) (by positivity)
      (by positivity)
      (by have := hs.t₂; have : 0 < p.T * (1 - p.z) := by positivity
          linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    linarith
  · linarith [six hV h4 h5 hV h4 h6 hT hz1 hW hs.t₃]
  · linarith [six hV h1 h6 hV h1 h5 hT hz1 hW hs.t₄]
  · linarith [six hV h4 h5 hV h1 h5 hT hz hW hs.t₅]
  · linarith [six hV h1 h6 hV h4 h6 hT hz hW hs.t₆]

theorem ovGateTW_ge (ht : p.W ≤ 2 * p.T) : -ovK ≤ ovDot ovGateTW p.log := by
  have := log_gate h.W h.T (by linarith [h.T])
  simp only [ovGateTW, ovDot, OvPt.log, ovK]; push_cast; linarith

theorem ovGateWT_ge (ht : p.T ≤ p.W) : -ovK ≤ ovDot ovGateWT p.log := by
  have := log_gate h.T h.W (by linarith [h.W])
  simp only [ovGateWT, ovDot, OvPt.log, ovK]; push_cast; linarith

theorem ov_pair_pos (s : ℕ) : 0 < p.pair s := by
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  rcases s with _ | _ | _ | s <;> simp only [OvPt.pair] <;> positivity

theorem ovDot_pairW (s : ℕ) :
    ovDot (ovPairW s) p.log = (Real.log (p.pair s) - Real.log p.W) / 12 := by
  have hV := h.V; have h1 := h.x₁; have h4 := h.x₄; have h5 := h.x₅; have h6 := h.x₆
  rcases s with _ | _ | _ | s <;> simp only [OvPt.pair, ovPairW, ovDot, OvPt.log] <;>
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    <;> push_cast <;> ring

/-- In a sector with small outer pair the block sum is comparable with the core mass. -/
theorem ovPairW_abs {s : ℕ} (h1 : p.pair s ≤ p.W) (h2 : p.W ≤ 8 * p.pair s) :
    |ovDot (ovPairW s) p.log| ≤ ovK := by
  have hp := ov_pair_pos h s
  have := Real.log_le_log hp h1
  have := log_gate h.W hp h2
  have L0 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  rw [ovDot_pairW h, ovK, abs_le]
  constructor <;> linarith

end

end QED.ThreeLoopE.SetEOv
