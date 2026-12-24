/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomBlock
public import QED.ThreeLoopE.SetEF3cDomMaj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two points of f3c

`bPt α` are the block coordinates of f3c, and `bPt₀ α` are those with the last block unshifted, as
in the subtraction term of the block `P`. Both satisfy the conditions `OvPt.Ok`, the first one also
`OvPt.Shift`, and both have the form `OvShape` which is needed for the majorants.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEOv

/-- The block coordinates of f3c. -/
@[expose] noncomputable def bPt (α : Fin 8 → ℝ) : OvPt :=
  ⟨bV α, α 1 / bV α, α 4 / bV α, α 5 / bV α, α 6 / bV α, bW α, bY α, bT α, bZ α⟩

/-- The block coordinates of the subtraction term of the block `P`. -/
@[expose] noncomputable def bPt₀ (α : Fin 8 → ℝ) : OvPt :=
  ⟨bV α, α 1 / bV α, α 4 / bV α, α 5 / bV α, α 6 / bV α, bW α, bY α, α 0 + α 3,
    α 3 / (α 0 + α 3)⟩

variable {α : Fin 8 → ℝ}

section Pos

variable (h : ∀ i, 0 < α i)
include h

private theorem bW_y : bW α * bY α = bC7 α := by
  have := (bW_pos h).ne'; unfold bY; field_simp

private theorem bW_y' : bW α * (1 - bY α) = bC2 α := by
  rw [mul_sub, bW_y h]; unfold bW; ring

theorem bT_z : bT α * bZ α = α 3 + bS3 α := by
  have := (bT_pos h).ne'; unfold bZ; field_simp

theorem bT_z' : bT α * (1 - bZ α) = α 0 + bS0 α := by
  rw [mul_sub, bT_z h]; unfold bT; ring

/-- The conditions on the inner blocks. -/
private theorem pt_core {T z : ℝ} (hT : 0 < T) (hz : 0 < z) (hz' : z < 1) :
    (⟨bV α, α 1 / bV α, α 4 / bV α, α 5 / bV α, α 6 / bV α, bW α, bY α, T, z⟩ : OvPt).Ok := by
  have h1 := h 1; have h2 := h 2; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have hV := bV_pos h; have hW := bW_pos h; have hC := bC2_pos h; have hC' := bC7_pos h
  have e2 : bC2 α = α 2 + α 4 * α 5 / bV α + α 4 * α 6 / bV α := by unfold bC2; ring
  have e7 : bC7 α = α 7 + α 1 * α 5 / bV α + α 1 * α 6 / bV α := by unfold bC7; ring
  have r : ∀ a b : ℝ, bV α * (a / bV α) * (b / bV α) = a * b / bV α := fun a b => by field_simp
  have p : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < a * b / bV α := fun ha hb => by positivity
  have p1 := p h4 h5; have p2 := p h4 h6; have p3 := p h1 h5; have p4 := p h1 h6
  refine ⟨hV, by positivity, by positivity, by positivity, by positivity, ?_, hW,
    div_pos hC' hW, ?_, hT, hz, hz', ?_, ?_, ?_, ?_⟩
  · have : α 1 / bV α + (α 4 / bV α + (α 5 / bV α + α 6 / bV α)) = bV α / bV α := by
      unfold bV; ring
    rw [this, div_self hV.ne']
  · exact (div_lt_one hW).2 (by unfold bW; linarith)
  all_goals simp only [r, bW_y h, bW_y' h]; linarith

theorem bPt_ok : (bPt α).Ok := by
  have hT := bT_pos h; have h3 := h 3; have h0 := h 0; have := bS3_pos h; have := bS0_pos h
  exact pt_core h hT (div_pos (by positivity) hT)
    ((div_lt_one hT).2 (by unfold bT; linarith))

theorem bPt₀_ok : (bPt₀ α).Ok := by
  have h3 := h 3; have h0 := h 0
  exact pt_core h (by positivity) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))

theorem bPt_shift : (bPt α).Shift := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  have h6 := h 6; have h7 := h 7
  have hV := bV_pos h; have hW := bW_pos h
  have r : ∀ a b : ℝ, bV α * (a / bV α) * (b / bV α) = a * b / bV α := fun a b => by field_simp
  have p : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < a * b / bV α := fun ha hb => by positivity
  have p1 := p h4 h5; have p2 := p h4 h6; have p3 := p h1 h5; have p4 := p h1 h6
  have p5 := p h1 h4; have p6 := p h5 h6
  have e0 : bS0 α * bW α = α 5 * α 6 / bV α * bW α + ((α 2 + α 4 * α 5 / bV α) *
      (α 4 * α 6 / bV α) + (α 7 + α 1 * α 6 / bV α) * (α 1 * α 5 / bV α) +
        2 * (α 1 * α 5 / bV α) * (α 4 * α 6 / bV α)) := by
    unfold bS0; rw [add_mul, div_mul_cancel₀ _ hW.ne']
  have e3 : bS3 α * bW α = α 1 * α 4 / bV α * bW α + ((α 2 + α 4 * α 5 / bV α) *
      (α 1 * α 5 / bV α) + (α 7 + α 1 * α 6 / bV α) * (α 4 * α 6 / bV α) +
        2 * (α 1 * α 5 / bV α) * (α 4 * α 6 / bV α)) := by
    unfold bS3; rw [add_mul, div_mul_cancel₀ _ hW.ne']
  have q0 : α 5 * α 6 / bV α ≤ bS0 α := by
    unfold bS0; exact le_add_of_nonneg_right (by positivity)
  have q3 : α 1 * α 4 / bV α ≤ bS3 α := by
    unfold bS3; exact le_add_of_nonneg_right (by positivity)
  constructor <;> simp only [bPt, r, bT_z h, bT_z' h]
  · linarith
  · linarith
  all_goals
    rw [add_mul]
    first | rw [e0] | rw [e3]
    have a0 := mul_pos h0 hW; have a3 := mul_pos h3 hW
    have b0 := mul_pos p6 hW; have b3 := mul_pos p5 hW
    have := mul_pos p1 p2; have := mul_pos p3 p4; have := mul_pos p1 p3; have := mul_pos p4 p2
    have := mul_pos h2 p2; have := mul_pos h2 p3; have := mul_pos h7 p2; have := mul_pos h7 p3
    have := mul_pos p3 p2
    linarith

theorem bPt_exp : Real.exp (-(cF α / cU α)) = (bPt α).exp := by
  have hV := (bV_pos h).ne'
  rw [cF_div_cU_eq h, OvPt.exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [bPt]
  field_simp
  ring

/-- The sum of the two shifts. -/
theorem bS_le : bS0 α + bS3 α ≤ 2 * (α 5 * α 6 / bV α + α 1 * α 4 / bV α + α 1 * α 5 / bV α +
    α 4 * α 6 / bV α) := by
  have hV := bV_pos h; have hW := bW_pos h
  have h1 := h 1; have h2 := h 2; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have p : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < a * b / bV α := fun ha hb => by positivity
  have p1 := p h4 h5; have p2 := p h4 h6; have p3 := p h1 h5; have p4 := p h1 h6
  have p5 := p h1 h4; have p6 := p h5 h6
  have e : bS0 α + bS3 α = α 5 * α 6 / bV α + α 1 * α 4 / bV α +
      (α 4 * α 6 / bV α + α 1 * α 5 / bV α) *
        ((α 2 + α 4 * α 5 / bV α + (α 7 + α 1 * α 6 / bV α) + (α 1 * α 5 / bV α) +
          α 4 * α 6 / bV α) / bW α) +
      ((α 1 * α 5 / bV α) * (α 4 * α 6 / bV α) * 2 - (α 1 * α 5 / bV α) ^ 2 -
        (α 4 * α 6 / bV α) ^ 2) / bW α := by
    unfold bS0 bS3; ring
  have f : (α 2 + α 4 * α 5 / bV α + (α 7 + α 1 * α 6 / bV α) + (α 1 * α 5 / bV α) +
          α 4 * α 6 / bV α) / bW α = 1 := by
    rw [div_eq_one_iff_eq hW.ne']; unfold bW bC2 bC7; ring
  have g : ((α 1 * α 5 / bV α) * (α 4 * α 6 / bV α) * 2 - (α 1 * α 5 / bV α) ^ 2 -
        (α 4 * α 6 / bV α) ^ 2) / bW α ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_nonneg (α 1 * α 5 / bV α - α 4 * α 6 / bV α)]) hW.le
  rw [e, f]; linarith

end Pos

/-! ### Shapes -/

private theorem measurable_core : Measurable (bV : (Fin 8 → ℝ) → ℝ) ∧
    Measurable (bC2 : (Fin 8 → ℝ) → ℝ) ∧ Measurable (bC7 : (Fin 8 → ℝ) → ℝ) := by
  have hV : Measurable (bV : (Fin 8 → ℝ) → ℝ) := by unfold bV; fun_prop
  exact ⟨hV, by unfold bC2; fun_prop, by unfold bC7; fun_prop⟩

theorem bPt_shape : OvShape bPt := by
  obtain ⟨hV, h2, h7⟩ := measurable_core
  have hW : Measurable (bW : (Fin 8 → ℝ) → ℝ) := by unfold bW; fun_prop
  have h0 : Measurable (bS0 : (Fin 8 → ℝ) → ℝ) := by unfold bS0; fun_prop
  have h3 : Measurable (bS3 : (Fin 8 → ℝ) → ℝ) := by unfold bS3; fun_prop
  have hT : Measurable (bT : (Fin 8 → ℝ) → ℝ) := by unfold bT; fun_prop
  refine ⟨⟨fun p q => p.2 * (q.1 + q.2) / (p.1 + (p.2 + (q.1 + q.2))),
    fun p q => p.1 * (q.1 + q.2) / (p.1 + (p.2 + (q.1 + q.2))),
    fun p q r => bS0 (ovMk (p, q, r, (1, 1))), fun p q r => bS3 (ovMk (p, q, r, (1, 1))),
    fun p q r t hp hq hr _ => ⟨?_, rfl⟩⟩, hV, ?_, ?_, ?_, ?_, hW, ?_, hT, ?_⟩
  · have pos : ∀ i, 0 < ovMk (p, q, r, ((1 : ℝ), (1 : ℝ))) i := fun i => by
      fin_cases i <;> simp [ovMk, hp, hq, hr]
    have := hp.1; have := hp.2; have := hq.1; have := hq.2
    exact ⟨by positivity, by positivity, (bS0_pos pos).le, (bS3_pos pos).le⟩
  all_goals simp only [bPt, bY, bZ]; fun_prop

theorem bPt₀_shape : OvShape bPt₀ := by
  obtain ⟨hV, h2, h7⟩ := measurable_core
  have hW : Measurable (bW : (Fin 8 → ℝ) → ℝ) := by unfold bW; fun_prop
  refine ⟨⟨fun p q => p.2 * (q.1 + q.2) / (p.1 + (p.2 + (q.1 + q.2))),
    fun p q => p.1 * (q.1 + q.2) / (p.1 + (p.2 + (q.1 + q.2))),
    fun p q r => 0, fun p q r => 0,
    fun p q r t hp hq hr _ => ⟨?_, ?_⟩⟩, hV, ?_, ?_, ?_, ?_, hW, ?_, ?_, ?_⟩
  · have := hp.1; have := hp.2; have := hq.1; have := hq.2
    exact ⟨by positivity, by positivity, le_rfl, le_rfl⟩
  · simp only [add_zero]; rfl
  all_goals simp only [bPt₀, bY]; fun_prop

end QED.ThreeLoopE.SetEF3c
