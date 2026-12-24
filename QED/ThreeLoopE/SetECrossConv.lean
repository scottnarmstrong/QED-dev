/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECrossSkel
public import QED.ThreeLoopE.SetEMassBlock
public import QED.ThreeLoopE.SetELetF3a
public import QED.ThreeLoopE.SetELetF3d
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Convergence of the crossed two-loop graph at fixed photon parameters

`integrableOn_crossF`: the integrand `crossF` is integrable over the three electron parameters. So
the letters `A`, `B` of `f3a` and `A` of `f3d` converge for `d > 4`.
-/

public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.GaussLetter

open Engine

variable {d b₁ b₂ : ℝ}

/-- The momenta of the three electron lines. -/
private abbrev cq : List (ℤ × ℤ) := [(1, 0), (1, 1), (0, 1)]

private theorem cq_pos : ∀ k ∈ cq, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2 := by decide

private theorem loops (x : Fin 3 → ℝ) :
    loop00 (vtxU cq) b₁ x = b₁ + x 0 + x 1 ∧ loop01 (vtxU cq) (vtxV cq) x = x 1 ∧
      loop11 (vtxV cq) b₂ x = b₂ + x 1 + x 2 ∧
      (∑ i : Fin cq.length, x i * vtxU cq i) = x 0 + x 1 ∧
      (∑ i : Fin cq.length, x i * vtxV cq i) = x 1 + x 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [loop00, loop01, loop11, vtxU, vtxV, Fin.sum_univ_succ, add_assoc]

private theorem loopU_eq (x : Fin 3 → ℝ) :
    loopU (vtxU cq) (vtxV cq) b₁ b₂ x = crossU b₁ b₂ x := by
  obtain ⟨h0, h1, h2, -, -⟩ := loops (b₁ := b₁) (b₂ := b₂) x
  rw [loopU, h0, h1, h2, crossU]

private theorem crossV_eq (x : Fin 3 → ℝ) : crossV d b₁ b₂ x =
    ptl [loopS (vtxU cq) (vtxV cq) b₁ b₂ x 0, loopS (vtxU cq) (vtxV cq) b₁ b₂ x 1,
      loopR (vtxU cq) (vtxV cq) b₁ b₂ x 0 / 2, loopR (vtxU cq) (vtxV cq) b₁ b₂ x 1 / 2,
      loopR (vtxU cq) (vtxV cq) b₁ b₂ x 2 / 2, d] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := loops (b₁ := b₁) (b₂ := b₂) x
  simp only [crossV, loopS, loopR, loopU_eq, h0, h1, h2, h3, h4]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem crossE_eq (x : Fin 3 → ℝ) :
    crossE b₁ b₂ x / crossU b₁ b₂ x = loopF (vtxU cq) (vtxV cq) b₁ b₂ x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := loops (b₁ := b₁) (b₂ := b₂) x
  simp only [crossE, loopF, loopS, loopR, loopU_eq, h0, h1, h2, h3, h4]
  ring

/-- **The crossed two-loop graph converges** at fixed photon parameters. -/
theorem integrableOn_crossF (hd : 0 ≤ d) (h₁ : 0 < b₁) (h₂ : 0 < b₂) :
    IntegrableOn (crossF d b₁ b₂) (orth (Fin 3)) := by
  obtain ⟨ε, hε, hF⟩ := massTwo_exp_le (q := cq) h₁ h₂ cq_pos
  have hc (c : ℝ) : ContinuousOn (fun _ : Fin 3 → ℝ => c) (orth (Fin 3)) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin 3), |c| ≤ C * (1 + ∑ i, x i) ^ N :=
    ⟨continuousOn_const, |c|, 0, fun x _ => by simp⟩
  have hR (j : ℕ) : ContinuousOn (fun x => loopR (vtxU cq) (vtxV cq) b₁ b₂ x j / 2)
      (orth (Fin 3)) ∧ ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin 3),
        |loopR (vtxU cq) (vtxV cq) b₁ b₂ x j / 2| ≤ C * (1 + ∑ i, x i) ^ N :=
    ⟨(continuousOn_loopR h₁ h₂ j).div_const 2, 1 / b₁ + 1 / b₂, 0, fun x hx => by
      have := abs_loopR_le (u := vtxU cq) (v := vtxV cq) h₁ h₂ (mem_orth.1 hx) j
      rw [abs_div, abs_two, pow_zero, mul_one]
      linarith [abs_nonneg (loopR (vtxU cq) (vtxV cq) b₁ b₂ x j)]⟩
  have hS (j : ℕ) : ContinuousOn (fun x => loopS (vtxU cq) (vtxV cq) b₁ b₂ x j)
      (orth (Fin 3)) ∧ ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin 3),
        |loopS (vtxU cq) (vtxV cq) b₁ b₂ x j| ≤ C * (1 + ∑ i, x i) ^ N :=
    ⟨continuousOn_loopS h₁ h₂ j, _, 1, fun x hx => abs_loopS_le h₁ h₂ (mem_orth.1 hx) j⟩
  obtain ⟨k1, C, N, k2⟩ := growth_eval (n := 3) (f := fun x => crossV d b₁ b₂ x) (fun i => by
    simp only [crossV_eq]
    match i with
    | 0 => exact hS 0
    | 1 => exact hS 1
    | 2 => exact hR 0
    | 3 => exact hR 1
    | 4 => exact hR 2
    | 5 => exact hc d
    | i + 6 => exact hc 0) crossP
  have hw : ContinuousOn (massTwoW cq b₁ b₂ (d / 2)) (orth (Fin 3)) :=
    continuousOn_massTwoW (q := cq) h₁ h₂
  have key := integrableOn_of_growth (n := 3) (f := fun x => x 0 * x 1 * x 2 *
      crossP.eval (crossV d b₁ b₂ x)) (w := massTwoW cq b₁ b₂ (d / 2)) (C := C) (N := N + 3)
    (K := (b₁ * b₂) ^ (-(d / 2)) * Real.exp (ε ^ 2 * (b₁ + b₂))) hε
    (ContinuousOn.mul (by fun_prop) k1) hw (fun x hx => ?_) fun x hx => ?_
  · refine key.congr_fun (fun x _ => ?_) measurableSet_orth
    change _ * (loopU (vtxU cq) (vtxV cq) b₁ b₂ x ^ (-(d / 2)) *
      Real.exp (-loopF (vtxU cq) (vtxV cq) b₁ b₂ x)) = _
    rw [loopU_eq, ← crossE_eq, crossF]
    ring
  · have p := mem_orth.1 hx
    have p0 := p 0; have p1 := p 1; have p2 := p 2
    have hs : ∑ i, x i = x 0 + x 1 + x 2 := by simp [Fin.sum_univ_succ, add_assoc]
    have l0 : x 0 * x 1 * x 2 ≤ (1 + ∑ i, x i) ^ 3 := by
      have e : (1 + ∑ i, x i) ^ 3 = (1 + ∑ i, x i) * (1 + ∑ i, x i) * (1 + ∑ i, x i) := by ring
      rw [e, hs]
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith) p1.le (by linarith)) (by linarith)
        p2.le (by positivity)
    have h0 : 0 < x 0 * x 1 * x 2 := by positivity
    rw [abs_mul, abs_of_pos h0, pow_add]
    calc x 0 * x 1 * x 2 * |crossP.eval (crossV d b₁ b₂ x)|
        ≤ (1 + ∑ i, x i) ^ 3 * (C * (1 + ∑ i, x i) ^ N) :=
          mul_le_mul l0 (k2 x hx) (abs_nonneg _) (by rw [hs]; positivity)
      _ = _ := by ring
  · have hU := loopU_ge (u := vtxU cq) (v := vtxV cq) h₁ h₂ (mem_orth.1 hx)
    have hab : 0 < b₁ * b₂ := mul_pos h₁ h₂
    have h0 : 0 ≤ massTwoW cq b₁ b₂ (d / 2) x :=
      mul_nonneg (Real.rpow_nonneg (hab.le.trans hU) _) (Real.exp_pos _).le
    rw [abs_of_nonneg h0, massTwoW, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hab hU (by linarith))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.rpow_nonneg hab.le _)
    have := hF x hx
    change ε * (∑ i : Fin 3, x i) - _ ≤ _ at this
    linarith

end QED.ThreeLoopE.GaussLetter

namespace QED.ThreeLoopE

open GaussLetter

variable {d : ℝ} {a : Fin 3 → ℝ}

/-- The letters `A` and `B` of `f3a` converge. -/
theorem SetEF3a.integrableOn_aLetter_ab (h4 : 4 < d) (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 5 → ℝ => SetEF3a.aTerm .a d (Fin.append a y)) (orth (Fin 5)) ∧
      IntegrableOn (fun y : Fin 5 → ℝ => SetEF3a.aTerm .b d (Fin.append a y)) (orth (Fin 5)) :=
  ⟨(SetEF3a.aLetter_a h4 ha).1 (integrableOn_crossF (by linarith) (ha 0) (ha 1)),
    (SetEF3a.aLetter_b h4 ha).1 (integrableOn_crossF (by linarith) (ha 1) (ha 2))⟩

/-- The letter `A` of `f3d` converges. -/
theorem SetEF3d.integrableOn_dLetter_a (h4 : 4 < d) (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 5 → ℝ => SetEF3d.dTerm .a d (Fin.append a y)) (orth (Fin 5)) :=
  (SetEF3d.dLetter_a h4 ha).1 (integrableOn_crossF (by linarith) (ha 0) (ha 1))

end QED.ThreeLoopE
