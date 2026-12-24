/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jLiftDeriv
import Mathlib.Tactic.FinCases

/-!
# The generated operators are the parametric derivatives

The nine operator tables of `QED/ThreeLoopE/SetEF3jLiftCheck.lean` have the values given by the
derivatives of `QED/ThreeLoopE/SetEF3jLiftDeriv.lean`. Hence `jStep` computes the insertion of a
denominator on `G` times a polynomial in the state.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector

/-- The operator table of a denominator. -/
@[expose] def jOpOf : Fin 9 → JOp := ![jOp0, jOp1, jOp2, jOp3, jOp4, jOp5, jOp6, jOp7, jOp8]

theorem jOpOf_good : ∀ i, (jOpOf i).good = true := by decide +kernel

/-- The state as a complex vector. -/
@[expose] noncomputable def jCx (x : Fin 9 → ℝ) : Fin 9 → ℂ := fun s => (x s : ℂ)

theorem jW9_nine (x : Fin 9 → ℂ) (n : ℕ) : jW9 x n =
    x 0 ^ (n % 32) * x 1 ^ (n / 32 % 32) * x 2 ^ (n / 1024 % 32) * x 3 ^ (n / 32768 % 32) *
      x 4 ^ (n / 1048576 % 32) * x 5 ^ (n / 33554432 % 32) * x 6 ^ (n / 1073741824 % 32) *
      x 7 ^ (n / 34359738368 % 32) * x 8 ^ (n / 1099511627776 % 32) := by
  rw [jW9, Fin.prod_univ_castSucc, Fin.prod_univ_eight]
  simp [jExpo]

theorem jOpOf_mulV (i : Fin 9) (d : ℤ) (x : Fin 9 → ℝ) : (jOpOf i).mulV (jCx x) d =
    d * (jMA (jQ i) x : ℂ) + (jMB (jQ i) (jExt i) x : ℂ) := by
  fin_cases i <;>
  · simp [jOpOf, jOp0, jOp1, jOp2, jOp3, jOp4, jOp5, jOp6, jOp7, jOp8, JOp.mulV, Ent.eval, jW9_nine,
      jCx, jMA, jMB, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_0 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp0.derV (jCx x) s = (jDst (jQ 0) (jExt 0) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp0, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_1 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp1.derV (jCx x) s = (jDst (jQ 1) (jExt 1) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp1, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_2 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp2.derV (jCx x) s = (jDst (jQ 2) (jExt 2) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp2, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_3 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp3.derV (jCx x) s = (jDst (jQ 3) (jExt 3) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp3, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_4 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp4.derV (jCx x) s = (jDst (jQ 4) (jExt 4) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp4, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_5 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp5.derV (jCx x) s = (jDst (jQ 5) (jExt 5) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp5, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_6 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp6.derV (jCx x) s = (jDst (jQ 6) (jExt 6) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp6, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_7 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp7.derV (jCx x) s = (jDst (jQ 7) (jExt 7) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp7, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

private theorem derV_8 (x : Fin 9 → ℝ) (s : Fin 9) :
    jOp8.derV (jCx x) s = (jDst (jQ 8) (jExt 8) x s : ℂ) := by
  fin_cases s <;>
  · simp [jOp8, JOp.derV, Ent.eval, jW9_nine, jCx, jDst, jCv, jEv, jQ, jExt]
    try ring

theorem jOpOf_derV (i s : Fin 9) (x : Fin 9 → ℝ) :
    (jOpOf i).derV (jCx x) s = (jDst (jQ i) (jExt i) x s : ℂ) := by
  fin_cases i
  exacts [derV_0 x s, derV_1 x s, derV_2 x s, derV_3 x s, derV_4 x s, derV_5 x s, derV_6 x s,
    derV_7 x s, derV_8 x s]

/-! ### Polynomials in the state -/

/-- `f` is the Gaussian integral times the packed polynomial `P` in the state, where `U > 0`. -/
@[expose] def JRep (d : ℤ) (f : (Fin 9 → ℝ) → ℂ) (P : Ent) : Prop :=
  ∀ β, 0 < jU9 β → f β = jGauss d β * Ent.eval (jW9 (jCx (jState β))) P

/-- Positivity of `U` persists along coordinate lines. -/
theorem eventually_jU9_pos (β : Fin 9 → ℝ) (i : Fin 9) (h : 0 < jU9 β) :
    ∀ᶠ u in nhds (β i), 0 < jU9 (Function.update β i u) := by
  have hc : Continuous fun u => jU9 (Function.update β i u) := by
    have h' : ∀ j, Continuous fun u => Function.update β i u j := fun j =>
      (continuous_apply j).comp ((continuous_const (y := β)).update i continuous_id)
    have e : ∀ a b, Continuous fun u => jq a b (Function.update β i u) := fun a b => by
      unfold jq; fun_prop
    simp only [jU9_eq, jDet, jAdj, Matrix.cons_val]
    fun_prop
  refine hc.continuousAt.eventually_mem (Ioi_mem_nhds ?_)
  simpa using h

/-- **A step of the checker is the insertion of a denominator.** -/
theorem JRep.step {d : ℤ} {f : (Fin 9 → ℝ) → ℂ} {P Q : Ent} (hf : JRep d f P) (i : Fin 9)
    (h : jStep d (jOpOf i) P = some Q) : JRep d (jIns i f) Q := by
  intro β hβ
  have h1 := hasDerivAt_eval (x := fun u => jCx (jState (Function.update β i u)))
    (x' := jCx (jDst (jQ i) (jExt i) (jState β))) (t := β i)
    (fun s => (hasDerivAt_jState β i hβ.ne' s).ofReal_comp) P
  have h2 := (hasDerivAt_jGauss d β i hβ).fun_mul h1
  have h3 : (fun u => f (Function.update β i u)) =ᶠ[nhds (β i)] fun u =>
      jGauss d (Function.update β i u) *
        Ent.eval (jW9 (jCx (jState (Function.update β i u)))) P :=
    (eventually_jU9_pos β i hβ).mono fun u hu => hf _ hu
  simp only [Function.update_eq_self] at h2
  rw [jIns, h3.deriv_eq, h2.deriv, eval_jStep _ d (jOpOf_good i) h, jOpOf_mulV]
  simp only [jOpOf_derV, jCx]
  ring

end QED.ThreeLoopE.SetEF3j
