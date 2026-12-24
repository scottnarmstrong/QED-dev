/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussGrade
import Mathlib.Tactic.FinCases

/-!
# The Gaussian mean and shifts of the loop momenta by the external momentum

This file is independent of the family. For integers `w a`, `gShE w` is the substitution
`k_a = k'_a + w a p` in the scalar products, with `p² = -1`, and `gShS w` adds `w a` to the mean
`s_a`. The Gaussian mean turns the first into the second (`gShS_gE`).
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial

variable (w : Fin 3 → ℤ)

/-- The shift of `v·k`. -/
def gShV (v : Fin 3 → ℤ) : ℤ := ∑ a, v a * w a

/-- The substitution `k_a = k'_a + w a p` in the scalar products. -/
noncomputable def gShE : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval (gTen (fun a => gSv (gBas a) - C (w a))
    (fun a b => gCv (gBas a) (gBas b) + C (w a) * gSv (gBas b) + C (w b) * gSv (gBas a) -
      C (w a) * C (w b)) (X 9))

/-- The shift of the means `s_a`. -/
noncomputable def gShS : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval (gTen (fun a => gSv (gBas a) + C (w a)) (fun a b => gCv (gBas a) (gBas b)) (X 9))

theorem gShS_C (n : ℤ) : gShS w (C n) = C n := (gShS w).commutes n

theorem gShS_d : gShS w (X 9) = X 9 := aeval_X _ _

theorem gShV_bas (a : Fin 3) : gShV w (gBas a) = w a := by simp [gShV, gBas]

theorem gShS_gSv (v : Fin 3 → ℤ) : gShS w (gSv v) = gSv v + C (gShV w v) := by
  have h : ∀ a, gShS w (gVarS a) = gVarS a + C (w a) := fun a => by
    rw [gVarS, gShS, aeval_X]; fin_cases a <;> simp [gTen, gSv_bas, gVarS]
  simp only [gSv, map_sum, map_mul, gShS_C, h]
  simp only [gShV, Fin.sum_univ_three, C_add, C_mul]; ring

theorem gShS_gCv (v u : Fin 3 → ℤ) : gShS w (gCv v u) = gCv v u := by
  have h : ∀ a b, gShS w (gVarC a b) = gVarC a b := fun a b => by
    rw [gVarC, gShS, aeval_X]; fin_cases a <;> fin_cases b <;> simp [gTen, gCv_bas, gVarC]
  simp only [gCv, map_sum, map_mul, gShS_C, h]

private theorem gShS_der
    {D E : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ)}
    (h : ∀ x, gShS w (D (X x)) = E (gShS w (X x))) (Q : MvPolynomial (Fin 10) ℤ) :
    gShS w (D Q) = E (gShS w Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [gShS_C, show D (C a) = 0 from D.map_algebraMap a, show E (C a) = 0 from
      E.map_algebraMap a, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp => simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, h]

private theorem der_C (D : Derivation ℤ (MvPolynomial (Fin 10) ℤ) (MvPolynomial (Fin 10) ℤ))
    (n : ℤ) : D (C n) = 0 := D.map_algebraMap n

theorem gShS_gInU (v : Fin 3 → ℤ) (Q : MvPolynomial (Fin 10) ℤ) :
    gShS w (gInU v Q) = gInU v (gShS w Q) - C (gShV w v) * gShS w Q := by
  rw [gInU, gFst_apply, gFst_apply, map_add, map_mul, map_neg, gShS_gSv,
    gShS_der w (E := gDU v)]
  · ring
  rw [gX_eq_ten]
  refine (gTen_forall (p := fun _ y => gShS w (gDU v y) = gDU v (gShS w y))).2 ?_
  simp [gDU_gSv, gDU_gCv, gDU_d, gShS_gSv, gShS_gCv, gShS_d]

theorem gShS_gInQ (v u : Fin 3 → ℤ) (Q : MvPolynomial (Fin 10) ℤ) :
    gShS w (gInQ v u Q) = gInQ v u (gShS w Q) + C (gShV w v) * gInU u (gShS w Q) +
      C (gShV w u) * gInU v (gShS w Q) - C (gShV w v) * C (gShV w u) * gShS w Q := by
  rw [gInQ, gInU, gInU, gFst_apply, gFst_apply, gFst_apply, gFst_apply, map_add, map_mul, map_sub,
    map_mul, map_mul, gShS_gSv, gShS_gSv, gShS_gCv, gShS_d,
    gShS_der w (E := gDQ v u + gShV w v • gDU u + gShV w u • gDU v)]
  · simp only [Derivation.add_apply, Derivation.smul_apply, ← C_mul']; ring
  rw [gX_eq_ten]
  refine (gTen_forall (p := fun _ y => gShS w (gDQ v u y) =
    (gDQ v u + gShV w v • gDU u + gShV w u • gDU v) (gShS w y))).2 ?_
  simp only [Derivation.add_apply, Derivation.smul_apply, ← C_mul', gDQ_gSv, gDQ_gCv, gDQ_d,
    gDU_gSv, gDU_gCv, gDU_d, gShS_gSv, gShS_gCv, gShS_d, der_C, map_add, map_mul, map_zero,
    mul_zero, add_zero, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The Gaussian mean of a shifted integrand** is the Gaussian mean with shifted means. -/
theorem gShS_gE (P : MvPolynomial (Fin 10) ℤ) : gShS w (gE P) = gE (gShE w P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show gShE w (C a) = C a from (gShE w).commutes a, gE_apply, gEnd_C, mul_one, gShS_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    rw [mul_comm, gE_X_mul, map_mul, gE_mul, ← hp, gShE, aeval_X]
    revert x
    refine (gTen_forall (p := fun x (B : Module.End ℤ _) => gShS w (B (gE p)) =
      gEnd (gTen (fun a => gSv (gBas a) - C (w a))
        (fun a b => gCv (gBas a) (gBas b) + C (w a) * gSv (gBas b) + C (w b) * gSv (gBas a) -
          C (w a) * C (w b)) (X 9) x) (gShS w (gE p)))).2 ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 3
      refine (gShS_gInU w _ _).trans ?_
      simp only [gTen, Matrix.cons_val, map_sub, LinearMap.sub_apply, gEnd_gSv, gEnd_C, gShV_bas]
    iterate 6
      refine (gShS_gInQ w _ _ _).trans ?_
      simp only [gTen, Matrix.cons_val, map_sub, map_add, map_mul, LinearMap.sub_apply,
        LinearMap.add_apply, Module.End.mul_apply, gEnd_gSv, gEnd_gCv, gEnd_C, gShV_bas, mul_assoc]
    refine Eq.trans ?_ (gEnd_d _).symm
    rw [gFst_apply, Derivation.zero_apply, add_zero, map_mul, gShS_d]

end QED.ThreeLoopE.SetEGauss
