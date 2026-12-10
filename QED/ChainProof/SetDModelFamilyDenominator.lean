/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
public import QED.ThreeLoopD.SetDTraceCovNumerator

/-!
# Canonical family denominators as loop polynomials

The affine forms include the irreducible ninth numerator. The same polynomials
evaluate on real loop momenta and on the shifted complex Wick argument.
-/

public section

open MvPolynomial
open QED.Integration.LoopParam
open QED.ThreeLoopD.SetDTrace (sdTraceDen sdUnitRestMomentum)
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetDModel

/-- Canonical affine rows at unit mass, including the irreducible numerator. -/
@[expose] def sdModelFamilyRows : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![-1, 0, 0], ![-1, -1, 0],
    ![0, 0, 1], ![1, 0, 1], ![1, 1, 1], ![0, 0, 1]]

/-- The nonzero offsets in units of the external rest energy. -/
@[expose] def sdModelFamilyTime : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 0, 0, 0, 1]

/-- The mass of each canonical line in the equal-unit-mass family. -/
@[expose] def sdModelFamilyMass : Fin 9 → ℕ := ![0, 0, 0, 1, 1, 1, 1, 1, 0]

/-- The real canonical routing matrix. -/
@[expose] def sdModelFamilyAlpha (i : Fin 9) (s : Fin 3) : ℝ := sdModelFamilyRows i s

/-- The real canonical offsets. -/
@[expose] def sdModelFamilyOffset (i : Fin 9) : Fin 4 → ℝ :=
  Fin.cons (sdModelFamilyTime i : ℝ) 0

/-- The affine loop momentum continued to a polynomial over the indicated ring. -/
@[expose] def sdModelFamilyAffine {R : Type*} [CommRing R] (i : Fin 9)
    (k : Fin 3 → Fin 4 → R) : Fin 4 → R :=
  fun μ => (∑ s, (sdModelFamilyRows i s : R) * k s μ) +
    if μ = 0 then (sdModelFamilyTime i : R) else 0

/-- Canonical denominator with the mostly-plus metric, over any commutative ring. -/
@[expose] def sdModelFamilyQuadratic {R : Type*} [CommRing R]
    (i : Fin 9) (k : Fin 3 → Fin 4 → R) : R :=
  let v := sdModelFamilyAffine i k
  (-(v 0 ^ 2)) + (∑ c : Fin 3, v c.succ ^ 2) + (sdModelFamilyMass i : R) ^ 2

/-- The family denominator polynomial in the twelve loop variables. -/
@[expose] noncomputable def sdModelFamilyDenPolynomial (i : Fin 9) :
    MvPolynomial (Fin 3 × Fin 4) ℂ :=
  sdModelFamilyQuadratic i fun s μ => X (s, μ)

private theorem affine_as_trace (i : Fin 9) (k : Fin 3 → Fin 4 → ℂ) :
    sdModelFamilyAffine i k = (![k 0, k 1, k 0 + k 1, sdUnitRestMomentum - k 0,
      sdUnitRestMomentum - k 0 - k 1, k 2, k 2 + k 0, k 2 + k 0 + k 1,
      k 2 + sdUnitRestMomentum] : Fin 9 → _) i := by
  have hp (μ : Fin 4) : sdUnitRestMomentum μ = if μ = 0 then 1 else 0 := by
    fin_cases μ <;> rfl
  funext μ
  fin_cases i <;>
    simp [sdModelFamilyAffine, sdModelFamilyRows, sdModelFamilyTime, hp, Fin.sum_univ_three]
  all_goals (try split) <;> ring

private theorem dotV_sq (v : Fin 4 → ℂ) :
    dotV v v = -(v 0 ^ 2) + ∑ c : Fin 3, v c.succ ^ 2 := by
  simp [dotV, QED.Minkowski.metric, Fin.sum_univ_four, Fin.sum_univ_three, pow_two]
  ring

/-- Canonical denominator evaluation agrees with the trace convention over complex momenta. -/
theorem sdModel_familyQuadratic_eq_trace (i : Fin 9) (k : Fin 3 → Fin 4 → ℂ) :
    sdModelFamilyQuadratic i k = sdTraceDen (k 0) (k 1) (k 2) i := by
  rw [sdModelFamilyQuadratic, affine_as_trace]
  fin_cases i <;> simp [sdTraceDen, sdModelFamilyMass, dotV_sq]

/-- Polynomial evaluation commutes with the canonical denominator formula. -/
theorem sdModel_eval_familyDenPolynomial (i : Fin 9) (z : Fin 3 × Fin 4 → ℂ) :
    eval z (sdModelFamilyDenPolynomial i) =
      sdTraceDen (z ∘ Prod.mk 0) (z ∘ Prod.mk 1) (z ∘ Prod.mk 2) i := by
  change _ = sdTraceDen (fun μ => z (0, μ)) (fun μ => z (1, μ)) (fun μ => z (2, μ)) i
  rw [← sdModel_familyQuadratic_eq_trace i (fun s μ => z (s, μ))]
  simp only [sdModelFamilyDenPolynomial, sdModelFamilyQuadratic, sdModelFamilyAffine, map_add,
    map_neg, map_pow, map_sum, map_mul, map_intCast, map_natCast, eval_X]
  congr 2
  all_goals
    simp only [apply_ite, map_intCast, map_zero]

private def regularLoop : Fin 3 → Fin 4 → ℂ :=
  ![![0, 1, 0, 0], ![0, 2, 0, 0], ![0, 4, 0, 0]]

/-- Every family denominator is a nonzero polynomial. -/
theorem sdModel_familyDenPolynomial_ne_zero (i : Fin 9) : sdModelFamilyDenPolynomial i ≠ 0 := by
  intro hi
  have h := sdModel_eval_familyDenPolynomial i (fun j => regularLoop j.1 j.2)
  rw [hi, map_zero] at h
  fin_cases i <;>
    norm_num [sdTraceDen, sdUnitRestMomentum, dotV, QED.Minkowski.metric, regularLoop,
      Function.comp_def, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail] at h

end QED.ChainProof.SetDModel
