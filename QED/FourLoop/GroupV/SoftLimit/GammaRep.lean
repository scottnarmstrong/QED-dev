/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Words
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QED.FourLoop.SetFour.TraceDirections

/-!
# Gamma matrices in any number of dimensions

`GammaRep D 𝔄`: `D` anticommuting elements with square `-1` of a normed algebra, with a cyclic
trace. The external momentum is `i e₀`. The file defines the matrices of the propagators and
vertices of a word.

* `exists_gammaRep`: such matrices exist in every dimension. One more direction is added by
  doubling the size of the matrices.
* `GammaRep.trace_slash_of_odd`: in an even dimension the trace of an odd number of slashed vectors
  is zero.
* Products of two gamma matrices or of two slashed vectors: `GammaRep.gamma_mul_self`,
  `GammaRep.gamma_mul_gamma_of_ne`, `GammaRep.slash_mul_slash`.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop.GroupV.Word QED.DimReg.FormalTrace
open scoped Classical
open QED.FourLoop.TraceBlade

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

/-- `D` gamma matrices with square `-1` in a normed algebra, with a cyclic trace that is `4` on the
unit. All directions are space-like. -/
structure GammaRep (D : ℕ) (𝔄 : Type) [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] where
  /-- The gamma matrices. -/
  gamma : Fin D → 𝔄
  /-- Different matrices anticommute, and each has the square `-1`. -/
  gamma_mul_add_mul : ∀ μ ν, gamma μ * gamma ν + gamma ν * gamma μ = if μ = ν then -2 else 0
  /-- The trace. -/
  trace : 𝔄 →ₗ[ℂ] ℂ
  /-- The trace is cyclic. -/
  trace_mul_comm : ∀ a b, trace (a * b) = trace (b * a)
  /-- The trace of the unit is `4` in every dimension. -/
  trace_one : trace 1 = 4

namespace GammaRep

/-- The sum of the squares of the components of a complex vector. -/
def sqNorm {D : ℕ} (q : Fin D → ℂ) : ℂ := ∑ μ, q μ ^ 2

/-- The sum of the squares as a product of the vector with itself. -/
theorem sqNorm_eq_dotProduct {D : ℕ} (q : Fin D → ℂ) : sqNorm q = q ⬝ᵥ q := by
  simp only [sqNorm, dotProduct, pow_two]

variable {D : ℕ} {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (R : GammaRep D 𝔄)

/-- The slashed vector. -/
def slash (q : Fin D → ℂ) : 𝔄 := ∑ μ, q μ • R.gamma μ

/-- The electron propagator `-1 / (1 + slash q)`. -/
def propagator (q : Fin D → ℂ) : 𝔄 := -((1 + sqNorm q)⁻¹ • (1 - R.slash q))

variable [NeZero D]

/-- The matrix of a factor of the projection, for given values of the indices. The external momentum
is `i e₀`. -/
def factor (i : ℕ → Fin D) : Factor ℝ → 𝔄
  | .prop x => 1 - ((x : ℂ) * Complex.I) • R.gamma 0
  | .site (.vec x) => ((x : ℂ) * Complex.I) • R.gamma 0
  | .site (.idx q) => R.gamma (i q)

/-- The matrix of a point of a word, for given values of the indices. A photon `l` has the index
`2 + l`. -/
def vertex (i : ℕ → Fin D) (pr ki : Letter ℝ) : Point 4 → 𝔄
  | .photon l => R.gamma (i (2 + l.val))
  | .external => R.factor i (.site pr)
  | .unit => 1
  | .transfer => R.factor i (.site ki)

omit [NeZero D]

/-- Separate the defining anticommutator into the square and swap relations. -/
private def anticommuting : Gammas ℂ 𝔄 D where
  g := R.gamma
  sq μ := by
    have h := R.gamma_mul_add_mul μ μ
    rw [ite_eq_left rfl, ← two_smul ℂ] at h
    apply smul_right_injective _ (two_ne_zero (α := ℂ))
    simpa [ofNat_smul_eq_nsmul, two_nsmul] using h
  swap := by
    intro μ ν h
    exact eq_neg_of_add_eq_zero_left (by simpa only [ite_eq_right h] using R.gamma_mul_add_mul μ ν)

open scoped Matrix.Norms.Operator in
/-- Add a gamma direction by doubling the matrices and taking the normalized diagonal trace. -/
private def double : GammaRep (D + 1) (Matrix (Fin 2) (Fin 2) 𝔄) := by
  let G := (R.anticommuting).double
  refine ⟨G.g, G.anti, (1 / 2 : ℂ) • (R.trace ∘ₗ Matrix.traceLinearMap (Fin 2) ℂ 𝔄), ?_, ?_⟩
  · intro x y
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, map_add]
    rw [R.trace_mul_comm (x 0 0), R.trace_mul_comm (x 0 1), R.trace_mul_comm (x 1 0),
        R.trace_mul_comm (x 1 1)]
    congr 1
    ring
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
      Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Fin.sum_univ_two, map_add, R.trace_one]
    norm_num

/-- **The trace of an odd number of slashed vectors is zero** in an even dimension. -/
theorem trace_slash_of_odd (hD : Even D) (l : List (Fin D → ℂ)) (hl : Odd l.length) :
    R.trace (l.map R.slash).prod = 0 :=
  trace_odd R.anticommuting hD R.trace_mul_comm l hl

/-- The trace of a gamma matrix is zero in an even dimension. -/
theorem trace_gamma (hD : Even D) (μ : Fin D) : R.trace (R.gamma μ) = 0 := by
  simpa [slash, Pi.single_apply, ite_smul] using
    R.trace_slash_of_odd hD [Pi.single μ (1 : ℂ)] (by simp)

/-- A gamma matrix has the square `-1`. -/
theorem gamma_mul_self (μ : Fin D) : R.gamma μ * R.gamma μ = -1 := R.anticommuting.sq μ

/-- Different gamma matrices anticommute. -/
theorem gamma_mul_gamma_of_ne {μ ν : Fin D} (h : μ ≠ ν) :
    R.gamma μ * R.gamma ν = -(R.gamma ν * R.gamma μ) := R.anticommuting.swap h

/-- The square of a slashed vector is minus the sum of the squares of its components. -/
theorem slash_mul_slash (K : Fin D → ℂ) : R.slash K * R.slash K = -(sqNorm K) • (1 : 𝔄) := by
  have h := R.anticommuting.slash_sq K
  change R.slash K * R.slash K = algebraMap ℂ 𝔄 (form ℂ D K K) at h
  simpa only [form_apply, sqNorm, pow_two, Algebra.algebraMap_eq_smul_one] using h

end GammaRep

/-- **Gamma matrices exist** in every dimension, in a normed algebra of finite dimension. -/
theorem exists_gammaRep (D : ℕ) : ∃ (𝔄 : Type) (_ : NormedRing 𝔄) (_ : NormedAlgebra ℂ 𝔄),
    FiniteDimensional ℂ 𝔄 ∧ Nonempty (GammaRep D 𝔄) := by
  induction D with
  | zero =>
    refine ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
    exact ⟨Fin.elim0, fun i => i.elim0, (4 : ℂ) • LinearMap.id,
      fun x y => by simp [mul_comm], by simp⟩
  | succ D ih =>
    obtain ⟨𝔄, _, _, _, ⟨R⟩⟩ := ih
    exact ⟨Matrix (Fin 2) (Fin 2) 𝔄, Matrix.linftyOpNormedRing,
      Matrix.linftyOpNormedAlgebra, inferInstance, ⟨R.double⟩⟩

end

end QED.FourLoop.GroupV.SoftLimit

end
