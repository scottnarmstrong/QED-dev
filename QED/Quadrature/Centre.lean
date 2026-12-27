/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The order of a single-valued approximate solution at a singular point

`z D' = (R + z B z) D` near `z = 0`, up to an error of the order `z ^ m`, with a matrix `R` that has
no eigenvalue at an integer `j < m` different from zero. If `D` is meromorphic at `0`, it has a
limit `y` there with `R y = 0`; if this limit is zero, `D` is of the order `z ^ m`.

This is used for the difference of a solution and an approximate solution. This file contains the
statement; the proof is `centre` in the file `CentreProof`.
-/

@[expose] public section

open Filter Topology Matrix Asymptotics

namespace QED.Quadrature

/-- **The order of a meromorphic approximate solution at a singular point.** -/
def CentreStatement : Prop :=
  ∀ {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ} {D : ℂ → Fin n → ℂ}
    {m : ℕ}, 1 ≤ m → (∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) →
    (∀ i, MeromorphicAt (fun z => D z i) 0) →
    ((fun z => z • deriv D z - (R *ᵥ D z + z • B z *ᵥ D z)) =O[𝓝[≠] 0] fun z => z ^ m) →
    (∀ j : ℤ, j ≠ 0 → j < m → IsUnit ((j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - R).det) →
    ∃ y, R *ᵥ y = 0 ∧ Tendsto D (𝓝[≠] 0) (𝓝 y) ∧ (y = 0 → D =O[𝓝[≠] 0] fun z => z ^ m)

end QED.Quadrature
end
