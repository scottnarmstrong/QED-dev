/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.EuclideanForm

/-!
# The closed loops for every polarization of the external photons

`loopTensor` has the external photons polarized in the direction `2`, transverse to the external
momentum. `loopTensorAt a` is the same function for the direction `a`: `loopTensorAt_two`. The
direction `1` is that of the external momentum; it is needed for gauge invariance.
-/

@[expose] public section

open MeasureTheory QED.WickModel QED.OrderNine QED.PowerCounting
open scoped Real

namespace QED.FourLoop.QuenchedLoop

noncomputable section

/-- The matrix of a vertex, for external photons polarized in the direction `a`. -/
def letterMatrixAt (a : Fin 4) {n : ℕ} (ν : Fin n → Fin 4) :
    Letter n → Matrix (Fin 4) (Fin 4) ℂ
  | .leg => Dirac.gamma a
  | .light i => Dirac.gamma (ν i)
  | .mass => 1

/-- The product of the vertices of a word and of the lines after them; `done` are the vertices
before. -/
def wordProductAt (a : Fin 4) {n : ℕ} (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4) :
    List (Letter n) → List (Letter n) → Matrix (Fin 4) (Fin 4) ℂ
  | _, [] => 1
  | done, b :: l => letterMatrixAt a ν b * euclidLine M (lineAfter x k q (done ++ [b])) *
      wordProductAt a M x k q ν (done ++ [b]) l

/-- The trace of the closed loop, summed over the polarizations of the inner photons. -/
def wordTraceAt (a : Fin 4) {n : ℕ} (M : ℝ) (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    ℂ :=
  ∑ ν : Fin n → Fin 4, (∏ i, (Minkowski.metric (ν i) (ν i) : ℂ)) *
    (Dirac.gamma a * euclidLine M (lineAfter x k q []) * wordProductAt a M x k q ν [] l).trace

/-- The integrand of the loops with `n` photons of parameters `t` and `r` mass insertions, summed
over the flavours and all words. -/
def loopIntegrandAt (a : Fin 4) (X : Params) (n r : ℕ) (t : Fin n → ℝ) (κ : ℝ)
    (z : Vec × (Fin n → Vec)) : ℂ :=
  (Real.exp (-∑ i, t i * ∑ j, z.2 i j ^ 2) : ℂ) *
    ∑ f, ((flavors X).coeff f : ℂ) * (-(relMass X f : ℂ)) ^ r *
      ∑ l ∈ loopWords n r, wordTraceAt a (relMass X f) z.1 ![0, κ, 0, 0] z.2 l

/-- The component `a a` of the loops with `n` photons and `r` mass insertions at the external
momentum `(0, κ, 0, 0)`, in units of `(α/π) ^ (n + 1)`. -/
def loopTensorAt (a : Fin 4) (X : Params) (n r : ℕ) (t : Fin n → ℝ) (κ : ℝ) : ℝ :=
  -((n.factorial : ℝ) * (4 * π ^ 2) ^ (n + 1))⁻¹ * (∫ z, loopIntegrandAt a X n r t κ z).re

theorem letterMatrixAt_two {n : ℕ} (ν : Fin n → Fin 4) :
    letterMatrixAt 2 ν = letterMatrix ν := by
  funext b
  cases b <;> rfl

theorem wordProductAt_two {n : ℕ} (M : ℝ) (x k : Vec) (q : Fin n → Vec) (ν : Fin n → Fin 4)
    (l done : List (Letter n)) :
    wordProductAt 2 M x k q ν done l = wordProduct M x k q ν done l := by
  induction l generalizing done with
  | nil => rfl
  | cons b l ih => rw [wordProductAt, wordProduct, ih, letterMatrixAt_two]

theorem wordTraceAt_two {n : ℕ} (M : ℝ) (x k : Vec) (q : Fin n → Vec) (l : List (Letter n)) :
    wordTraceAt 2 M x k q l = wordTrace M x k q l := by
  simp only [wordTraceAt, wordTrace, wordProductAt_two]

theorem loopTensorAt_two (X : Params) (n r : ℕ) (t : Fin n → ℝ) (κ : ℝ) :
    loopTensorAt 2 X n r t κ = loopTensor X n r t κ := by
  simp only [loopTensorAt, loopTensor, loopIntegrandAt, loopIntegrand, wordTraceAt_two]

end

end QED.FourLoop.QuenchedLoop
end
