/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimMeasure
public import QED.DimReg.FormalTraceMatrix
public import QED.FourLoop.LoopC.Words
public import QED.TotalProof.LblEuclid

/-!
# Group IV(c): the integrand in four dimensions

* `frac`, `path`, `mean`: a product of two traces divided by its lines, the path of the energies,
  and the mean over the reflection of the loop momentum;
* `moms`, `vecAt`: the five momenta as complex vectors, and their integer combinations;
* `lineVal`: the thirteen lines at these momenta;
* `wordMat`, `loopVal`: the matrix of a word, and the closed loop at one loop momentum.

These are definitions only.
-/

@[expose] public section

open Matrix
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl (gammaE restE)

namespace QED.FourLoop.LoopC

/-! ### Scalar products -/

/-- The momentum `i` changes its sign. -/
def reflect (i : Fin 4) (x : Point) : Point := (Function.update x.1 i (-x.1 i), x.2)

/-- **A product of two traces divided by its lines** at the scalar products `G`. -/
noncomputable def frac (d M : ℝ) (G : Fin 5 → Fin 5 → ℂ) (τ : List (Factor Mom) × Term) : ℂ :=
  numer (d : ℂ) (M : ℂ) G τ / ∏ h, (formU M).lineAt G h ^ powers τ h

/-- The path: the energies of `k₁`, `k₃` and `r` are moved. -/
noncomputable abbrev path : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ := pathShiftOn {0, 1, 3}

/-- The mean of a product over the reflection of the loop momentum, on the path. -/
noncomputable def mean (d M : ℝ) (τ : List (Factor Mom) × Term) (x : Point) : ℂ :=
  (frac d M (gramAt path 2 x) τ + frac d M (gramAt path 2 (reflect 2 x)) τ) / 2

/-- The products that occur. -/
def IsTerm (τ : List (Factor Mom) × Term) : Prop := τ ∈ subTerms ++ treeTerms ++ slashTerms

/-! ### Vectors -/

/-- The momenta `k₁, k₃, l, r` and the external momentum. -/
noncomputable def moms (q₁ q₃ l r : Fin 4 → ℂ) : Fin 5 → Fin 4 → ℂ := ![q₁, q₃, l, r, restE 1]

/-- An integer combination of the momenta. -/
def vecAt (m : Fin 5 → Fin 4 → ℂ) (v : Mom) (μ : Fin 4) : ℂ := ∑ a, (v a : ℂ) * m a μ

/-- The scalar product without complex conjugation. -/
def dotC (v w : Fin 4 → ℂ) : ℂ := ∑ μ, v μ * w μ

/-- The square of an integer combination of the momenta. -/
def sqAt (m : Fin 5 → Fin 4 → ℂ) (v : Mom) : ℂ := dotC (vecAt m v) (vecAt m v)

/-- **The thirteen lines**, with the numbers of `Term`. -/
def lineVal (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (n : ℕ) : ℂ :=
  [sqAt m k₁, sqAt m (k₃ - k₁), sqAt m k₃, sqAt m rU,
    sqAt m (ext + k₁) + 1, sqAt m (ext + k₃) + 1, sqAt m (ext + rU) + 1,
    sqAt m (ext + (k₁ + rU)) + 1, sqAt m (ext + (k₃ + rU)) + 1,
    sqAt m lU + M ^ 2, sqAt m (lU + k₁) + M ^ 2, sqAt m (lU + k₃) + M ^ 2,
    sqAt m rU + 1].getD n 1

/-- The matrix of a word, for the mass `M` and the values `i` of the indices. -/
noncomputable def wordMat (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (w : List (Factor Mom)) :
    Matrix (Fin 4) (Fin 4) ℂ := (w.map (factorMat gammaE M (vecAt m) i)).prod

/-- **The closed loop** at one loop momentum, for the values `i` of the indices. -/
noncomputable def loopVal (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) : ℂ :=
  ((loops lU).map fun τ => τ.coef * (wordMat M m i τ.word).trace *
    (τ.den.map fun n => (lineVal M m n)⁻¹).prod).sum

/-- The values of the indices: the photons, the external photon and the derivative. -/
def idxAt (a : Fin 3 → Fin 4) (u ρ : Fin 4) (q : ℕ) : Fin 4 := [a 0, a 1, a 2, u, ρ].getD q 0

end QED.FourLoop.LoopC

end
