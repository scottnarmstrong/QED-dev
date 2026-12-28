/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Algebra.Bar
public import QED.Frozen.Algebra.Spinor
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.WickModel.IsOnePI

@[expose] public section

open Matrix Complex
open QED.WickModel (Params IsOnePI)

namespace QED.Graded

/-- (G-L₅) **The magnetic moment through `L` loops, response definition, 1PI-vertex form** (author
ruling D-9; successor of (R₀) for the graded model): the coefficient `μ` in the field of the primary
source's p. 383, used in (64.6)–(64.7). Let `m = M_open` be the open-line mass. For Breit-frame
on-shell momenta `p = (E, -q/2, 0, 0)`, `p' = (E, q/2, 0, 0)` with `q > 0` sufficiently small, the
1PI vertices (Gf₁) of the orders `e, e³, …, e^(2L+1)`, with their counterterm graphs, have limits
`V_j` (Gf₂) as `ε → 0⁺`, and `∑_j ū₊(p') V_j²(p', p) u₊(p)`, spins up along `z`, equals
`2 i m μ q + o(q)` as `q → 0⁺`. (G-L₃) is the same condition for the LSZ amplitudes. The condition
makes sense for every choice `D` of the counterterms; the physical ones are renormalized (G₁₂).
Source-facing for `M_open > 0`, where `μ` is unique if it exists. -/
def IsVertexResponseMomentThrough {F : Type} [Fintype F] [DecidableEq F] (P : Params)
    (Φ : Lepton.Flavors F) (D : Counterterms F) (L : ℕ) (μ : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ (q : ℝ) (p' p : Fin 4 → ℝ),
    Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2 → Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2 →
    0 < p' 0 → 0 < p 0 → 0 < q → q < δ → p' 1 = q / 2 → p 1 = -(q / 2) → p' 2 = 0 → p 2 = 0 →
    p' 3 = 0 → p 3 = 0 →
    ∃ V : ℕ → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ j ≤ L, IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C) (2 * j + 1) p' p (V j)) ∧
      ‖∑ j ∈ Finset.range (L + 1), Dirac.bar (Dirac.spinor (Φ.mass Φ.openLine) p' 0) ⬝ᵥ
          (V j 2 *ᵥ Dirac.spinor (Φ.mass Φ.openLine) p 0) -
        2 * I * Φ.mass Φ.openLine * μ * q‖ ≤ η * q

end QED.Graded

end
