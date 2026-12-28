/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLSZAmplitudePart

@[expose] public section

open Complex
open QED.WickModel (Params)

namespace QED.Graded

/-- (G-L₃) **The magnetic moment through `L` loops, response definition, LSZ form** (author ruling
D-9; successor of (L₅) for the graded model): the coefficient `μ` in the field of the primary
source's p. 383, used in (64.6)–(64.7). Let `m = M_open` be the open-line mass. For Breit-frame
on-shell momenta `p = (E, -q/2, 0, 0)`, `p' = (E, q/2, 0, 0)` with `q > 0` sufficiently small, the
LSZ amplitudes (G-L₁) of the orders `e, e³, …, e^(2L+1)` exist, and their sum, in the component
`M²₊₊(p', p)` with spins up along `z`, equals `2 i m μ q + o(q)` as `q → 0⁺`. For the tree amplitude
(`L = 0`) this gives the Bohr magneton `e/(2m)`, that is `g = 4 m μ / e = 2` in (64.16).
Source-facing for `M_open > 0`, where `μ` is unique if it exists. -/
def IsLSZResponseMomentThrough {F : Type} [Fintype F] [DecidableEq F] (P : Params)
    (Φ : Lepton.Flavors F) (D : Counterterms F) (L : ℕ) (μ : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ (q : ℝ) (p' p : Fin 4 → ℝ),
    Minkowski.dot p' p' = -Φ.mass Φ.openLine ^ 2 → Minkowski.dot p p = -Φ.mass Φ.openLine ^ 2 →
    0 < p' 0 → 0 < p 0 → 0 < q → q < δ → p' 1 = q / 2 → p 1 = -(q / 2) → p' 2 = 0 → p 2 = 0 →
    p' 3 = 0 → p 3 = 0 →
    ∃ M : ℕ → Fin 2 → Fin 2 → Fin 4 → ℂ,
      (∀ j ≤ L, IsLSZAmplitudePart P Φ D (2 * j + 1) p' p (M j)) ∧
      ‖∑ j ∈ Finset.range (L + 1), M j 0 0 2 - 2 * I * Φ.mass Φ.openLine * μ * q‖ ≤ η * q

end QED.Graded

end
