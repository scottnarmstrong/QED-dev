/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopTensorB

/-!
# The loop with five sites and one more photon

The derivative of a propagator is minus the product of two propagators with `γ_ρ` between them. So
the loop with four vertices and one derivative is a loop with five sites `N 0, …, N 4`, one of
which brings no momentum and has the matrix `γ_ρ`. The line after the site `N j` has the momentum
`P j`.

An inner photon that is attached to this loop has at most two sites on one of its two sides. This
gives fifteen graphs:

* `selfFive`: the photon begins and ends on the line `j`;
* `vertFive`: it encloses the site `j`;
* `pairFive`: it encloses the sites `j` and `j + 1`.

`chordFive` is their sum and `massFive` the sum of the five mass insertions. The propagator of the
inner photon is not included.

These are definitions only.
-/

@[expose] public section

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring QED.TotalProof.Lbl

/-- The trace `N 0 * S 0 * … * N 4 * S 4`. -/
noncomputable def five (N S : Fin 5 → Mat) : ℂ := (ringProd N S).trace

/-- The propagators along the loop. -/
noncomputable def props (P : Fin 5 → E4) : Fin 5 → Mat := fun j => propE (P j)

/-- The inner photon with the momentum `l` around a line with the momentum `p`. -/
noncomputable def selfE (p l : E4) : Mat := ∑ ν, gammaE ν * propE (p + l) * gammaE ν

/-- The inner photon around the vertex `N` between lines with the momenta `p` and `p'`. -/
noncomputable def vertE (N : Mat) (p p' l : E4) : Mat :=
  ∑ ν, gammaE ν * propE (p + l) * N * propE (p' + l) * gammaE ν

/-- The self-energy on the line `j`. -/
noncomputable def selfFive (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) : ℂ :=
  five N (Function.update (props P) j (propE (P j) * selfE (P j) l * propE (P j)))

/-- The vertex correction at the site `j`. -/
noncomputable def vertFive (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) : ℂ :=
  five (Function.update N j (vertE (N j) (P (j - 1)) (P j) l)) (props P)

/-- The inner photon around the sites `j` and `j + 1`. -/
noncomputable def pairFive (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) : ℂ :=
  ∑ ν, five
    (Function.update (Function.update N j (gammaE ν * propE (P (j - 1) + l) * N j)) (j + 1)
      (N (j + 1) * propE (P (j + 1) + l) * gammaE ν))
    (Function.update (props P) j (propE (P j + l)))

/-- **The fifteen graphs with an inner photon of momentum `l`.** -/
noncomputable def chordFive (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) : ℂ :=
  ∑ j, (selfFive N P l j + vertFive N P l j + pairFive N P l j)

/-- The five mass insertions. -/
noncomputable def massFive (N : Fin 5 → Mat) (P : Fin 5 → E4) : ℂ :=
  ∑ j, five N (Function.update (props P) j (propE (P j) * propE (P j)))

end QED.FourLoop.LoopB

end
