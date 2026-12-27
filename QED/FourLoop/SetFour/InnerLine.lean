/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLoop

/-!
# Group IV(d): the open line

The open line of group IV(d) at rest and at electron mass `1`, with four photons and the external
photon on one of the three internal electron lines.

* `lineProj`: the Pauli projection, written with one and with two insertions at zero momentum;
* `lineVertex`: the line with an external vertex at a momentum transfer.

These are definitions only.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE numE restE)

namespace QED.FourLoop.InnerLight

/-- The electron propagator of momentum `p - z` at rest, `p² = -1`, with the denominator
`(p - z)² + 1 = z² + 2 i z₀`. -/
noncomputable def electron (z : Fin 4 → ℂ) : Spin :=
  (sqC z + 2 * I * z 0)⁻¹ • numE 1 (restE 1 - z)

/-- The open line with the propagators `X` and the photon indices `ν`. -/
noncomputable def lineWord (ν : Fin 4 → Fin 4) (X : Fin 3 → Spin) : Spin :=
  gammaE (ν 0) * X 0 * gammaE (ν 1) * X 1 * gammaE (ν 2) * X 2 * gammaE (ν 3)

/-- The open line with one insertion `γ_μ` at zero momentum, summed over the three lines. -/
noncomputable def lineOne (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (μ : Fin 4) : Spin :=
  ∑ j, lineWord ν (Function.update S j (S j * gammaE μ * S j))

/-- The open line with two insertions at zero momentum, `γ_μ` to the left of `γ_κ`. -/
noncomputable def lineTwo (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (μ κ : Fin 4) : Spin :=
  ∑ j, lineWord ν (Function.update S j (S j * gammaE μ * S j * gammaE κ * S j)) +
    ∑ i, ∑ j ∈ Finset.Ioi i, lineWord ν
      (Function.update (Function.update S i (S i * gammaE μ * S i)) j (S j * gammaE κ * S j))

/-- **The Pauli projection of the open line** at rest. The insertions come from the external vertex
and from the derivative in the momentum transfer. -/
noncomputable def lineProj (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) : ℂ :=
  let S := fun j => electron (z j)
  let L : Spin := 1 + Dirac.gamma 0
  trace (L * lineOne S ν 0) * (-I / 4)
    - (1 / 12) * ∑ k : Fin 3, trace (gammaE k.succ * lineOne S ν k.succ)
    - (1 / 12) * ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k,
        trace (L * gammaE k.succ * gammaE l.succ * lineTwo S ν k.succ l.succ)

/-! ### The line at a momentum transfer -/

/-- The electron propagator with the extra momentum `q`. -/
noncomputable def electronAt (z q : Fin 4 → ℂ) : Spin :=
  (sqC (restE 1 - z + q) + 1)⁻¹ • numE 1 (restE 1 - z + q)

/-- The open line with the external vertex `γ^μ`: `q / 2` flows on its left, `-q / 2` on its
right. -/
noncomputable def lineVertex (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (q : Fin 4 → ℂ)
    (μ : Fin 4) : Spin :=
  ∑ j, lineWord ν fun i =>
    if i < j then electronAt (z i) ((1 / 2 : ℂ) • q)
    else if j < i then electronAt (z i) (-(1 / 2 : ℂ) • q)
    else electronAt (z j) ((1 / 2 : ℂ) • q) * Dirac.gamma μ * electronAt (z j) (-(1 / 2 : ℂ) • q)

end QED.FourLoop.InnerLight

end
