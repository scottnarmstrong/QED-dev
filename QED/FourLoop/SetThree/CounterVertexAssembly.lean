/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexCheck
public import QED.FourLoop.SetThree.CounterVertexPairValue

/-!
# The values of the 71 vertex graphs with counterterms

* `counterVertexFormula_of`: `CounterVertexFormula` follows from `PairFormula` for the 54 graphs
  with two photons and one counterterm.
* `counterVertexFormula`: **the values of all 71 graphs.**
* `pair_twoPv`: with plain photons the value of the 54 graphs is the known one, `m⁸ e⁻¹` times the
  sum of `twoPv` over the two skeletons.
-/

@[expose] public section

open Complex
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainProof.SetECtProj
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Link
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

variable {X : Params}

/-- The values of the 71 graphs, from those of the 54 graphs with two photons. -/
theorem counterVertexFormula_of (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D)
    (hP : ∀ E : Ct, E.d₁ electron 0 = E.d₂ electron 0 → PairFormula X D E) :
    CounterVertexFormula X D := fun E =>
  ⟨fun hE => ⟨hP E hE, doubleFormula h he hd hE⟩, fun hE => innerFormula h he hd hE⟩

/-- **The values of the 71 vertex graphs with counterterms.** -/
theorem counterVertexFormula (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) :
    CounterVertexFormula X D :=
  counterVertexFormula_of h he hd fun _ hE => pairFormula h he hd hE

/-- With plain photons the 54 graphs have the known value. -/
theorem pair_twoPv (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) {E : Ct}
    (hE : E.d₁ electron 0 = E.d₂ electron 0) :
    HasRestValue X (plainRows pairGraphs X E) ((X.e : ℂ)⁻¹ * ((X.m : ℂ) ^ 8 *
      ∑ s, twoPv X s ![(kineticPart X E 0 : ℂ), (massPart X E 0 : ℂ)])) := by
  have h1 := (pairFormula h he hd hE).1
  rw [← plain_twoPv h he]
  simpa using h1

end QED.FourLoop.Rows

end
