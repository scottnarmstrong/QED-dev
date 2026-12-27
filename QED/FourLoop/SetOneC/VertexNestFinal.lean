/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.VertexNestForm
public import QED.FourLoop.SetOneC.VertexNestOuter

/-!
# The nested form of group I(c)

If the dressed polarization has a spectral representation, then for all sufficiently small `ε > 0`
group I(c) with its counterterm insertions is the one-loop vertex whose photon carries the dressed
polarization. How small `ε` has to be may depend on the parameters, the counterterms and the
momenta, as in `NestedVertexStatement`. The spectral representation is proved as
`spectrumStatement`.
-/

@[expose] public section

open Filter Topology

namespace QED.FourLoop.DressedLoop.Nest

/-- **The nested form of group I(c)**, from the spectral representation of the dressed
polarization. -/
theorem nestedVertex_of_spectrum (hS : SpectrumStatement) : NestedVertexStatement :=
  nestedVertex_of_tiltedForm hS fun _ _ hX hD p' p _ =>
    eventually_nhdsWithin_of_forall fun _ hε => tiltedForm_dressed hX hD hε p' p

end QED.FourLoop.DressedLoop.Nest

end
