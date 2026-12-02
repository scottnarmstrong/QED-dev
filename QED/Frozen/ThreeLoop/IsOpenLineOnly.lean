/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.Contraction

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.ThreeLoop

/-- (Se₁) **Sixth-order set (e) at order `7`: no closed fermion loop** (decisions D-49.4, D-54.3
P3, D-63.2; Aoyama–Kinoshita–Nio (2019), source `akn-2019`, p. 8, "a diagram without an electron
loop such as (e) in Figure 3", and Fig. 3 (e), p. 9, 50 diagrams). Every vertex of `C` is a
fermion vertex on the open line, that is, on the cycle of the fermion pairing through the
external field `Ψ(x)`; this is the text of the first conjunct of the third clause of (Sc₃). A
`photonCt` vertex carries no fermion field and a closed fermion loop is not on the open line, so
both are excluded. The grading is not read.

In the family vertex (Gf₁) at total graded order `K = 7`, with the 1PI filter, this is the set (e)
family (count by vertex orders and photon fields; the 1PI filter removes the graphs with a
self-energy or a counterterm on an external leg):
* seven `gauge` vertices: the 50 diagrams of set (e) (three loops);
* one level-`0` counterterm in a two-loop vertex skeleton without a fermion loop (a `fermionCt`
  with five `gauge` vertices or a `gaugeCt` with four): the counterterm graphs of its one-loop
  subgraphs (two loops);
* two level-`0` counterterms in the one-loop vertex skeleton (one loop);
* one level-`1` counterterm in the one-loop vertex skeleton (a `gaugeCt` with two `gauge` vertices
  or a `fermionCt` with three): the counterterm graphs of the two-loop subgraphs (one loop). These
  are also selected by the third clause of (Sc₃) (theorem (ME₂)); (HS₆) evaluates them at the
  vacuum-polarization share (Sc₂), (HE₆) at the level-`1` remainder (Se₂′);
* the tree graph of the level-`2` `gaugeCt`, which contributes to `F₁` only.

The orbit counts are proof obligations of the enumeration step, not part of this definition. -/
def IsOpenLineOnly {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) : Prop :=
  ∀ t : Fin N, ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

end QED.ThreeLoop

end
