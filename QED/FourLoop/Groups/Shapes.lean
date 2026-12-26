/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.VertexOrder
public import QED.Frozen.FourLoop.OnOpenLine
public import QED.Frozen.FourLoop.SameElement
public import QED.Frozen.FourLoop.IsVPElement
public import QED.Frozen.FourLoop.IsSetIIa
public import QED.Frozen.FourLoop.IsSetIIc
public import QED.Frozen.FourLoop.IsSetIb

/-!
# The shapes of the four-loop groups I(b), II(a) and II(c)

Predicates on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices. They
speak only of the open line, the closed fermion loops, the photon lines and the order in `e`.
The groups are those of Aoyama, Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.

The definitions are frozen, one per file, in `QED/Frozen/FourLoop/`. This module only collects them.
-/
