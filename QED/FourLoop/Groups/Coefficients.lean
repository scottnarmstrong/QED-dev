/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIa
public import QED.Frozen.FourLoop.A1EightSetIb
public import QED.Frozen.FourLoop.A1EightSetIIa
public import QED.Frozen.FourLoop.A1EightSetIIc

/-!
# The coefficients of the four-loop groups I(a), I(b), II(a), II(c)

Each number is the contribution of one group to the coefficient of `(α/π)⁴`, `α = e²/(4π)`, in
`F₂(0)`. Three of them are closed forms, written with series and no function defined in this
project. The coefficient of II(a) is a one-dimensional integral of functions that the three-loop
statements use. The names of the groups are those of Aoyama, Hayakawa, Kinoshita, Nio,
arXiv:1205.5368, Table I.

The definitions are frozen, one per file, in `QED/Frozen/FourLoop/`. This module only collects them.
-/
