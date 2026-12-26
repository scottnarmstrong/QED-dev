/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.LevelTwo
public import QED.FourLoop.Shares.Definitions
public import QED.Frozen.VPChain.IsVPChain
public import QED.Frozen.FourLoop.ElectronFlavors
public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.IsOrderNineShareLimit

/-!
# The statement that a group of four-loop graphs has a given coefficient

The two definitions `IsOrderNineLimit` and `IsOrderNineShareLimit` have the binders, the quantifier
order and the conditions of the three-loop theorem
`QED.ThreeLoop.isFormFactorPair_vertexSetC_pauli_limit`, one order higher:

* `IsOrderNineLimit Sel A`: the 1PI graphs of order `e⁹` with the property `Sel`, at the
  counterterms of the theory, contribute `A` to the coefficient of `(α/π)⁴` in the anomalous
  magnetic moment `F₂(0)`. This is the form for the groups I(a) and I(b), which read no
  electron counterterm of level `2`: I(a) reads none, and I(b) reads those of level `0`, inside its
  fourth-order vacuum polarization.
* `IsOrderNineShareLimit Sel Share A`: the same, with the level-`2` electron counterterms replaced
  by the part of them, `Share`, that belongs to the group. This is the form for the groups II(a) and
  II(c).

For set (c) at three loops the replacement is made at level `1`, with the share
`QED.ThreeLoop.IsVPShareOnShell`.

The definitions are frozen, one per file, in `QED/Frozen/FourLoop/`. This module only collects them.
-/
