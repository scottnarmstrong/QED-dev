/-
Released under Apache 2.0.
-/
module

public import QED.Frozen.ThreeLoop.IsVPShareOnShell
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.FourLoop.IsTwoLoopVPSelfEnergy
public import QED.Frozen.FourLoop.IsVPChainSelfEnergy
public import QED.Frozen.FourLoop.IsTwoLoopVPShareOnShell
public import QED.Frozen.FourLoop.IsVPChainTwoShareOnShell

/-!
# The on-shell shares of the level-two electron counterterms

The three-loop definition `QED.ThreeLoop.IsVPShareOnShell` fixes the share of the order-`e⁴`
electron counterterms `(d₁, d₂, d_m)` that belongs to the second-order vacuum polarization. This
file states the same conditions one order higher, for the two families that the four-loop groups
II(a) and II(c) subtract:

* `IsTwoLoopVPShareOnShell`: one fourth-order vacuum-polarization element on the photon of the
  one-loop self-energy and of the one-loop vertex;
* `IsVPChainTwoShareOnShell`: a chain of two second-order elements on that photon.

In both, a triple `s = (d₁, d₂, d_m)` (coefficients before the factor `e⁶`) replaces the level-`2`
fermion counterterms, and the on-shell conditions of orders `e⁶` (self-energy, value and slope)
and `e⁷` (charge) are imposed on the family together with its tree graph.

The definitions are frozen, one per file, in `QED/Frozen/FourLoop/`. This module only collects them.
-/
