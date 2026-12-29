/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Statement.OrderNineOpen
public import QED.FourLoop.Statement.OrderNineAssembly
public import QED.FourLoop.Groups.TotalSplit
public import QED.FourLoop.SetFour.GraphGroupB
public import QED.FourLoop.SetFour.GraphGroupC
public import QED.FourLoop.SetFour.GraphGroupD
public import QED.FourLoop.Results.GroupLimitD
public import QED.FourLoop.Shares.Existence
public import QED.ChainProof.SetECrossDom

/-!
# The coefficient of group V

Group V consists of the 518 vertex graphs of order `e⁹` with one open electron line and no closed
electron loop, with their counterterm graphs. The electron counterterms of the full theory also
renormalize graphs with closed loops. The parts that belong to the groups II and III
(`Allocation`) are subtracted, and group V is read with the rest (`Allocation.remainder`).

* `IsGroupVCoefficient A`: group V contributes `A` to the coefficient of `(α/π)⁴` of the electron
  `g/2 - 1`, in the theory with electrons only.
* `OtherValues`, `OtherValues.Holds`: values for the other 373 graphs, each with the statement of
  its own group. No numerical value is used here.
* `amplitude`, `otherAmplitude`: the two parts of the full vertex for a choice of the allocation.
-/

@[expose] public section

open QED.WickModel QED.OrderNine Filter Topology Set
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.GroupV

noncomputable section

/-- Three electron counterterms `(d₁, d₂, d_m)` of one level. -/
abbrev Triple := ℝ × ℝ × ℝ

/-! ### The allocation of the counterterms -/

/-- The parts of the electron counterterms that belong to the groups II and III. -/
structure Allocation where
  /-- The part of level `1` that belongs to one second-order vacuum polarization. Graphs with this
  part belong to the groups II(b) and III. -/
  polarization : Triple
  /-- The part of level `2` that belongs to group III. -/
  dressedLine : Triple
  /-- The part of level `2` that belongs to a fourth-order vacuum polarization, group II(a). -/
  twoLoopPolarization : Triple
  /-- The part of level `2` that belongs to two second-order vacuum polarizations on one photon
  line, group II(c). -/
  polarizationChain : Triple

/-- **The conditions on the allocation**: each part satisfies the on-shell conditions and the
normalization of the charge for its own graphs. -/
def Allocation.IsOnShell (P : Params) (D : Ct) (x : Allocation) : Prop :=
  Shares.IsDressedLineShareOnShell P (flavors P) D (x.polarization, x.dressedLine) ∧
  Shares.IsTwoLoopVPShareOnShell P (flavors P) D x.twoLoopPolarization ∧
  Shares.IsVPChainTwoShareOnShell P (flavors P) D x.polarizationChain

/-- **The counterterms of group V**: `D` without the parts of the groups II and III. -/
def Allocation.remainder (D : Ct) (x : Allocation) : Ct :=
  levelTwoRemainder (levelTwoRemainder (lineRemainder D x.polarization x.dressedLine)
    x.twoLoopPolarization) x.polarizationChain

/-- One allocation for all parameters and counterterms. -/
abbrev Choice := Params → Ct → Allocation

/-- The allocation is on shell at all physical parameters. -/
def Choice.IsOnShell (a : Choice) : Prop :=
  ∀ P D, Physical P → through P D → (a P D).IsOnShell P D

/-- The vertex of the graphs with one open line, with the counterterms of group V. -/
def amplitude (a : Choice) : Amplitude := fun P D => openSector P ((a P D).remainder D)

/-! ### The statement for the group -/

/-- `V` is the limit of the group V vertex for the Feynman prescription `ε → 0⁺`, with
counterterms `X`. The graphs are the one-particle irreducible vertex graphs of order `e⁹` with an
open electron line only. -/
def IsVertexLimit (P : Params) (X : Ct) (p' p : Momentum) (V : Vertex) : Prop :=
  Graded.IsFamilyVertexLimit P (electronFlavors P) X
    (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 9 p' p V

/-- The group V vertex has a limit for `ε → 0⁺`; every limit has a pair of form factors, and for
every such pair the anomalous magnetic moment, in units of `(α/π)⁴`, differs from `A` by less than
`η`. -/
def IsCloseTo (P : Params) (X : Ct) (p' p : Momentum) (A η : ℝ) : Prop :=
  (∃ V, IsVertexLimit P X p' p V) ∧
  ∀ V, IsVertexLimit P X p' p V →
    (∃ F, OneLoop.IsFormFactorPair P.e P.m p' p V F) ∧
    ∀ F, OneLoop.IsFormFactorPair P.e P.m p' p V F → ‖observable P F - (A : ℂ)‖ < η

/-- **Group V contributes `A`** to the coefficient of `(α/π)⁴` of the electron `g/2 - 1`, in the
theory with electrons only. The counterterms are those of the full theory without the parts of the
groups II and III. The order of the limits is that of the statements for the other groups: first
`ε → 0⁺`, then the momentum transfer, then the photon mass and the photon cutoff, then the masses
of the regulator fermions. -/
def IsGroupVCoefficient (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    Cutoffs P₀ fun P => (∃ D, through P D) ∧ ∀ D, through P D →
      (∃ x : Allocation, x.IsOnShell P D) ∧ ∀ x : Allocation, x.IsOnShell P D →
      ∃ q₀ > 0, ∀ p' p, OrderNine.shell P.m q₀ p' p → IsCloseTo P (x.remainder D) p' p A η

/-! ### The other 373 graphs -/

/-- Values for the graphs outside group V. The groups I(a) and I(b) are not listed, since their
value is `OrderNine.knownValue`. -/
structure OtherValues where
  /-- Group I(c). -/
  ic : ℝ
  /-- Group I(d). -/
  id : ℝ
  /-- Group II(a). -/
  iia : ℝ
  /-- Group II(b). -/
  iib : ℝ
  /-- Group II(c). -/
  iic : ℝ
  /-- Group III. -/
  iii : ℝ
  /-- Group IV(a). -/
  iva : ℝ
  /-- Group IV(b). -/
  ivb : ℝ
  /-- Group IV(c). -/
  ivc : ℝ
  /-- Group IV(d). -/
  ivd : ℝ

/-- The sum over the groups I to IV. -/
def OtherValues.sum (v : OtherValues) : ℝ :=
  knownValue + v.ic + v.id + (v.iva + v.ivb + v.ivc + v.ivd) +
    (v.iia + v.iic + v.iib + v.iii)

/-- **Each value is the coefficient of its group**, in the statement of that group. -/
def OtherValues.Holds (v : OtherValues) : Prop :=
  IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
    (fun P D z => IsDressedVPShareOnShell P (electronFlavors P) D z) v.ic ∧
  IsOrderNinePhotonShareLimit (fun C g => IsSetId C g)
    (fun P D z => IsQuenchedVPShareOnShell P (electronFlavors P) D z) v.id ∧
  IsOrderNineShareLimit (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g)
    (fun P D z => Shares.IsTwoLoopVPShareOnShell P (electronFlavors P) D z) v.iia ∧
  IsOrderNineShareLimitAt 1 (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g)
    (fun P D z => ThreeLoop.IsVPShareOnShell P (electronFlavors P) D z) v.iib ∧
  IsOrderNineShareLimit (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g)
    (fun P D z => Shares.IsVPChainTwoShareOnShell P (electronFlavors P) D z) v.iic ∧
  IsGroupIIICoefficient v.iii ∧
  IsOrderNineLimit (fun C g => IsSetIVa C g) v.iva ∧
  IsOrderNineLimit (fun C g => IsSetIVb C g) v.ivb ∧
  IsOrderNineLimit (fun C g => IsSetIVc C g) v.ivc ∧
  IsOrderNineLimit (fun C g => IsSetIVd C g) v.ivd

/-- The vertex of the graphs outside group V. The groups II and III are read with their parts of
the counterterms, the other groups with the full counterterms. -/
def otherAmplitude (a : Choice) : Amplitude := fun P D p' p ε =>
  let x := a P D
  knownPart P D p' p ε + dressedVertex P D p' p ε + quenchedVertex P D p' p ε +
    (shapeAmplitude (fun C g => IsSetIVa C g) P D p' p ε +
     shapeAmplitude (fun C g => IsSetIVb C g) P D p' p ε +
     shapeAmplitude (fun C g => IsSetIVc C g) P D p' p ε +
     shapeAmplitude (fun C g => IsSetIVd C g) P D p' p ε) +
    (shapeAmplitude (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g) P
       (D.withLevel 2 (fun _ => x.twoLoopPolarization) (D.d₃ 2)) p' p ε +
     shapeAmplitude (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g) P
       (D.withLevel 2 (fun _ => x.polarizationChain) (D.d₃ 2)) p' p ε +
     shapeAmplitude (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g) P
       (atOne D x.polarization) p' p ε +
     ∑ i : GroupIIIPart, shapeAmplitude i.graphs P
       (GroupIIIPart.counterterms D x.polarization x.dressedLine i) p' p ε)

end

end QED.FourLoop.GroupV

end
