/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Assembly
public import QED.FourLoop.SetOneC.Converges
public import QED.FourLoop.SetOneC.Decouple
public import QED.FourLoop.SetOneC.FlavourSlope
public import QED.FourLoop.SetOneC.PolarizationValueFinal
public import QED.FourLoop.SetOneC.SpectrumPolarization
public import QED.FourLoop.SetOneC.UnitBound
public import QED.FourLoop.SetOneC.VertexNestFinal

/-!
# Group I(c): the group theorem

`isOrderNinePhotonShareLimit_Ic` puts the parts together: the vertex group is an outer loop around
the dressed polarization (`Nest.nestedVertex_of_spectrum`), the dressed polarization has a spectral
form for `0 < ε ≤ 1` (`spectrumStatement`) and the stated value at spacelike momentum
(`PolarizationValue.polarizationValueStatement`), and the decay of the two-loop density
(`unitBound`) allows the removal of the regulators.

The coefficient `coefficientIc` is given as an explicit integral. Its integrals converge absolutely
(`QED.FourLoop.SetOneC.Converges`). No numerical value of it is proved in this file; its decimals,
with an error of at most `10⁻⁵¹`, are proved as `coefficientIc_near` in
`QED.FourLoop.SetOneC.Decimals`.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop

/-- The slope of the two-loop density is bounded, uniformly in the momentum. -/
theorem slope_statement : SlopeStatement :=
  Flavour.slopeStatement_of_unitBound unitBound

/-- The heavy fermion masses can be removed from the dressed polarization. -/
theorem decoupling_statement : DecouplingStatement :=
  decoupling_statement_of unitBound

/-- **Group I(c).** The dressed-loop vertex group with its counterterm insertions, at the share of
the counterterms that belongs to it, has the coefficient `coefficientIc` of `(α/π)⁴`. -/
theorem isOrderNinePhotonShareLimit_Ic :
    IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D σ => IsDressedVPShareOnShell P (electronFlavors P) D σ) coefficientIc :=
  isOrderNinePhotonShareLimit_Ic_of_interfaces (Nest.nestedVertex_of_spectrum spectrumStatement)
    spectrumStatement PolarizationValue.polarizationValueStatement
    slope_statement pairing_statement decoupling_statement

/-- **Group I(c), in the general form for groups with counterterm shares.** -/
theorem isOrderNinePartsLimit_Ic :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D E => ∃ σ, IsDressedVPShareOnShell P (electronFlavors P) D σ ∧
        E = fun _ => withPhotonShare D σ) coefficientIc :=
  IsOrderNinePartsLimit.iff_photonShareLimit.mpr isOrderNinePhotonShareLimit_Ic

/-- Group I(c) has no other coefficient. -/
theorem coefficient_Ic_iff {A : ℝ} :
    IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D σ => IsDressedVPShareOnShell P (electronFlavors P) D σ) A ↔ A = coefficientIc :=
  ⟨fun h => h.unique isOrderNinePhotonShareLimit_Ic, fun h => h ▸ isOrderNinePhotonShareLimit_Ic⟩

end QED.FourLoop.DressedLoop

end
