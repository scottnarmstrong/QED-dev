/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumPolarization
public import QED.FourLoop.SetOneC.VertexNestForm
public import QED.FourLoop.SetOneC.VertexNestOuter
public import QED.FourLoop.SetOneD.Assembly
public import QED.FourLoop.SetOneD.NestCount

/-!
# Group I(d): the nested vertex, and the group theorem from three statements

The polarization with a single closed loop has a spectral form at `0 < ε ≤ 1` (`spectrumStatement`),
and group I(d) is the one-loop vertex with this polarization on its photon
(`nestedVertexStatement`). So the first two of the five statements in
`QED.FourLoop.SetOneD.Assembly` are proved here. The other three are about the polarization at
spacelike momentum: `ValueStatement`, `ParameterStatement` and `FlavourStatement`. They imply the
group statement (`isOrderNinePartsLimit_Id_of_polarization`). `ValueStatement` is proved in
ValueLimit.lean, and the other two follow from the bounds `Copies.Remainders` (CopyTheorem.lean).
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.Graded
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.DressedLoop (irreducible_spectrum)
open QED.FourLoop.DressedLoop.Nest
open QED.FourLoop.Nested (EuclideanLimit PhotonLimit FermionLimit value)

namespace QED.FourLoop.QuenchedLoop

/-- **The polarization with a single closed loop has a spectral representation** for `0 < ε ≤ 1`. -/
theorem spectrumStatement : SpectrumStatement := fun X D hX hD =>
  irreducible_spectrum hX hD (quenchedShare X D) _ fun _ _ h => h.1

namespace Nest

theorem order_quenched : ∀ n : Fin 7, ∀ e ∈ quenchedRows n.val,
    gradedOrder (kinds e.kinds) (attachGrade e.grad) ≤ 9 := by
  decide +kernel

/-- **Group I(d) at tilted energies**, for every `ε > 0`: the outer loop around a continuation of
the polarization with a single closed loop. -/
theorem tiltedForm_quenched {X : Params} {D : Ct} (hX : Physical X) (hD : lower X D) {ε : ℝ}
    (hε : 0 < ε) (p' p : Fin 4 → ℝ) :
    TiltedForm X ε p' p (quenchedPolarization X D ε) (quenchedVertex X D p' p ε) := by
  have h := tiltedForm_rows hX (uniform_share hD (quenchedShare X D)) hε p' p (Finset.range 7)
    quenchedRows (fun N hN => one_quenched ⟨N, Finset.mem_range.1 hN⟩)
    (fun N hN => order_quenched ⟨N, Finset.mem_range.1 hN⟩)
  have e1 : quenchedPolarization X D ε = _ :=
    funext fun k => funext fun a => funext fun b => quenchedPolarization_rows X D ε k a b
  have e2 : quenchedVertex X D p' p ε = _ :=
    funext fun μ => funext fun i => funext fun j => quenchedVertex_rows X D p' p ε μ i j
  rw [e1, e2]
  exact h

end Nest

/-- **The nested form of group I(d)**: for all small `ε > 0` the group is the one-loop vertex whose
photon carries the polarization with a single closed loop. -/
theorem nestedVertexStatement : NestedVertexStatement :=
  fun X D hX hD p' p _ => eventually_eq_vertex le_rfl (spectrumStatement X D hX hD)
    (eventually_nhdsWithin_of_forall fun _ hε => Nest.tiltedForm_quenched hX hD hε p' p)

/-- **The group statement for I(d) from explicit limits of the polarization**: if the polarization
tends to `R` as `ε → 0+`, `R` to `S` without photon regulators and `S` to `T` without fermion
regulators, with the bounds of `PhotonLimit` and `FermionLimit`, then the coefficient of `(α/π)⁴` is
`∫₀¹ (1 - y) T(y² / (1 - y)) dy`. -/
theorem isOrderNinePartsLimit_Id_of_explicit {R S : Params → ℝ → ℝ} {T : ℝ → ℝ}
    (h : EuclideanLimit quenchedPolarization R) (hR : PhotonLimit R S) (hS : FermionLimit S T) :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) (value T) :=
  isOrderNinePartsLimit_Id_of_limits nestedVertexStatement spectrumStatement h hR hS

/-- **The group statement for I(d) from three statements** about the polarization at
spacelike momentum: the limit `ε → 0+`, the photon-parameter form and the flavours. The coefficient
is `coefficientId`. -/
theorem isOrderNinePartsLimit_Id_of_polarization (h₁ : ValueStatement) (h₂ : ParameterStatement)
    (h₃ : FlavourStatement) :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) coefficientId :=
  isOrderNinePartsLimit_Id_of_interfaces nestedVertexStatement spectrumStatement h₁ h₂ h₃

end QED.FourLoop.QuenchedLoop

end
