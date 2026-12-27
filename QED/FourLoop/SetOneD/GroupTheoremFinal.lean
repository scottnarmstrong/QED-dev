/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.GroupTheorem
public import QED.FourLoop.SetOneD.ElectronMassTwo
public import QED.FourLoop.SetOneD.ElectronSum
import QED.FourLoop.SetOneD.CopyRemainders
import QED.FourLoop.SetOneD.ElectronMassSets
import QED.FourLoop.SetOneD.ElectronTableBound
import QED.FourLoop.SetOneD.InnerAssembly
import QED.FourLoop.SetOneD.InnerBoth
import QED.FourLoop.SetOneD.InnerOneSum
import QED.FourLoop.SetOneD.InnerSingle
import QED.FourLoop.SetOneD.InnerTermForms

/-!
# Group I(d): the group theorem

`isOrderNinePartsLimit_Id`: the one-loop vertex graphs whose photon carries a three-loop vacuum
polarization with a single closed electron loop, with their counterterm graphs at the shares of the
counterterms that belong to them, have the coefficient `coefficientId`. It has no hypotheses. The
bounds at electron mass one, on which `QED.FourLoop.SetOneD.GroupTheorem` is conditional, are proved
in `remainders_exist` from

* the majorants of the tables (`oneTable_sets`, `tableBound`);
* the sums of their subtraction terms (`subtractOne`, `innerLink`).

The coefficient is the integral of an explicit density (`coefficientId_eq_integral`), which
converges absolutely (`density_integrable`). No numerical value of it is proved here.
-/

@[expose] public section

open MeasureTheory Set QED.FourLoop.Nested
open QED.TwoLoop.UnitVPLink (photonVar)
open QED.FourLoop.QuenchedLoop.Copies QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop

/-- **The subtraction terms of the loops with two photons are the singular parts.** -/
theorem innerLink : InnerLink massRatio :=
  innerLink_of termForms (single_integrable termForms) (both_integrable termForms)
    (single_sum termForms) fun _ ht _ hs => both_sum termForms ht hs

/-- **The bounds at electron mass one** hold. -/
theorem remainders_exist : ∃ G g, Remainders massRatio G g := by
  obtain ⟨K, hK⟩ := tableBound
  obtain ⟨C, -, h⟩ := remainders_ratio oneTable_sets subtractOne hK innerLink
  exact ⟨_, _, h⟩

/-- **Group I(d), in the general form for groups with counterterm shares.** The one-loop vertex
graphs whose photon carries a three-loop vacuum polarization with a single closed electron loop,
with their counterterm graphs at the shares of the counterterms that belong to them, have the
coefficient `coefficientId` of `(α/π)⁴`. -/
theorem isOrderNinePartsLimit_Id :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) coefficientId := by
  obtain ⟨_, _, h⟩ := remainders_exist
  exact isOrderNinePartsLimit_Id_of_remainders h

/-- Group I(d) has no other coefficient. -/
theorem coefficient_Id_iff {A : ℝ} :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) A ↔ A = coefficientId := by
  obtain ⟨_, _, h⟩ := remainders_exist
  exact coefficient_Id_iff_of_remainders h

/-- **The integral over all variables converges absolutely**: the parameter `y` of the outer loop
and the parameters `t` of the two inner photons. -/
theorem density_integrable : IntegrableOn
    (fun p : ℝ × (ℝ × ℝ) => (1 - p.1) * copyDensity 1 p.2 (photonVar p.1))
      (Ioo 0 1 ×ˢ quadrant) := by
  obtain ⟨_, _, h⟩ := remainders_exist
  exact density_integrable_of_remainders h

/-- **The coefficient as an explicit integral** over the parameter `y` of the outer loop and the
parameters `t` of the two inner photons, of the density `copyDensity 1` at the momentum squared
`y ^ 2 / (1 - y)`. It converges absolutely, by `density_integrable`. -/
theorem coefficientId_eq_integral : coefficientId =
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ quadrant, (1 - p.1) * copyDensity 1 p.2 (photonVar p.1) := by
  obtain ⟨_, _, h⟩ := remainders_exist
  exact coefficientId_eq_integral_of_remainders h

end QED.FourLoop.QuenchedLoop

end
