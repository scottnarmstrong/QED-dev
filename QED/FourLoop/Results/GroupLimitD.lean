/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LabelsD
public import QED.FourLoop.Results.GroupLimitC
public import QED.FourLoop.Shares.QuenchedShare

/-!
# The four-loop group I(d): the statement and its reduction to one amplitude

Group I(d) consists of all its graphs `IsSetId`, with and without counterterms. They are evaluated
with the level-`1` electron counterterms that remain after the share in group I(c), and with a
level-`2` photon counterterm that is fixed by the on-shell condition of the vacuum polarization with
a single closed loop. Both are given by `IsQuenchedVPShareOnShell`, which has exactly one solution
`quenchedShare`. If the counterterms `D` are renormalized through order `e⁶`, the photon counterterm
is also what the share of group I(c) leaves of the one of `D`. The group statement assumes less:
there `D` is renormalized through order `e⁴`.

* `dressedVertex_add_quenchedVertex`: for counterterms `D` renormalized through order `e⁶`, groups
  I(c) and I(d) with their shares add up to all graphs of the two groups at `D`.
* `isOrderNinePartsLimit_Id_of_value`: the group statement follows if the amplitude `quenchedVertex`
  has the vertex value `A` for every charge and mass. This file does not prove that such an `A`
  exists.

Admissible regulators and the vertex value are explained in `QED.FourLoop.Results.GroupLimitC`.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.KS (VertexValue Physical)

namespace QED.FourLoop

variable {A : ℝ}

open scoped Classical in
/-- The counterterm share of the vacuum polarization with a single closed loop, and `0` if there is
none. -/
noncomputable def quenchedShare (P : Params) (D : Ct) : (ℝ × ℝ × ℝ) × ℝ :=
  if h : ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ then h.choose else 0

/-- At admissible regulators and for counterterms renormalized through order `e⁴`, the share exists,
is unique, and is `quenchedShare`. -/
theorem isQuenchedVPShareOnShell_iff {P : Params} {D : Ct} (hp : Physical P) (hd : lower P D)
    (τ : (ℝ × ℝ × ℝ) × ℝ) :
    IsQuenchedVPShareOnShell P (electronFlavors P) D τ ↔ τ = quenchedShare P D := by
  have hu := Shares.existsUnique_isQuenchedVPShareOnShell hp hd
  have he : ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ := hu.exists
  have hs : IsQuenchedVPShareOnShell P (electronFlavors P) D (quenchedShare P D) := by
    rw [quenchedShare, dite_eq_left he]
    exact he.choose_spec
  exact ⟨fun h => hu.unique h hs, fun h => h ▸ hs⟩

/-- **The shares of the groups I(c) and I(d) add up to the counterterms of `D`**, if `D` is
renormalized through order `e⁶`: to its level-`1` electron counterterms and to its level-`2` photon
counterterm. -/
theorem dressedShare_add_quenchedShare {P : Params} {D : Ct} (hp : Physical P) (hD : through P D) :
    dressedShare P D + quenchedShare P D = wholeShare D := by
  have h := (Shares.isQuenchedVPShareOnShell_iff_rest hp hD
    ((isDressedVPShareOnShell_iff hp hD.lower _).mpr rfl) _).mp
    ((isQuenchedVPShareOnShell_iff hp hD.lower _).mpr rfl)
  rw [h, add_sub_cancel]

/-- **Group I(d) with its counterterms**: the 15 diagrams and the 38 counterterm graphs of the
group, with the level-`1` electron counterterms and the level-`2` photon counterterm of
`quenchedShare`. -/
noncomputable def quenchedVertex : Amplitude := fun P D =>
  shapeAmplitude (fun C g => IsSetId C g) P (withPhotonShare D (quenchedShare P D))

/-- **The groups I(c) and I(d) with their shares are all graphs of the two groups at `D`**, for
admissible regulators, `ε > 0`, and counterterms `D` renormalized through order `e⁶`. The six graphs
`IsDressedLoopInsertion` occur in both groups on the left side, each time with a share of the
counterterms, and on the right side once, in `IsSetId`. Graphs that contain a closed loop with an
odd number of photon fields are in neither group and occur on neither side; they cancel among
themselves (`CyclePilot.sum_furry_revOne`). -/
theorem dressedVertex_add_quenchedVertex {P : Params} {D : Ct} (hp : Physical P)
    (hD : through P D) (p' p : Momentum) {ε : ℝ} (hε : 0 < ε) :
    dressedVertex P D p' p ε + quenchedVertex P D p' p ε =
      shapeAmplitude (fun C g => IsSetIc C g ∨ IsSetId C g) P D p' p ε := by
  have h := isSetIc_transfer hp.toRegulated hD.lower (dressedShare P D) p' p hε
  rw [← eq_sub_of_add_eq' (dressedShare_add_quenchedShare hp hD), raw_Id_eq_shape, raw_Ic,
    family_isSetIc_or_insertion] at h
  refine h.trans ?_
  have h₁ : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      ((IsSetIc C g ∨ IsSetId C g) ∧ IsSetIc C g ↔ IsSetIc C g) ∧
        ((IsSetIc C g ∨ IsSetId C g) ∧ ¬ IsSetIc C g ↔ IsSetId C g) := fun C g => by
    have := not_isSetIc_and_isSetId (C := C) (g := g)
    tauto
  rw [shapeAmplitude_split (fun C g => IsSetIc C g ∨ IsSetId C g) (fun C g => IsSetIc C g)]
  simp only [h₁]

/-- **Reduction for group I(d).** If the amplitude `quenchedVertex` has the vertex value `A` for
every nonzero charge and positive mass, then group I(d) contributes `A` to the coefficient of
`(α/π)⁴`. The counterterms are those of `IsQuenchedVPShareOnShell`: the level-`1` electron
counterterms of `D` minus the share of a second-order vacuum polarization, and the level-`2` photon
counterterm from the on-shell condition of the vacuum polarization with a single closed loop. -/
theorem isOrderNinePhotonShareLimit_Id_of_value
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue quenchedVertex P A) :
    IsOrderNinePhotonShareLimit (fun C g => IsSetId C g)
      (fun P D τ => IsQuenchedVPShareOnShell P (electronFlavors P) D τ) A :=
  isOrderNinePhotonShareLimit_of_value (f := quenchedShare)
    (fun _ _ hp hd τ => isQuenchedVPShareOnShell_iff hp hd τ) (fun _ _ _ _ _ _ _ _ => rfl) h

/-- **Reduction for group I(d), in the general form.** There is one part, all graphs of the group.
The relation `Data P D E` is that `E` is `D` with the share of the vacuum polarization with a single
closed loop: `E = withPhotonShare D τ` for some `τ` with `IsQuenchedVPShareOnShell`. The level-`2`
counterterms of `D` are not determined through order `e⁴`, but they do not enter: the photon
counterterm is replaced by the one of the share, and no graph of the group has an electron
counterterm of level `2` (`rowsD_counterterms`). -/
theorem isOrderNinePartsLimit_Id_of_value
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue quenchedVertex P A) :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) A :=
  IsOrderNinePartsLimit.iff_photonShareLimit.mpr (isOrderNinePhotonShareLimit_Id_of_value h)

end QED.FourLoop

end
