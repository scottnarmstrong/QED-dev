/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.PartsLimit
public import QED.FourLoop.Groups.ShareBridgeC
public import QED.FourLoop.Shares.PhotonShare
public import QED.FourLoop.Results.GroupLimitB

/-!
# The four-loop group I(c): the statement and its reduction to one amplitude

The statement for a set of graphs with an electron and a photon counterterm share has at most one
coefficient (`IsOrderNinePhotonShareLimit.unique`). For group I(c) with its six insertions the share
exists and is unique, and the statement follows if the amplitude `dressedVertex`, the group plus its
insertions at this share, has the vertex value `A` for every charge and mass
(`isOrderNinePhotonShareLimit_Ic_of_value`). This file does not prove that such an `A` exists.

An amplitude has the vertex value `A` (`ChainPilot.KS.VertexValue`) if its limit `ε → 0+` exists,
has form factors, and `256 π⁸ F₂ / e⁸` is close to `A`, for all counterterms renormalized through
order `e⁴`, when the regulators are removed in the order of `IsOrderNinePhotonShareLimit` and the
momentum transfer is small. Regulators are admissible (`ChainPilot.KS.Physical`) if `e ≠ 0`, the
masses `m`, `mγ`, `Λ` are positive, `M₁` and `M₂` are larger than `m`, the Pauli–Villars conditions
on `c₁`, `c₂` hold, and the photon mass satisfies `mγ < Λ` and `mγ < 2 m`.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (VertexValue Physical)

namespace QED.FourLoop

variable {Sel : Selection} {Share : Params → Ct → (ℝ × ℝ × ℝ) × ℝ → Prop} {A B : ℝ}

/-- **A set of graphs with an electron and a photon counterterm share has at most one
coefficient**, for every condition `Share` on the share. -/
theorem IsOrderNinePhotonShareLimit.unique (h : IsOrderNinePhotonShareLimit Sel Share A)
    (h' : IsOrderNinePhotonShareLimit Sel Share B) : A = B := by
  classical
  let pick (P : Params) (D : Ct) : (ℝ × ℝ × ℝ) × ℝ :=
    if h : ∃ s, Share P D s then h.choose else 0
  have value {A : ℝ} (h : IsOrderNinePhotonShareLimit Sel Share A) : VertexValue (fun P D =>
      shapeAmplitude Sel P (withPhotonShare D (pick P D))) unit A := by
    intro η hη
    obtain ⟨RM, h⟩ := h unit one_ne_zero one_pos η hη
    refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' => ?_⟩
    obtain ⟨hD, h⟩ := h mγ Λ hγ hΛ hγ' hΛ' _ rfl
    refine ⟨hD, fun D hl => ?_⟩
    obtain ⟨hs, h⟩ := h D hl
    obtain ⟨Q, hQ, h⟩ := h _ hs.choose_spec
    refine ⟨Q, hQ, fun p' p hp => ?_⟩
    have := h p' p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    dsimp only [pick]
    rw [dite_eq_left hs]
    exact this
  exact (value h).unique one_pos (value h')

/-- From an amplitude `Y` with a known value to the statement with an electron and a photon share:
at admissible regulators and renormalized counterterms, `Share` has exactly one solution `f P D`,
and the graphs `Sel` at this share are `Y` for `ε > 0`. -/
theorem isOrderNinePhotonShareLimit_of_value {Y : Amplitude} {f : Params → Ct → (ℝ × ℝ × ℝ) × ℝ}
    (hs : ∀ P D, Physical P → lower P D → ∀ s, Share P D s ↔ s = f P D)
    (hY : ∀ P D, Physical P → lower P D → ∀ p' p ε, 0 < ε →
      shapeAmplitude Sel P (withPhotonShare D (f P D)) p' p ε = Y P D p' p ε)
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue Y P A) :
    IsOrderNinePhotonShareLimit Sel Share A := by
  have hlim (X : Params) (D : Ct) (hX : Physical X) (hD : lower X D) (p' p : Momentum)
      (W : OrderNine.Vertex) :
      Approaches (shapeAmplitude Sel X (withPhotonShare D (f X D)) p' p) W ↔
        Approaches (Y X D p' p) W :=
    forall_congr' fun μ => forall_congr' fun i => forall_congr' fun j =>
      tendsto_congr' (eventually_nhdsWithin_of_forall fun ε hε =>
        congrFun (congrFun (congrFun (hY X D hX hD p' p ε hε) μ) i) j)
  intro P he hm η hη
  obtain ⟨RM, h⟩ := Cutoffs.zip (ChainPilot.KS.physical he hm) (h P he hm η hη)
    fun _ _ _ a b => And.intro a.1 b
  refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' X hX => ?_⟩
  subst hX
  obtain ⟨hp, hD, h⟩ := h mγ Λ hγ hΛ hγ' hΛ'
  refine ⟨hD, fun D hl => ⟨⟨_, (hs _ D hp hl _).mpr rfl⟩, fun s hS => ?_⟩⟩
  obtain rfl := (hs _ D hp hl s).mp hS
  obtain ⟨Q, hQ, h⟩ := h D hl
  refine ⟨Q, hQ, fun p' p a b c d e k => ?_⟩
  obtain ⟨⟨V, hV⟩, ht⟩ := h p' p ⟨a, b, c, d, e, k⟩
  exact ⟨⟨V, (hlim _ D hp hl p' p V).mpr hV⟩, fun W hW => ht W ((hlim _ D hp hl p' p W).mp hW)⟩

open scoped Classical in
/-- The counterterm share of the dressed vacuum polarization, and `0` if there is none. -/
noncomputable def dressedShare (P : Params) (D : Ct) : (ℝ × ℝ × ℝ) × ℝ :=
  if h : ∃ σ, IsDressedVPShareOnShell P (electronFlavors P) D σ then h.choose else 0

/-- At admissible regulators and for counterterms renormalized through order `e⁴`, the share exists,
is unique, and is `dressedShare`. -/
theorem isDressedVPShareOnShell_iff {P : Params} {D : Ct} (hp : Physical P) (hd : lower P D)
    (σ : (ℝ × ℝ × ℝ) × ℝ) :
    IsDressedVPShareOnShell P (electronFlavors P) D σ ↔ σ = dressedShare P D := by
  obtain ⟨w, hw⟩ := Shares.existsUnique_isDressedVPShareOnShell hp hd
  have h : ∃ σ, IsDressedVPShareOnShell P (electronFlavors P) D σ := ⟨_, (hw _).mpr rfl⟩
  have hs : dressedShare P D = _ := (dite_eq_left h).trans ((hw _).mp h.choose_spec)
  rw [hs]
  exact hw σ

/-- **Group I(c) with its counterterms**: the nine graphs of the group, and the six insertions with
the level-`1` electron counterterms and the level-`2` photon counterterm of `dressedShare`. -/
noncomputable def dressedVertex : Amplitude := fun P D =>
  shapeAmplitude (fun C g => IsSetIc C g) P D +
    shapeAmplitude (fun C g => IsDressedLoopInsertion C g) P (withPhotonShare D (dressedShare P D))

/-- **Reduction for group I(c).** If the amplitude `dressedVertex` has the vertex value `A` for
every nonzero charge and positive mass, then group I(c) with its six insertions, at the share given
by the on-shell conditions of the dressed vacuum polarization, contributes `A` to the coefficient
of `(α/π)⁴`. -/
theorem isOrderNinePhotonShareLimit_Ic_of_value
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue dressedVertex P A) :
    IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D σ => IsDressedVPShareOnShell P (electronFlavors P) D σ) A :=
  isOrderNinePhotonShareLimit_of_value (f := dressedShare)
    (fun _ _ hp hd σ => isDressedVPShareOnShell_iff hp hd σ)
    (fun P D _ _ p' p ε _ => family_isSetIc_or_insertion P D (dressedShare P D) p' p ε) h

/-- **Reduction for group I(c), in the general form.** There is one part: the nine graphs of the
group and the six insertions. The relation `Data P D E` is that `E` is `D` with the share of the
dressed vacuum polarization: `E = withPhotonShare D σ` for some `σ` with
`IsDressedVPShareOnShell`. -/
theorem isOrderNinePartsLimit_Ic_of_value
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue dressedVertex P A) :
    IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D E => ∃ σ, IsDressedVPShareOnShell P (electronFlavors P) D σ ∧
        E = fun _ => withPhotonShare D σ) A :=
  IsOrderNinePartsLimit.iff_photonShareLimit.mpr (isOrderNinePhotonShareLimit_Ic_of_value h)

end QED.FourLoop

end
