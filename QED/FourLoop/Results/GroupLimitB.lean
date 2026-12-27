/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.FourLoop.Groups.LimitsB
public import QED.FourLoop.Groups.ShareBridgeB
public import QED.FourLoop.Shares.PortionB
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.SetTwoResidual

/-!
# The four-loop group II(b)

The six two-loop vertices without closed loop, with one second-order vacuum polarization on each of
the two photons. `isOrderNineShareLimit_IIb` is the statement for this group in the form of those
for II(a) and II(c), with the counterterm share at level `1`; `coefficient_IIb_iff` says that no
other number satisfies it.

The coefficient is `QED.ChainPilot.Twin.result`, a double integral over `u, v` in `(0, 1)`. It has
the spectral densities of the two vacuum polarizations at the squared masses `4/u⁴` and `4/v⁴`, and
a two-loop kernel that is defined as a limit in the photon cutoffs, whose convergence is proved.
No decimal value is proved here.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.KS (VertexValue Physical)
open QED.ChainPilot.Marked.Coil.Panel (Solitary.portion Solitary.contribution)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.FourLoop

variable {Sel : Selection} {Share : Params → Ct → ℝ × ℝ × ℝ → Prop} {A B : ℝ} {k : ℕ}

/-- **A set of graphs with a counterterm share has at most one coefficient**, for every level and
every condition `Share` on the share. -/
theorem IsOrderNineShareLimitAt.unique (h : IsOrderNineShareLimitAt k Sel Share A)
    (h' : IsOrderNineShareLimitAt k Sel Share B) : A = B := by
  classical
  let pick (P : Params) (D : Ct) : ℝ × ℝ × ℝ := if h : ∃ s, Share P D s then h.choose else 0
  have value {A : ℝ} (h : IsOrderNineShareLimitAt k Sel Share A) : VertexValue (fun P D =>
      shapeAmplitude Sel P (D.withLevel k (fun _ => pick P D) (D.d₃ k))) unit A := by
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

/-- From an amplitude `Y` with a known value to the statement with a share at level `k`: at
admissible regulators and renormalized counterterms, `Share` has exactly one solution `f P`, and the
graphs `Sel` at this share are `Y` for `ε > 0`. -/
theorem isOrderNineShareLimitAt_of_value {Y : Amplitude} {f : Params → ℝ × ℝ × ℝ}
    (hs : ∀ P D, Physical P → lower P D → ∀ s, Share P D s ↔ s = f P)
    (hY : ∀ P D, Physical P → lower P D → ∀ p' p ε, 0 < ε →
      shapeAmplitude Sel P (D.withLevel k (fun _ => f P) (D.d₃ k)) p' p ε = Y P D p' p ε)
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue Y P A) :
    IsOrderNineShareLimitAt k Sel Share A := by
  have hlim (X : Params) (D : Ct) (hX : Physical X) (hD : lower X D) (p' p : Momentum)
      (W : OrderNine.Vertex) :
      Approaches (shapeAmplitude Sel X (D.withLevel k (fun _ => f X) (D.d₃ k)) p' p) W ↔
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

/-- **Group II(b): one second-order vacuum polarization on each photon of the two-loop vertex.** The
graphs are 6 diagrams with nine `gauge` vertices, 54 with the photon counterterm graphs
(`card_IIb`), and the 15 graphs with one level-`1` electron counterterm in the one-loop vertex with
one second-order vacuum polarization or its counterterm on the photon (`card_levelOneVPInsertion`).
The level-`1` electron counterterms are the triple `s` that satisfies the on-shell conditions for
mass, residue and charge when only the two-loop self-energy and vertex graphs with a vacuum
polarization on the photon are taken into account. It is the share of the three-loop set (c)
(`QED.ThreeLoop.IsVPShareOnShell`), exists and is unique. The graphs of the
group itself have no electron counterterm (`IsSetIIb.counterterm`), so the replacement changes only
the 15 insertions. A statement for group III has to use the remaining part of the level-`1`
electron counterterms, without `s`. -/
theorem isOrderNineShareLimit_IIb :
    IsOrderNineShareLimitAt 1 (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g)
      (fun P D s => ThreeLoop.IsVPShareOnShell P (electronFlavors P) D s)
      ChainPilot.Twin.result := by
  refine isOrderNineShareLimitAt_of_value (Y := Solitary.contribution Single.scheme)
    (f := fun P => Shares.triple (Solitary.portion P))
    (fun P D hp hd s => Shares.isVPShareOnShell_iff_portion hp hd s)
    (fun P D hp hd p' p ε hε => ?_) fun _ he hm =>
      (SetTwo.vertex_b Single.sends.2.1 he hm).mpr rfl
  rw [Solitary.contribution, charge_pair, raw_IIb]
  exact family_isSetIIb_or_levelOne hp.toRegulated hd (Shares.triple (Solitary.portion P)) p' p hε

/-- The coefficient of group II(b) is the only number for which the statement holds. -/
theorem coefficient_IIb_iff {A : ℝ} :
    IsOrderNineShareLimitAt 1 (fun C g => IsSetIIb C g ∨ IsLevelOneVPInsertion C g)
      (fun P D s => ThreeLoop.IsVPShareOnShell P (electronFlavors P) D s) A ↔
        A = ChainPilot.Twin.result :=
  ⟨fun h => h.unique isOrderNineShareLimit_IIb, fun h => h ▸ isOrderNineShareLimit_IIb⟩

end QED.FourLoop

end
