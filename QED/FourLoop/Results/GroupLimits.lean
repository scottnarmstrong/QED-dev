/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Amplitude
public import QED.FourLoop.Groups.Limits

/-!
# The statement forms for groups, and the uniqueness of the coefficient

`IsOrderNineLimit` and `IsOrderNineShareLimit` are compared with the predicate `KS.VertexValue` of
the earlier proofs, which has the same conditions with the regulator thresholds bundled. This gives
the uniqueness: a set of graphs has at most one coefficient, for any choice of `Sel` and `Share`.
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (VertexValue Physical)

namespace QED.FourLoop

variable {Sel : Selection} {Share : Params → Ct → ℝ × ℝ × ℝ → Prop} {A B : ℝ}

theorem isOrderNineLimit_iff : IsOrderNineLimit Sel A ↔
    ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue (shapeAmplitude Sel) P A := by
  constructor
  · intro h P he hm η hη
    obtain ⟨RM, h⟩ := h P he hm η hη
    refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' => ?_⟩
    obtain ⟨hD, h⟩ := h mγ Λ hγ hΛ hγ' hΛ' _ rfl
    refine ⟨hD, fun D hl => ?_⟩
    obtain ⟨Q, hQ, h⟩ := h D hl
    exact ⟨Q, hQ, fun p' p hs => h p' p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2⟩
  · intro h P he hm η hη
    obtain ⟨RM, h⟩ := h P he hm η hη
    refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
    obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' X hX => ?_⟩
    subst hX
    obtain ⟨hD, h⟩ := h mγ Λ hγ hΛ hγ' hΛ'
    refine ⟨hD, fun D hl => ?_⟩
    obtain ⟨Q, hQ, h⟩ := h D hl
    exact ⟨Q, hQ, fun p' p a b c d e f => h p' p ⟨a, b, c, d, e, f⟩⟩

/-- **A set of graphs has at most one coefficient.** -/
theorem IsOrderNineLimit.unique (h : IsOrderNineLimit Sel A) (k : IsOrderNineLimit Sel B) :
    A = B :=
  (isOrderNineLimit_iff.mp h unit one_ne_zero one_pos).unique one_pos
    (isOrderNineLimit_iff.mp k unit one_ne_zero one_pos)

/-- **A set of graphs with a counterterm share has at most one coefficient**, for every condition
`Share` on the share. -/
theorem IsOrderNineShareLimit.unique (h : IsOrderNineShareLimit Sel Share A)
    (k : IsOrderNineShareLimit Sel Share B) : A = B := by
  classical
  let pick (P : Params) (D : Ct) : ℝ × ℝ × ℝ := if h : ∃ s, Share P D s then h.choose else 0
  have value {A : ℝ} (h : IsOrderNineShareLimit Sel Share A) : VertexValue (fun P D =>
      shapeAmplitude Sel P (D.withLevel 2 (fun _ => pick P D) (D.d₃ 2))) unit A := by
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
  exact (value h).unique one_pos (value k)

/-- From an amplitude `Y` with a known value to the statement with a share: `Share` has exactly one
solution `f P`, and the graphs `Sel` at this share are `Y` for `ε > 0`. -/
theorem isOrderNineShareLimit_of_value {Y : Amplitude} {f : Params → ℝ × ℝ × ℝ}
    (hs : ∀ P D, Physical P → lower P D → ∀ s, Share P D s ↔ s = f P)
    (hY : ∀ P D p' p ε, 0 < ε →
      shapeAmplitude Sel P (D.withLevel 2 (fun _ => f P) (D.d₃ 2)) p' p ε = Y P D p' p ε)
    (h : ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue Y P A) :
    IsOrderNineShareLimit Sel Share A := by
  have hlim (X : Params) (D : Ct) (p' p : Momentum) (W : OrderNine.Vertex) :
      Approaches (shapeAmplitude Sel X (D.withLevel 2 (fun _ => f X) (D.d₃ 2)) p' p) W ↔
        Approaches (Y X D p' p) W :=
    forall_congr' fun μ => forall_congr' fun i => forall_congr' fun j =>
      tendsto_congr' (eventually_nhdsWithin_of_forall fun ε hε =>
        congrFun (congrFun (congrFun (hY X D p' p ε hε) μ) i) j)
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
  exact ⟨⟨V, (hlim _ D p' p V).mpr hV⟩, fun W hW => ht W ((hlim _ D p' p W).mp hW)⟩

end QED.FourLoop

end
