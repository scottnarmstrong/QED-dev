/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetLimit
public import QED.FourLoop.Results.GroupLimitThree
public import QED.ChainProof.SetEEnumLine

/-!
# Set 3 of group V as a family of graphs

Set 3 has 40 of the 518 graphs of group V: one photon crosses the external vertex, one photon lies
on one side of it and two on the other, in either order. With the graphs that contain counterterms
on the two sides there are 208 graphs. A graph with a counterterm at the external vertex is not
among them. The numbers 40 and 208 = 40 + 168 are not theorems here: they were found by evaluation
of `IsSides 1 1 2` on the catalogue `OpenCatalogue.entries 9 N` of the open-line graphs, which
gives 2, 6, 22, 34, 60, 44, 40 graphs with 3, 4, 5, 6, 7, 8, 9 vertices. No proof uses them.

**`IsSetThreeFamilyCoefficient A` is the statement that set 3 contributes `A` to the coefficient of
`(α/π)⁴`. No theorem in this file proves it for any `A`.** It has the form of the statements for the
groups I to IV: a family of contractions (`IsSides`), counterterms given by on-shell conditions
(`IsSetThreeData`), and the limit `IsOrderNinePartsLimit`. Proved here are:

* there is at most one such `A` (`IsSetThreeFamilyCoefficient.unique`);
* the counterterms in the statement exist (`exists_isSetThreeData`);
* the statement follows from two others (`isSetThreeFamilyCoefficient_of_link`):
  `IsGroupVSetCoefficient 2 A`, the limit of an integral over four photon parameters, and
  `IsSetThreeLink`, that at fixed regulators this integral is the value of the 208 graphs. Both are
  hypotheses there.
-/

@[expose] public section

open QED.WickModel QED.OrderNine Filter Topology
open QED.ChainProof.SetEEnum
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.GroupV

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-! ### The graphs -/

/-- The position of a vertex on the open electron line, counted from the outgoing end. -/
def linePosition (C : Contraction 1 1 κ) (t : Fin N) : ℕ := (seLine C).idxOf t

/-- The order in `e` of the vertices whose position satisfies `S`. A counterterm of level `k` counts
with its full order. -/
def orderOn (C : Contraction 1 1 κ) (g : Graded.Grading κ) (S : ℕ → Prop) [DecidablePred S] : ℕ :=
  ∑ t : Fin N, if S (linePosition C t) then
    (κ t).order + (if h : κ t ≠ .gauge then 2 * g ⟨t, h⟩ else 0) else 0

/-- The number of photons with one end on each side of the vertex `t`. -/
def crossingCount (C : Contraction 1 1 κ) (t : Fin N) : ℕ :=
  (Finset.univ.filter fun s : Wick.PhotonSlot κ => linePosition C s.1 < linePosition C t ∧
    Sum.elim (fun _ => false) (fun s' => decide (linePosition C t < linePosition C s'.1))
      (C.1.2 (.inr s)) = true).card

/-- **The graphs with `z` photons across the external vertex, and `a` and `b` photons on its two
sides**, in either order. There is an open electron line only, and the external photon ends at an
ordinary vertex. A counterterm of level `k` replaces a subgraph with `k + 1` photons and counts for
that many photons on its side: with the `z` ends of the crossing photons the orders in `e` on the
two sides are `2 * a + z` and `2 * b + z`. -/
def IsSides (z a b : ℕ) (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ThreeLoop.IsOpenLineOnly C ∧
  ∃ x : Wick.PhotonSlot κ, C.1.2 (.inl 0) = .inr x ∧ κ x.1 = .gauge ∧ crossingCount C x.1 = z ∧
    ((orderOn C g (· < linePosition C x.1) = 2 * a + z ∧
        orderOn C g (linePosition C x.1 < ·) = 2 * b + z) ∨
     (orderOn C g (· < linePosition C x.1) = 2 * b + z ∧
        orderOn C g (linePosition C x.1 < ·) = 2 * a + z))

/-! ### The statement -/

/-- **The counterterms of set 3**: those of `D`, with the share `s` of a second-order vacuum
polarization subtracted from the electron counterterms of level `1`. In the graphs with one such
counterterm the share belongs to group III: there it renormalizes a self-energy or vertex subgraph
with a vacuum polarization on its photon line. This is the rule of the three-loop graphs without
closed loops. The graphs of set 3 contain counterterms of the levels `0` and `1` only, so no share
of level `2` occurs. -/
def IsSetThreeData (P : Params) (D : Ct) (E : Unit → Ct) : Prop :=
  ∃ s, ThreeLoop.IsVPShareOnShell P (electronFlavors P) D s ∧
    E = fun _ => ThreeLoop.noLoopRemainder D s

/-- **The statement for set 3 of group V**: its 40 graphs, with their counterterm graphs at the
counterterms `IsSetThreeData`, contribute `A` to the coefficient of `(α/π)⁴` of the electron
`g/2 - 1` in the theory with electrons only. The order of the limits is that of
`IsOrderNinePartsLimit`. -/
def IsSetThreeFamilyCoefficient (A : ℝ) : Prop :=
  IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSides 1 1 2 C g) IsSetThreeData A

/-- **Set 3 has at most one coefficient.** -/
theorem IsSetThreeFamilyCoefficient.unique {A B : ℝ} (h : IsSetThreeFamilyCoefficient A)
    (h' : IsSetThreeFamilyCoefficient B) : A = B :=
  IsOrderNinePartsLimit.unique h h'

/-- **The counterterms of set 3 exist**, at admissible regulators and for counterterms renormalized
on shell through order `e⁴`. -/
theorem exists_isSetThreeData {P : Params} {D : Ct} (hp : Physical P) (hd : lower P D) :
    ∃ E, IsSetThreeData P D E := by
  obtain ⟨τ, hτ⟩ := (Shares.existsUnique_isDressedLineShareOnShell hp hd).exists
  exact ⟨_, τ.1, hτ.1, rfl⟩

/-! ### Reduction to the integral over the photon parameters -/

/-- **The statement that the integral over the four photon parameters is the value of set 3**, at
fixed regulators: near zero momentum transfer the anomalous magnetic moment of the 208 graphs, in
units of `(α/π)⁴`, is as close as desired to the regulated integral of the density. This is a
definition; no theorem in this file proves it. -/
def IsSetThreeLink : Prop := ∀ P D s, Physical P → lower P D →
  ThreeLoop.IsVPShareOnShell P (electronFlavors P) D s → ∀ r : ℝ, 0 < r →
    ∃ Q > 0, ∀ p' p, OrderNine.shell P.m Q p' p →
      (∃ V, IsPartsVertexLimit P (fun _ : Unit => ThreeLoop.noLoopRemainder D s)
        (fun (_ : Unit) {_ _} C g => IsSides 1 1 2 C g) p' p V) ∧
      ∀ V, IsPartsVertexLimit P (fun _ : Unit => ThreeLoop.noLoopRemainder D s)
        (fun (_ : Unit) {_ _} C g => IsSides 1 1 2 C g) p' p V →
        test P p' p V fun z => ‖z - regulatedValue Reference.values 2 P.m (P.mγ, P.Λ)‖ < r

/-- **Reduction for set 3.** If the regulated integral is the value of the graphs of set 3 at fixed
regulators, and if it converges to `A`, then set 3 contributes `A`. -/
theorem isSetThreeFamilyCoefficient_of_link (hL : IsSetThreeLink) {A : ℝ}
    (hA : IsGroupVSetCoefficient 2 A) : IsSetThreeFamilyCoefficient A := by
  intro P he hm η hη
  have hhalf := half_pos hη
  have hlim := cutoffs_of_eventually P (Metric.tendsto_nhds.mp (hA P.m hm).2 _ hhalf)
  obtain ⟨RM, h⟩ := Cutoffs.zip (ChainPilot.KS.physical he hm) hlim
    (K := fun X => X.e = P.e ∧ X.m = P.m ∧ (Physical X ∧ ∃ D, lower X D) ∧
      dist (regulatedValue Reference.values 2 P.m (X.mγ, X.Λ)) (A : ℂ) < η / 2)
    fun X a b c d => ⟨a, b, ⟨c.1, c.1.toRegulated.lower_exists⟩, d⟩
  refine ⟨RM, fun M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨δ, hδ, R, fun mγ Λ hγ hΛ hγ' hΛ' X hX => ?_⟩
  subst hX
  obtain ⟨-, -, ⟨hp, hD⟩, hc⟩ := h mγ Λ hγ hΛ hγ' hΛ'
  refine ⟨hD, fun D hl => ⟨exists_isSetThreeData hp hl, ?_⟩⟩
  rintro E ⟨s, hs, rfl⟩
  obtain ⟨Q, hQ, ht⟩ := hL _ D s hp hl hs _ hhalf
  refine ⟨Q, hQ, fun p' p k₁ k₂ k₃ k₄ k₅ k₆ => ?_⟩
  obtain ⟨hV, hT⟩ := ht p' p ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩
  refine ⟨hV, fun W hW => ⟨(hT W hW).1, fun F hF => ?_⟩⟩
  have hclose : dist (256 * (Real.pi : ℂ) ^ 8 * F.2 / (P.e : ℂ) ^ 8)
      (regulatedValue Reference.values 2 P.m (mγ, Λ)) < η / 2 := by
    rw [dist_eq_norm]
    exact (hT W hW).2 F hF
  have hsum := (dist_triangle _ _ _).trans_lt ((add_lt_add hclose hc).trans_eq (add_halves η))
  rw [dist_eq_norm] at hsum
  exact hsum

end QED.FourLoop.GroupV

end
