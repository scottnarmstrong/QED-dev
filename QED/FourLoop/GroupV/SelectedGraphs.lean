/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetOneFamily
import QED.FourLoop.GroupV.Link.SetOne
import QED.FourLoop.GroupV.Link.SetThree
import QED.FourLoop.GroupV.Link.SidesFamily
import QED.FourLoop.GroupV.RemainderConditions
import QED.FourLoop.GroupV.SetsExist
import QED.LeptonProof.HMAssemblyAux
import QED.TotalProof.SplitPartition

/-!
# Parts of group V

`IsSelectedCoefficient` says what it means for a selection of graphs to have a coefficient with the
counterterms of the whole group. We prove the following results.

* if a selection and a part of it have the coefficients `A` and `B`, the remaining graphs have the
  coefficient `A - B` (`IsSelectedCoefficient.sub`);
* for the sets 1 and 3 the statement in diagrams is equivalent to the statement for the regulated
  integral (`isSetOneFamilyCoefficient_iff_integral`, `isSetThreeFamilyCoefficient_iff_integral`),
  and the graphs of set 3 have the same coefficient with the counterterms of the whole group
  (`isSelectedCoefficient_setThree_iff`).
-/

public section

open QED.WickModel QED.OrderNine Filter Topology
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.GroupV

/-! ### The remaining graphs -/

/-- The vertex of a selection is the vertex of a part and the vertex of the remaining graphs. -/
private theorem familyVertex_eq_add {Sel Part : Selection}
    (hpart : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Part C g → Sel C g) (P : Params) (X : Ct) (p' p : Momentum) (μ : Fin 4) :
    Graded.familyVertex P (electronFlavors P) X (fun C g => IsOnePI C ∧ Sel C g) 9 p' p μ =
      Graded.familyVertex P (electronFlavors P) X (fun C g => IsOnePI C ∧ Part C g) 9 p' p μ +
      Graded.familyVertex P (electronFlavors P) X
        (fun C g => IsOnePI C ∧ Sel C g ∧ ¬ Part C g) 9 p' p μ := by
  refine TotalProof.familyVertex_add_of_partition P _ X _ _ _ 9 (fun C g _ => ?_) p' p μ
  have := hpart C g
  tauto

/-- **The graphs that remain.** If the graphs in `Sel` contribute `A`, and a part of them
contributes `B`, then the remaining graphs contribute `A - B`. All graphs are read with the
counterterms of group V. -/
theorem IsSelectedCoefficient.sub {Sel Part : Selection}
    (hpart : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Part C g → Sel C g) {A B : ℝ} (hA : IsSelectedCoefficient Sel A)
    (hB : IsSelectedCoefficient Part B) :
    IsSelectedCoefficient (fun C g => Sel C g ∧ ¬ Part C g) (A - B) := by
  intro P he hm η hη
  refine (hA P he hm _ (half_pos hη)).zip (hB P he hm _ (half_pos hη)) fun X _ _ h h' => ?_
  refine ⟨h.1, fun D hD => ⟨(h.2 D hD).1, fun x hx => ?_⟩⟩
  obtain ⟨Q, hQ, hq⟩ := (h.2 D hD).2 x hx
  obtain ⟨R, hR, hr⟩ := (h'.2 D hD).2 x hx
  refine ⟨min Q R, lt_min hQ hR, fun p' p ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ?_⟩
  obtain ⟨⟨V, hV⟩, hF⟩ := hq p' p ⟨h₁, h₂, h₃, h₄, h₅, h₆.trans_le (min_le_left _ _)⟩
  obtain ⟨⟨W, hW⟩, hG⟩ := hr p' p ⟨h₁, h₂, h₃, h₄, h₅, h₆.trans_le (min_le_right _ _)⟩
  obtain ⟨⟨F, hF₁⟩, hF₂⟩ := hF V hV
  obtain ⟨⟨G, hG₁⟩, hG₂⟩ := hG W hW
  have hlim : IsSelectedVertexLimit (fun C g => Sel C g ∧ ¬ Part C g) X (x.remainder D) p' p
      (V + (-1 : ℂ) • W) := fun μ i j => by
    refine ((hV μ i j).add ((hW μ i j).const_mul (-1 : ℂ))).congr fun ε => ?_
    have h := congrFun (congrFun
      (familyVertex_eq_add hpart {X with ε} (x.remainder D) p' p μ) i) j
    rw [Matrix.add_apply] at h
    have key (a b c : ℂ) (e : a = b + c) : a + -1 * b = c := by rw [e]; ring
    exact key _ _ _ h
  refine ⟨⟨_, hlim⟩, fun U hU => ?_⟩
  obtain rfl : U = V + (-1 : ℂ) • W :=
    funext fun μ => Matrix.ext fun i j => tendsto_nhds_unique (hU μ i j) (hlim μ i j)
  refine ⟨⟨_, Lepton.Proof.HM.isFormFactorPair_add hF₁
    (Lepton.Proof.HM.isFormFactorPair_smul (-1) hG₁)⟩, fun E hE => ?_⟩
  have hsum : OneLoop.IsFormFactorPair X.e X.m p' p V (E + G) := by
    have h := Lepton.Proof.HM.isFormFactorPair_add hE hG₁
    rwa [neg_one_smul, add_assoc, neg_add_cancel, add_zero] at h
  have hobs : observable X E - ((A - B : ℝ) : ℂ) =
      (observable X (E + G) - A) - (observable X G - B) := by
    simp only [observable, Prod.snd_add]
    push_cast
    ring
  change ‖observable X E - ((A - B : ℝ) : ℂ)‖ < η
  rw [hobs]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hF₂ _ hsum) (hG₂ _ hG₁)).trans_eq (add_halves η))

/-! ### The sets 1 and 3 -/

/-- **For set 1 the statement in diagrams is the statement for the regulated integral.** -/
theorem isSetOneFamilyCoefficient_iff_integral (A : ℝ) :
    IsSetOneFamilyCoefficient A ↔ IsGroupVSetCoefficient 0 A := by
  refine ⟨fun h => ?_, isSetOneFamilyCoefficient_of_link Link.isSetOneLink⟩
  obtain ⟨B, hB⟩ := exists_isGroupVSetCoefficient 0
  exact h.unique (isSetOneFamilyCoefficient_of_link Link.isSetOneLink hB) ▸ hB

/-- **For set 3 the statement in diagrams is the statement for the regulated integral.** -/
theorem isSetThreeFamilyCoefficient_iff_integral (A : ℝ) :
    IsSetThreeFamilyCoefficient A ↔ IsGroupVSetCoefficient 2 A := by
  refine ⟨fun h => ?_, isSetThreeFamilyCoefficient_of_link Link.isSetThreeLink⟩
  obtain ⟨B, hB⟩ := exists_isGroupVSetCoefficient 2
  exact h.unique (isSetThreeFamilyCoefficient_of_link Link.isSetThreeLink hB) ▸ hB

/-- **The graphs of set 3 with the counterterms of the whole group** have the same coefficient as
with the counterterms of `IsSetThreeData`. -/
theorem isSelectedCoefficient_setThree_iff (A : ℝ) :
    IsSelectedCoefficient (fun C g => IsSides 1 1 2 C g) A ↔ IsSetThreeFamilyCoefficient A := by
  have hvalue : HasSelectedValue (fun C g => IsSides 1 1 2 C g) fun P =>
      regulatedValue Reference.values 2 P.m (P.mγ, P.Λ) := fun P D x hP hD hx r hr =>
    Link.isCloseTo_regulatedValue (s := 2) rfl hP
      (Link.isOnShellTwo_of_isOpenLineOnShell (isOpenLineOnShell_remainder hP hD hx)) hr
  rw [isSetThreeFamilyCoefficient_iff_integral]
  refine ⟨fun h => ?_, hvalue.isSelectedCoefficient⟩
  obtain ⟨B, hB⟩ := exists_isGroupVSetCoefficient 2
  exact h.unique (hvalue.isSelectedCoefficient hB) ▸ hB

end QED.FourLoop.GroupV
