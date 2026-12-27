/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsRaised300
public import QED.FourLoop.SetThree.RowsRaised400
public import QED.FourLoop.SetThree.RowsRaised500
public import QED.FourLoop.SetThree.RowsRaised501
public import QED.FourLoop.SetThree.RowsRaised600
public import QED.FourLoop.SetThree.RowsRaised601
public import QED.FourLoop.Groups.LevelOneCount

/-!
# The counterterm insertions of group III are the raised line graphs

The 83 graphs `IsDressedLineInsertion` of order nine are the graphs of `graphThree` with one
counterterm raised by one level, each graph and each counterterm once (`raised_selected`,
`raised_spots`). So their amplitude is the sum of `LineGraph.lifted` (`shapeAmplitude_raised`).
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration
open Complex

namespace QED.FourLoop.Rows

/-- The 83 graphs by the number of vertices. -/
def raisedRows : ∀ N, List (Source.Entry 1 1 9 N)
  | 3 => raised300
  | 4 => raised400
  | 5 => raised500 ++ raised501
  | 6 => raised600 ++ raised601
  | _ => []

theorem raised_distinct : ∀ N, ((raisedRows N).map Source.Entry.key).Nodup
  | 3 => Source.separate (by decide +kernel)
  | 4 => Source.separate (by decide +kernel)
  | 5 => Source.separate (by decide +kernel)
  | 6 => Source.separate (by decide +kernel)
  | 0 | 1 | 2 | _ + 7 => by simp [raisedRows]

/-- The list of the 83 graphs. -/
def raisedList : Orbit.ListAt 1 1 9 where
  rows N := (raisedRows N).map Source.Entry.sample
  valid := by
    rintro n r hr
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨s.irreducible, s.degree, s.grades⟩
  distinct n := by
    rw [List.map_map]
    exact raised_distinct n

theorem levelOne_listed : ∀ n : Fin 10, ∀ r ∈ levelOneRows n.val,
    signature r.rep r.grad ∈ (raisedRows n.val).map Source.Entry.key := by
  decide +kernel

theorem levelTwo_listed (N : ℕ) (r : RepC N) (hr : r ∈ Donor.chosen N) :
    signature r.rep r.grad ∈ (raisedRows N).map Source.Entry.key := by
  match N with
  | 0 => exact absurd hr (by rw [show Donor.chosen 0 = [] from
      List.length_eq_zero_iff.mp (by decide +kernel)]; exact List.not_mem_nil)
  | 1 => rw [Donor.small.1] at hr; exact absurd hr List.not_mem_nil
  | 2 => rw [Donor.small.2] at hr; exact absurd hr List.not_mem_nil
  | 3 =>
    rw [Donor.charges] at hr
    revert r
    decide +kernel
  | 4 =>
    rw [Donor.lines] at hr
    revert r
    decide +kernel
  | n + 5 => rw [Donor.large (by omega)] at hr; exact absurd hr List.not_mem_nil

instance {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ) :
    Decidable (IsDressedLineInsertion C g) := by
  unfold IsDressedLineInsertion
  have : Decidable (ThreeLoop.IsOpenLineOnly C) :=
    decidable_of_iff _ isOpenLineOnly_iff_onOpenLine.symm
  infer_instance

theorem raised_shape : ∀ (N : ℕ), ∀ e ∈ raisedRows N, IsDressedLineInsertion e.rep e.grad
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 0 | 1 | 2 | _ + 7 => by simp [raisedRows]

/-- **The graphs `IsDressedLineInsertion` of order nine are the 83 graphs of the list**, up to the
numbering of the vertices. -/
theorem raised_selected {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 9) :
    (IsOnePI C ∧ IsDressedLineInsertion C g) ↔ raisedList.selected C g := by
  constructor
  · rintro ⟨hi, hc⟩
    have h : signature C g ∈ (raisedRows N).map Source.Entry.key := by
      rcases (isDressedLineInsertion_iff hg hi).mp hc with h | h
      · obtain ⟨r, hr, π, hκ, rfl, rfl⟩ := levelOne_complete hg hi h
        have hs := (levelOneRows_shape hr).1
        rw [signature_relabel]
        exact levelOne_listed ⟨N, size_lt hs⟩ r hr
      · obtain ⟨ho, t, ht, -⟩ := h
        obtain ⟨r, hr, π, hκ, rfl, rfl⟩ := levelTwo_complete hg hi ho ht
        rw [signature_relabel]
        exact levelTwo_listed N r hr
    obtain ⟨e, he, hs⟩ := List.mem_map.mp h
    obtain ⟨π, hκ, hC, hG⟩ := (identifies e.irreducible hi).mp hs
    exact ⟨e.sample, List.mem_map_of_mem he, π, hκ, hC, hG⟩
  · rintro ⟨r, hr, π, hκ, rfl, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ho, ht⟩ := raised_shape N e he
    exact ⟨(isOnePI_relabelK_iff _ _ _).mpr e.irreducible, (isOpenLineOnly_relabel π hκ _).mpr ho,
      (exists_level_relabel π hκ _ fun n => n = 1 ∨ n = 2).mpr ht⟩

/-! ### The amplitude -/

/-- The graphs and counterterms of the list. -/
def raisedSpots : List (Spot graphThree) :=
  spots300 ++ (spots400 ++ ((spots500 ++ spots501) ++ (spots600 ++ spots601)))

/-- A number for each raised counterterm. -/
def liftCode {n : ℕ} {G : Fin n → LineGraph} : Spot G → ℕ
  | .inl x => 1000 * x.1.val + 100 + 10 * x.2.1.val + x.2.2.val
  | .inr y => 1000 * y.1.val + y.2.1.val

/-- Each graph and each of its counterterms occurs once. -/
theorem raised_spots : (raisedSpots.filterMap Sum.getRight?).Nodup ∧
    (raisedSpots.filterMap Sum.getRight?).length = 83 ∧
    raisedSpots = (raisedSpots.filterMap Sum.getRight?).map Sum.inr := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.of_map (fun y => liftCode (.inr y : Spot graphThree)) ?_
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem card_lifts : Fintype.card (LiftOf graphThree) = 83 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_subtype]
  exact graph_count.1.2

/-- **The counterterm insertions of group III at finite regulators**: every counterterm of every
graph of `graphThree`, raised by one level. -/
theorem shapeAmplitude_raised (P : Params) (U : Ct) (p' p : Momentum) (ε : ℝ) (μ α β : Fin 4) :
    shapeAmplitude (fun C g => IsDressedLineInsertion C g) P U p' p ε μ α β =
      (1 / I) * ∑ i, ∑ j ∈ (graphThree i).ctSites,
        (graphThree i).lifted { P with ε } U p' p (α, β, μ) j := by
  unfold shapeAmplitude Graded.familyVertex
  rw [Matrix.of_apply,
    listed_formula raisedList _ (fun C g hg => raised_selected C g hg) _ _ _ _ _ _
    (by simp)]
  refine congrArg _ ?_
  rw [← sum_lifts (G := graphThree) (P := { P with ε }) (U := U) p' p (α, β, μ),
    ← sum_list raised_spots.1 (raised_spots.2.1.trans card_lifts.symm)]
  have key (n : ℕ) (es : List (Source.Entry 1 1 9 n)) (ss : List (Spot graphThree))
      (h : List.Forall₂ Fits es ss) :
      ((es.map Source.Entry.sample).map fun r => ((fermionSign r.rep : ℤ) : ℂ) *
        Graded.contractionValue { P with ε } (flavors P) U r.rep r.grad (fun _ => p') (fun _ => p)
          (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum =
      (ss.map fun s => s.value { P with ε } U p' p (α, β, μ)).sum := by
    rw [List.map_map]
    exact congrArg _ (forall₂_map h _ _ fun e s h => h.value { P with ε } U p' p (α, β, μ))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, raisedList, raisedRows, List.map_nil,
    List.sum_nil, zero_add, add_zero]
  rw [key 3 _ _ fits300, key 4 _ _ fits400, key 5 _ _ (concat fits500 fits501),
    key 6 _ _ (concat fits600 fits601), add_assoc, add_assoc, ← List.sum_append, ← List.sum_append,
    ← List.sum_append, ← List.map_append, ← List.map_append, ← List.map_append]
  change (raisedSpots.map _).sum = _
  conv_lhs => rw [raised_spots.2.2]
  rw [List.map_map]
  rfl

end QED.FourLoop.Rows

end
