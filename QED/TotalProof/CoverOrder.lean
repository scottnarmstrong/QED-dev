/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.GradedOrder
public import QED.TotalProof.FurryDef
import QED.GradedProof.Homogeneity
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Graded order and photon slots

The graded order of a set of vertices exceeds its photon count by twice a nonnegative
integer. The fixed-point-free photon pairing gives odd photon count on the open line
when the closed fermion loops have an even photon count.
-/

public section

namespace QED.TotalProof

open QED.WickModel

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The vertex contribution to the graded order. -/
@[expose] def coverVertexOrder (g : Graded.Grading κ) (v : Fin N) : ℕ :=
  (κ v).order + 2 * (if h : κ v = .gauge then 0 else g ⟨v, h⟩)

/-- The finite set of vertices belonging to a cut. -/
@[expose] noncomputable def coverVertices (A : Set (Fin N)) : Finset (Fin N) :=
  @Finset.filter _ (fun v => v ∈ A) (Classical.decPred _) Finset.univ

/-- The sum of the orders of the vertices on one side of a cut. -/
@[expose] noncomputable def coverOrder (g : Graded.Grading κ) (A : Set (Fin N)) : ℕ :=
  ∑ v ∈ coverVertices A, coverVertexOrder g v

/-- The sum of the photon slots of the vertices on one side of a cut. -/
@[expose] noncomputable def coverPhotonCount (κ : Fin N → Wick.VertexKind) (A : Set (Fin N)) : ℕ :=
  ∑ v ∈ coverVertices A, (κ v).photonSlots

/-- Membership in the finite set of vertices on one side of a cut. -/
@[simp] theorem cover_mem_vertices {A : Set (Fin N)} {v : Fin N} :
    v ∈ coverVertices A ↔ v ∈ A := by
  simp [coverVertices]

/-- At every vertex the graded order is positive. -/
theorem cover_vertexOrder_pos (g : Graded.Grading κ) (v : Fin N) :
    0 < coverVertexOrder g v := by
  have hp : ∀ k : Wick.VertexKind, 0 < k.order := fun k => by cases k <;> decide
  unfold coverVertexOrder
  have := hp (κ v)
  omega

/-- The charge order of a counterterm with a fermion pair exceeds its photon count by two
or more. -/
theorem cover_slots_add_two_le (g : Graded.Grading κ) {v : Fin N}
    (hG : κ v ≠ .gauge) (hP : κ v ≠ .photonCt) :
    (κ v).photonSlots + 2 ≤ coverVertexOrder g v := by
  cases h : κ v
  · exact (hG h).elim
  · simp [coverVertexOrder, h, Wick.VertexKind.photonSlots, Wick.VertexKind.order]
  · simp [coverVertexOrder, h, Wick.VertexKind.photonSlots, Wick.VertexKind.order]
  · exact (hP h).elim

/-- The order differs from the number of photon slots by an even number. -/
theorem cover_order_eq_slots_add_twice (g : Graded.Grading κ) (A : Set (Fin N)) :
    ∃ k : ℕ, coverOrder g A = coverPhotonCount κ A + 2 * k := by
  classical
  let extra (v : Fin N) : ℕ := (if h : κ v = .gauge then 0 else g ⟨v, h⟩) +
    if κ v = .fermionCt ∨ κ v = .gaugeCt then 1 else 0
  have hextra (v : Fin N) : coverVertexOrder g v = (κ v).photonSlots + 2 * extra v := by
    cases h : κ v <;>
      simp [coverVertexOrder, extra, h, Wick.VertexKind.order, Wick.VertexKind.photonSlots] <;>
      omega
  refine ⟨∑ v ∈ coverVertices A, extra v, ?_⟩
  simp only [coverOrder, coverPhotonCount, hextra, Finset.sum_add_distrib, Finset.mul_sum]

/-- The photon count on a side of the cut is bounded by its graded order. -/
theorem cover_photonCount_le_order (g : Graded.Grading κ) (A : Set (Fin N)) :
    coverPhotonCount κ A ≤ coverOrder g A := by
  obtain ⟨k, hk⟩ := cover_order_eq_slots_add_twice g A
  omega

/-- The graded order is additive on disjoint vertex sets. -/
theorem cover_order_union (g : Graded.Grading κ) {A B : Set (Fin N)} (h : Disjoint A B) :
    coverOrder g (A ∪ B) = coverOrder g A + coverOrder g B := by
  classical
  have he : coverVertices (A ∪ B) = coverVertices A ∪ coverVertices B := by ext; simp
  have hd : Disjoint (coverVertices A) (coverVertices B) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb =>
      Set.disjoint_left.mp h (cover_mem_vertices.mp ha) (cover_mem_vertices.mp hb)
  simpa only [coverOrder, he] using Finset.sum_union hd (f := coverVertexOrder g)

/-- The total graded order is the sum of the vertex contributions. -/
theorem cover_order_univ (g : Graded.Grading κ) :
    coverOrder g Set.univ = Graded.gradedOrder κ g := by
  classical
  have he : coverVertices (Set.univ : Set (Fin N)) = Finset.univ := by ext; simp
  simpa only [coverOrder, he, coverVertexOrder, GradedProof.level] using
    GradedProof.sum_order_add_level g

/-- The orders on complementary sides of a cut add to the total order. -/
theorem cover_order_compl (g : Graded.Grading κ) (A : Set (Fin N)) :
    coverOrder g A + coverOrder g Aᶜ = Graded.gradedOrder κ g := by
  rw [← cover_order_union g disjoint_compl_right, Set.union_compl_self, cover_order_univ]

/-- The cumulative order is monotone as more vertices are included. -/
theorem cover_order_mono (g : Graded.Grading κ) {A B : Set (Fin N)} (h : A ⊆ B) :
    coverOrder g A ≤ coverOrder g B :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hv => cover_mem_vertices.mpr (h (cover_mem_vertices.mp hv))) (fun _ _ _ => Nat.zero_le _)

/-- If two nested vertex sets have the same graded order, they are equal. -/
theorem cover_eq_of_order_eq (g : Graded.Grading κ) {A B : Set (Fin N)}
    (h : A ⊆ B) (he : coverOrder g A = coverOrder g B) : A = B := by
  classical
  apply Set.Subset.antisymm h
  intro v hv
  by_contra hn
  have hd : Disjoint A {v} := Set.disjoint_singleton_right.mpr hn
  have hsub : A ∪ {v} ⊆ B := Set.union_subset h (Set.singleton_subset_iff.mpr hv)
  have hm := cover_order_mono g hsub
  rw [cover_order_union g hd, ← he] at hm
  have hsingle : coverVertices ({v} : Set (Fin N)) = {v} := by ext; simp
  simp only [coverOrder, hsingle, Finset.sum_singleton] at hm
  have hp := cover_vertexOrder_pos g v
  omega

/-- The photon count is the cardinality of the slots on the chosen side of a cut. -/
theorem cover_card_photonSlot (A : Set (Fin N)) [DecidablePred fun v : Fin N => v ∈ A] :
    Fintype.card {s : Wick.PhotonSlot κ // s.1 ∈ A} = coverPhotonCount κ A := by
  let e : {s : Wick.PhotonSlot κ // s.1 ∈ A} ≃
      Σ v : {v : Fin N // v ∈ A}, Fin (κ v.1).photonSlots :=
    { toFun := fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      invFun := fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, coverPhotonCount]
  exact (Finset.sum_subtype (coverVertices A) (fun _ => cover_mem_vertices)
    (fun v => (κ v).photonSlots)).symm

/-- A side of a cut that contains two distinct slots has photon count at least two. -/
theorem cover_two_le_photonCount {A : Set (Fin N)} {s t : Wick.PhotonSlot κ}
    (hs : s.1 ∈ A) (ht : t.1 ∈ A) (hne : s ≠ t) : 2 ≤ coverPhotonCount κ A := by
  classical
  rw [← cover_card_photonSlot A]
  exact Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨s, hs⟩, ⟨t, ht⟩, fun h => hne (congrArg Subtype.val h)⟩

/-- Three distinct slots on one side of a cut give photon count at least three. -/
theorem cover_three_le_photonCount {A : Set (Fin N)} {s t u : Wick.PhotonSlot κ}
    (hs : s.1 ∈ A) (ht : t.1 ∈ A) (hu : u.1 ∈ A)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) : 3 ≤ coverPhotonCount κ A := by
  classical
  rw [← cover_card_photonSlot A]
  let a : {z : Wick.PhotonSlot κ // z.1 ∈ A} := ⟨s, hs⟩
  let b : {z : Wick.PhotonSlot κ // z.1 ∈ A} := ⟨t, ht⟩
  let c : {z : Wick.PhotonSlot κ // z.1 ∈ A} := ⟨u, hu⟩
  have hab : a ≠ b := fun h => hst (congrArg Subtype.val h)
  have hac : a ≠ c := fun h => hsu (congrArg Subtype.val h)
  have hbc : b ≠ c := fun h => htu (congrArg Subtype.val h)
  simpa [hab, hac, hbc] using (Finset.card_le_univ ({a, b, c} : Finset _))

/-- The internal vertex photon slots have odd cardinality in a three-point contraction. -/
theorem cover_odd_photonSlot_card (C : Contraction 1 1 κ) :
    Odd (Fintype.card (Wick.PhotonSlot κ)) := by
  classical
  have hi : C.1.2 ^ 2 = 1 := by
    ext x
    exact (C.2 x).1
  have hs : C.1.2.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, (C.2 x).2]
  have h := Equiv.Perm.two_dvd_card_support hi
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  rw [Nat.odd_iff]
  omega

end QED.TotalProof

end
