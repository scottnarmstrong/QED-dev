/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Labels

/-!
# The number of diagrams of the groups I(b), II(a), II(c)

A diagram is a class of contractions up to the numbering of the vertices. The groups have 6, 36 and
12 diagrams with `gauge` vertices only, and 54, 153 and 153 classes with the counterterm graphs. The
two ways to pair the photon fields of a `photonCt` vertex count as two classes.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.ChainPilot
open QED.OrderNine.Campaign.Ledger (roster)
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop

/-- A contraction of the vertex function with any number of vertices, together with its vertex kinds
and the levels of its counterterm vertices. -/
abbrev LabelledGraph : Type := Σ N : ℕ, RepC N

/-- The second graph is the first one with its vertices renumbered. -/
inductive Renumbered : LabelledGraph → LabelledGraph → Prop
  | intro {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ)
      (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) :
      Renumbered ⟨N, κ, C, g⟩ ⟨N, κ', relabelK π hκ C, gradMap π hκ g⟩

/-- The diagrams with the property `P`: the graphs with this property, up to renumbering. -/
def Diagrams (P : LabelledGraph → Prop) : Type :=
  Quot fun a b : {G : LabelledGraph // P G} => Renumbered a.1 b.1

/-- The one-particle-irreducible graphs of total graded order nine with the shape `S`. -/
def InGroup (S : Selection) (G : LabelledGraph) : Prop :=
  Graded.gradedOrder G.2.kinds G.2.grad = 9 ∧ IsOnePI G.2.rep ∧ S G.2.rep G.2.grad

/-- Those without counterterm vertices. -/
def InGroupBare (S : Selection) (G : LabelledGraph) : Prop :=
  InGroup S G ∧ ∀ t, G.2.kinds t = .gauge

theorem card_diagrams {P : LabelledGraph → Prop} (S : List ℕ) (hS : S.Nodup)
    (R : ∀ N, List (RepC N)) (hd : ∀ N, ((R N).map code).Nodup)
    (hi : ∀ G, P G → IsOnePI G.2.rep) (hR : ∀ N ∈ S, ∀ r ∈ R N, P ⟨N, r⟩)
    (hP : ∀ N (r : RepC N), P ⟨N, r⟩ → N ∈ S ∧ code r ∈ (R N).map code) :
    Nat.card (Diagrams P) = (S.map fun N => (R N).length).sum := by
  classical
  let K : List (ℕ × Code) := S.flatMap fun N => ((R N).map code).map (Prod.mk N)
  have hK : K.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun N _ => (hd N).map (Prod.mk_right_injective N), ?_⟩
    refine hS.imp fun {a b} hab => ?_
    change List.Disjoint _ _
    intro c hc hc'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨_, _, h⟩ := List.mem_map.mp hc'
    exact hab (congrArg Prod.fst h).symm
  have mem (N : ℕ) (c : Code) : (N, c) ∈ K ↔ N ∈ S ∧ c ∈ (R N).map code := by
    simp only [K, List.mem_flatMap]
    constructor
    · rintro ⟨M, hM, h⟩
      obtain ⟨d, hd, e⟩ := List.mem_map.mp h
      cases e
      exact ⟨hM, hd⟩
    · exact fun ⟨hN, hc⟩ => ⟨N, hN, List.mem_map_of_mem hc⟩
  let f : Diagrams P → {k // k ∈ K.toFinset} :=
    Quot.lift (fun G => ⟨(G.1.1, code G.1.2),
      List.mem_toFinset.mpr ((mem _ _).mpr (hP _ _ G.2))⟩) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        refine Subtype.ext ?_
        change (a.1, code a.2) = (b.1, code b.2)
        change Renumbered a b at h
        cases h with
        | intro C g π hκ => exact congrArg (Prod.mk _) (signature_relabel π hκ C g).symm)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨N, r⟩, ha⟩⟩ ⟨⟨⟨M, s⟩, hb⟩⟩ h
      have h' : (N, code r) = (M, code s) := congrArg Subtype.val h
      obtain rfl : N = M := congrArg Prod.fst h'
      obtain ⟨κ, C, g⟩ := r
      obtain ⟨κ', D, u⟩ := s
      have hC : IsOnePI C := hi _ ha
      have hD : IsOnePI D := hi _ hb
      have he : signature C g = signature D u := congrArg Prod.snd h'
      obtain ⟨π, hκ, rfl, rfl⟩ := (identifies hC hD).mp he
      exact Quot.sound (.intro C g π hκ)
    · rintro ⟨⟨N, c⟩, hc⟩
      obtain ⟨hN, hc'⟩ := (mem N c).mp (List.mem_toFinset.mp hc)
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc'
      exact ⟨Quot.mk _ ⟨⟨N, r⟩, hR N hN r hr⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hK]
  simp only [K, List.length_flatMap, List.length_map]

/-- The general count for a shape that is known to be a label of the generated table. -/
theorem card_label {j : Job} (hj : j ≠ .unassigned) {S : Selection}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = 9 → IsOnePI C → (lookup roster C g = j ↔ S C g)) :
    Nat.card (Diagrams (InGroupBare S)) = (((only roster j).rows 9).map Entry.row).length ∧
    Nat.card (Diagrams (InGroup S)) =
      ((List.range 10).map fun N => (((only roster j).rows N).map Entry.row).length).sum := by
  have hrow {N : ℕ} (r : RepC N) (hr : r ∈ ((only roster j).rows N).map Entry.row) :
      InGroup S ⟨N, r⟩ := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hr
    refine ⟨E.degree, E.irreducible, (h _ _ E.degree E.irreducible).mp ?_⟩
    exact matched roster ⟨E, hE, 1, fun _ => rfl,
      (relabelK_self _ (fun _ => rfl) _ _).symm, (OpenCatalogue.determined (funext fun t =>
        OpenCatalogue.cost_map 1 (fun _ => rfl) E.row.grad t)).symm⟩
  have hcode {N : ℕ} (r : RepC N) (hr : InGroup S ⟨N, r⟩) :
      code r ∈ (((only roster j).rows N).map Entry.row).map code := by
    obtain ⟨hg, hi, hs⟩ := hr
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := row_of_lookup hi hj ((h _ _ hg hi).mpr hs)
    refine List.mem_map.mpr ⟨E.row, List.mem_map_of_mem hE, ?_⟩
    change signature E.row.rep E.row.grad = signature r.rep r.grad
    rw [h₁, h₂, signature_relabel]
  have hd (N : ℕ) := ((only roster j).checked N).distinct
  constructor
  · rw [card_diagrams [9] (by simp) (fun N => ((only roster j).rows N).map Entry.row) hd
      (fun G hG => hG.1.2.1) ?_ ?_]
    · simp
    · intro N hN r hr
      obtain rfl := List.mem_singleton.mp hN
      exact ⟨hrow r hr, (nine_iff (hrow r hr).1).mp rfl⟩
    · exact fun N r hr => ⟨List.mem_singleton.mpr ((nine_iff hr.1.1).mpr hr.2), hcode r hr.1⟩
  · exact card_diagrams (List.range 10) List.nodup_range _ hd (fun G hG => hG.2.1)
      (fun N _ r hr => hrow r hr)
      (fun N r hr => ⟨List.mem_range.mpr (size_lt hr.1), hcode r hr⟩)

/-- **Group II(a) has 36 diagrams**, and 153 with the counterterm graphs. -/
theorem card_IIa : Nat.card (Diagrams (InGroupBare fun C g => IsSetIIa C g)) = 36 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIIa C g)) = 153 := by
  obtain ⟨a, b⟩ := card_label (j := .IIa) (by decide) fun _ _ => lookup_eq_IIa_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

/-- **Group II(c) has 12 diagrams**, and 153 with the counterterm graphs. -/
theorem card_IIc : Nat.card (Diagrams (InGroupBare fun C g => IsSetIIc C g)) = 12 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIIc C g)) = 153 := by
  obtain ⟨a, b⟩ := card_label (j := .IIc) (by decide) fun _ _ => lookup_eq_IIc_iff
  exact ⟨a.trans (by decide +kernel), b.trans (by decide +kernel)⟩

theorem mixed_distinct (N : ℕ) : (((Mixed.table.rows N).map Mixed.Entry.row).map code).Nodup := by
  by_cases hN : N < 10
  · have h := pair_distinct (Ledger.earlier_nodup N hN)
    rw [pairRows, List.map_append] at h
    exact h.of_append_right
  · rw [Mixed.table.bound N (by omega)]
    exact List.nodup_nil

/-- **Group I(b) has 6 diagrams**, and 54 with the counterterm graphs. -/
theorem card_Ib : Nat.card (Diagrams (InGroupBare fun C g => IsSetIb C g)) = 6 ∧
    Nat.card (Diagrams (InGroup fun C g => IsSetIb C g)) = 54 := by
  have hrow {N : ℕ} (r : RepC N) (hr : r ∈ (Mixed.table.rows N).map Mixed.Entry.row) :
      InGroup (fun C g => IsSetIb C g) ⟨N, r⟩ := by
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hr
    exact ⟨E.degree, E.irreducible, mixed_rows ⟨N, size_lt E.degree⟩ E hE⟩
  have hcode {N : ℕ} (r : RepC N) (hr : InGroup (fun C g => IsSetIb C g) ⟨N, r⟩) :
      code r ∈ ((Mixed.table.rows N).map Mixed.Entry.row).map code := by
    obtain ⟨hg, hi, hs⟩ := hr
    obtain ⟨E, hE, π, hκ, h₁, h₂⟩ := (mixed_selects_iff hg hi).mpr hs
    refine List.mem_map.mpr ⟨E.row, List.mem_map_of_mem hE, ?_⟩
    change signature E.row.rep E.row.grad = signature r.rep r.grad
    rw [h₁, h₂, signature_relabel]
  constructor
  · rw [card_diagrams [9] (by simp) (fun N => (Mixed.table.rows N).map Mixed.Entry.row)
      mixed_distinct (fun G hG => hG.1.2.1) ?_ ?_]
    · decide +kernel
    · intro N hN r hr
      obtain rfl := List.mem_singleton.mp hN
      exact ⟨hrow r hr, (nine_iff (hrow r hr).1).mp rfl⟩
    · exact fun N r hr => ⟨List.mem_singleton.mpr ((nine_iff hr.1.1).mpr hr.2), hcode r hr.1⟩
  · rw [card_diagrams (List.range 10) List.nodup_range
      (fun N => (Mixed.table.rows N).map Mixed.Entry.row) mixed_distinct (fun G hG => hG.2.1)
      (fun N _ r hr => hrow r hr)
      (fun N r hr => ⟨List.mem_range.mpr (size_lt hr.1), hcode r hr⟩)]
    decide +kernel

end QED.FourLoop

end
