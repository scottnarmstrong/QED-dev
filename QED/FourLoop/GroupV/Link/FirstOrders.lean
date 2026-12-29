/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The self-energy graphs of the first two orders
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop QED.OrderNine.Campaign.Source
open QED.ChainProof.Enum (pg)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.GroupV.Link

noncomputable section

section

/-- It is decidable whether all vertices are on the open electron line. -/
@[instance_reducible] def selfOpenDec {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 0 κ) : Decidable (IsOpenSelfEnergy C) := by
  unfold IsOpenSelfEnergy
  infer_instance

attribute [local instance] selfOpenDec

/-- A member of a table as an entry of the catalogue. -/
private def fromRow {N : ℕ} (r : Entry 1 0 4 N) : CatalogueEntry 0 := ⟨N, r.kinds, r.rep, r.grad⟩

/-- The counterterm of the first order. -/
private def treeOne : CatalogueEntry 0 := ⟨1, fun _ => .fermionCt, selfEnergyTree, 0⟩

/-- The self-energy graph with one photon. -/
private def loopOne : CatalogueEntry 0 := ⟨2, fun _ => .gauge, selfEnergyLoop 0 1, 0⟩

/-- It is decidable whether a word is irreducible. -/
@[instance_reducible] def properDec (T : Finset Photon) (w : List Photon) :
    Decidable (IsIrreducibleWord T w) :=
  decidable_of_iff
    (T.Nonempty ∧ w.toFinset = T ∧ (∀ i ∈ T, w.count i = 2) ∧
      ∀ j : Fin w.length, 0 < j.val → ∃ i ∈ T, (w.take j.val).count i = 1)
    (by
      unfold IsIrreducibleWord
      constructor
      · rintro ⟨hT, hw, hc, hp⟩
        exact ⟨hT, hw, hc, fun j hj hlen => hp ⟨j, hlen⟩ hj⟩
      · rintro ⟨hT, hw, hc, hp⟩
        exact ⟨hT, hw, hc, fun j hj => hp j hj j.isLt⟩)

attribute [local instance] properDec

/-- Enumerate words using only letters from the required tag set. -/
private def computedKeys (T : Finset Photon) (n : ℕ) (names : List Photon) : Finset PlacedWord :=
  let word (f : Fin (2 * T.card) → ↥T) := List.ofFn fun i => (f i).val
  (Finset.univ.filter fun f =>
    IsIrreducibleWord T (word f) ∧ (word f).toFinset.card = n ∧
      (word f).eraseDups = names).image fun f => ⟨word f, none⟩

/-- Every proper word uses exactly the required tags and factors through their subtype. -/
private theorem keys_computed (n : ℕ) :
    representatives false n = computedKeys (firstPhotons n) n ((firstPhotons n).sort (· ≤ ·)) := by
  ext u
  simp only [representatives, placedWords, irreducibleWords, places, Bool.false_eq_true,
      ↓reduceIte, computedKeys,
    Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, ho, hs⟩
    let g (i : Fin (2 * (firstPhotons n).card)) : ↥(firstPhotons n) :=
      ⟨f i, by
        rw [← hf.2.1]
        exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
    exact ⟨g, ⟨hf, ho, hs⟩, rfl⟩
  · rintro ⟨f, ⟨hf, ho, hs⟩, rfl⟩
    exact ⟨⟨fun i => (f i).val, hf, rfl⟩, ho, hs⟩

/-- The word with one photon. -/
private def singleKey : PlacedWord := ⟨[0,0], none⟩

/-- The word with two crossed photons. -/
private def crossedKey : PlacedWord := ⟨[0,1,0,1], none⟩

/-- The word with one photon inside another. -/
private def nestedKey : PlacedWord := ⟨[0,1,1,0], none⟩

/-- The only irreducible word with one photon. -/
private theorem keys_one : representatives false 1 = {singleKey} := by
  rw [keys_computed, show firstPhotons 1 = {0} from by decide +kernel, Finset.sort_singleton]
  decide +kernel

/-- Two tags give the crossed and nested words. -/
private theorem keys_two : representatives false 2 = {crossedKey, nestedKey} := by
  have hsort : (firstPhotons 2).sort (· ≤ ·) = [0, 1] := by
    rw [show firstPhotons 2 = {0, 1} from by decide +kernel]
    have hle : ∀ b ∈ ({1} : Finset Photon), (0 : Photon) ≤ b := by
      intro b hb
      rw [Finset.mem_singleton.mp hb]
      decide +kernel
    simpa only [Finset.sort_singleton] using
      Finset.sort_insert (s := ({1} : Finset Photon)) (r := (· ≤ ·)) hle (by decide +kernel)
  rw [keys_computed, hsort]
  decide +kernel

/-- A unique accepted contraction occurs exactly once in the enumeration. -/
private theorem small_singleton {N : ℕ} {k : Wick.VertexKind}
    (rep : Contraction 1 0 (fun _ : Fin N => k))
    (hrep : ∀ C : Contraction 1 0 (fun _ : Fin N => k),
      let s : CatalogueEntry 0 := ⟨N, fun _ => k, C, 0⟩
      (IsOnePI C ∧ IsOpenSelfEnergy C ∧ s.lineOrder = (List.finRange N).reverse) ↔ C = rep) :
    firstRows N k = [⟨N, fun _ => k, rep, 0⟩] := by
  have hn : (firstRows N k).Nodup := by
    unfold firstRows
    apply List.Nodup.filter
    apply List.Nodup.map
    · intro a b hab
      cases hab
      rfl
    · exact Finset.nodup_toList _
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_singleton _)).2
  intro s
  simp only [firstRows, List.mem_filter, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq, List.mem_singleton]
  constructor
  · rintro ⟨⟨C, rfl⟩, h⟩
    rw [(hrep C).mp h]
  · rintro rfl
    exact ⟨⟨rep, rfl⟩, (hrep rep).mpr rfl⟩

/-- The one-vertex filter selects the fermion counterterm tree. -/
private theorem small_tree : firstRows 1 .fermionCt = [treeOne] := by
  apply small_singleton selfEnergyTree
  intro C
  constructor
  · exact fun h => (isOnePI_iff_eq_selfEnergyTree C).mp h.1
  · rintro rfl
    exact ⟨(isOnePI_iff_eq_selfEnergyTree _).mpr rfl, by decide +kernel, by decide +kernel⟩

/-- The reverse vertex order fixes the direction of the two-vertex loop. -/
private theorem loop_direction : ∀ a b : Fin 2, a ≠ b →
    (⟨2, fun _ => .gauge, selfEnergyLoop a b, 0⟩ : CatalogueEntry 0).lineOrder =
      (List.finRange 2).reverse → a = 0 ∧ b = 1 := by
  decide +kernel

/-- The two-gauge-vertex filter selects the loop in reverse vertex order. -/
private theorem small_loop : firstRows 2 .gauge = [loopOne] := by
  apply small_singleton (selfEnergyLoop 0 1)
  intro C
  constructor
  · rintro ⟨hpi, _, hord⟩
    obtain ⟨a, b, hab⟩ := hpi.exists_isSelfEnergyLoop
    have he := hab.ext (isSelfEnergyLoop_selfEnergyLoop a b hab.ne)
    subst C
    obtain ⟨rfl, rfl⟩ := loop_direction a b hab.ne hord
    rfl
  · rintro rfl
    exact ⟨(isSelfEnergyLoop_selfEnergyLoop 0 1 (by decide)).isOnePI,
      by decide +kernel, by decide +kernel⟩

/-- The order-one list has the tree and one self-energy loop. -/
private theorem s_one : selfEnergyCatalogue 1 = [treeOne, loopOne] := by
  rw [selfEnergyCatalogue, small_tree, small_loop]
  rfl

/-- Determine which of the nine source rows follow the open fermion line. -/
private theorem sigma_open :
    IsOpenSelfEnergy itemX009.rep ∧ IsOpenSelfEnergy itemX001.rep ∧ IsOpenSelfEnergy itemX005.rep ∧
    ¬ IsOpenSelfEnergy itemX002.rep ∧ IsOpenSelfEnergy itemX003.rep ∧
        ¬ IsOpenSelfEnergy itemX004.rep ∧
    ¬ IsOpenSelfEnergy itemX006.rep ∧ IsOpenSelfEnergy itemX007.rep ∧
        IsOpenSelfEnergy itemX008.rep := by
  decide +kernel

/-- The order-two list keeps the six source rows that pass the open-line test. -/
private theorem s_two : selfEnergyCatalogue 2 =
    [fromRow itemX009, fromRow itemX001, fromRow itemX005, fromRow itemX003,
      fromRow itemX007, fromRow itemX008] := by
  rcases sigma_open with ⟨h9, h1, h5, h2, h3, h4, h6, h7, h8⟩
  simp [selfEnergyCatalogue, openRows, SigmaTwo.table, SigmaTwo.rows, show List.range 5 =
      [0,1,2,3,4] from rfl,
    rowsSigmaTwo1_0, rowsSigmaTwo2_0, rowsSigmaTwo3_0, rowsSigmaTwo4_0, fromRow,
    h9, h1, h5, h2, h3, h4, h6, h7, h8]

/-- The first-order book has one loop code and one tree code. -/
private theorem book_one : codeList false 1 = [[(2, 0)], [(1, 2), (1, 1)]] := by
  simp only [codeList, show List.range 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.reduceAdd, keys_one, Finset.toList_singleton]
  rfl

/-- The second-order book allows either order for the two four-site words. -/
private theorem book_two : (codeList false 2).Perm
    [[(4, 0)], [(1, 2), (3, 1)], [(1, 3), (2, 0), (1, 1)], [(3, 2), (1, 1)],
      [(1, 3), (1, 4), (1, 1), (1, 2)], [(1, 4), (1, 3), (1, 2), (1, 1)]] := by
  have hp : (representatives false 2).toList.Perm [crossedKey, nestedKey] := by
    rw [keys_two]
    simpa only [Finset.toList_singleton] using
      Finset.toList_insert (a := crossedKey) (s := {nestedKey}) (by decide +kernel)
  let f (u : PlacedWord) := (contactsOfOrder u.sites.length 0).map (wordCode u)
  have hf := hp.flatMap (f := f) (g := f) fun _ _ => List.Perm.refl _
  simp only [codeList, show List.range 2 = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.reduceAdd, keys_one, Finset.toList_singleton]
  exact (hf.append_left ((contactsOfOrder singleKey.sites.length 1).map (wordCode singleKey))).cons
      _

/-- At the first two orders the codes of the self-energy graphs are those of the words with
counterterms. -/
theorem selfEnergy_codes_two : SelfEnergyCodesTwo := by
  intro n hlo hhi
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · rw [s_one, book_one]
    decide +kernel
  · rw [s_two]
    refine List.Perm.trans ?_ book_two.symm
    decide +kernel

/-- A retained source row inherits irreducibility, degree, and sign from the table. -/
private theorem fromRow_properties {N : ℕ} (r : Entry 1 0 4 N)
    (hopen : IsOpenSelfEnergy r.rep) (hsign : r.sign = 1) :
    IsOnePI (fromRow r).C ∧ IsOpenSelfEnergy (fromRow r).C ∧
      Graded.gradedOrder (fromRow r).kinds (fromRow r).g = 4 ∧
      fermionSign (fromRow r).C = 1 :=
  ⟨r.irreducible, hopen, r.degree, r.actual.trans hsign⟩

/-- At the first two orders the self-energy graphs are irreducible, with one open line, of the
right order, and with the sign `1`. -/
theorem selfEnergy_facts_two : SelfEnergyFactsTwo := by
  intro n hlo hhi r hr
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · simp only [s_one, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨(isOnePI_iff_eq_selfEnergyTree _).mpr rfl, by decide +kernel,
        by decide +kernel, fermionSign_selfEnergyTree⟩
    · exact ⟨(isSelfEnergyLoop_selfEnergyLoop 0 1 (by decide)).isOnePI, by decide +kernel,
        by decide +kernel, fermionSign_selfEnergyLoop 0 1⟩
  · simp only [s_two, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases sigma_open with ⟨h9, h1, h5, _, h3, _, _, h7, h8⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fromRow_properties _ h9 rfl
    · exact fromRow_properties _ h1 rfl
    · exact fromRow_properties _ h5 rfl
    · exact fromRow_properties _ h3 rfl
    · exact fromRow_properties _ h7 rfl
    · exact fromRow_properties _ h8 rfl

end

end

end QED.FourLoop.GroupV.Link
