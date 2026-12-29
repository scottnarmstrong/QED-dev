/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.FaceDefinitions
import QED.FourLoop.GroupV.HardLimit.SeriesLaws
import QED.FourLoop.GroupV.SeriesAlgebra

/-!
# The first block of a word

A word behind a cut begins with a block, which ends as soon as no hard photon is open.

* `FirstBlock.blockWord`: the block with given hard photons and at most one loose point in it.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word.FirstBlock

noncomputable section

attribute [local simp] Series.one_mul Series.zero_mul Series.mul_zero mem_allPoints mem_wordsUpTo

/-! ### The first block and its hard photons -/

/-- No hard photon occurs exactly once: after this part of a word no hard photon is open. -/
def AllClosed (S : Finset Photon) (u : PhotonWord) : Prop := ∀ i ∈ S, u.count (.photon i) ≠ 1

/-- `B` is a block: it is not empty, no hard photon is open at its end, and at every cut inside a
hard photon is open. -/
def IsFirstBlock (S : Finset Photon) (B : PhotonWord) : Prop :=
  B ≠ [] ∧ AllClosed S B ∧ ∀ n, 0 < n → n < B.length → ¬ AllClosed S (B.take n)

/-- The list of blocks takes points up to the first place where no hard photon is open. -/
private theorem blocksFrom_to_close (S : Finset Photon) (pre cur B v : PhotonWord)
    (hn : B ≠ []) (hc : AllClosed S (pre ++ B))
    (ho : ∀ n, 0 < n → n < B.length → ¬ AllClosed S (pre ++ B.take n)) :
    blocksFrom S pre cur (B ++ v) = (cur ++ B) :: blocksFrom S (pre ++ B) [] v := by
  induction B generalizing pre cur with
  | nil => exact (hn rfl).elim
  | cons x B ih =>
    cases B with
    | nil =>
      have h : ¬ ∃ i ∈ S, (pre ++ [x]).count (.photon i) = 1 :=
        fun ⟨i, hi, eq⟩ => hc i hi eq
      simp only [List.cons_append, List.nil_append, blocksFrom.eq_2, ite_eq_right h]
    | cons y B =>
      have h : ∃ i ∈ S, (pre ++ [x]).count (.photon i) = 1 := by
        simpa [AllClosed] using ho 1 (by decide) (by simp)
      rw [List.cons_append, blocksFrom.eq_2, ite_eq_left h]
      rw [ih (pre ++ [x]) (cur ++ [x]) (by simp)]
      · simp
      · simpa using hc
      · intro n hn' hlt
        simpa [List.take_succ_cons] using ho (n + 1) (by omega) (by simp at hlt ⊢; omega)

/-- Points before the word whose hard photons do not occur in the word do not change the blocks. -/
private theorem blocksFrom_skip (S : Finset Photon) (B pre cur v : PhotonWord) (hc : AllClosed S B)
    (hd : ∀ i ∈ S, B.count (.photon i) ≠ 0 → (pre ++ v).count (.photon i) = 0) :
    blocksFrom S (B ++ pre) cur v = blocksFrom S pre cur v := by
  induction v generalizing pre cur with
  | nil => simp [blocksFrom]
  | cons x v ih =>
    have hd' (i : Photon) (hi : i ∈ S) (hb : B.count (.photon i) ≠ 0) :
        ((pre ++ [x]) ++ v).count (.photon i) = 0 := by
      simpa using hd i hi hb
    have he :
        (∃ i ∈ S, ((B ++ pre) ++ [x]).count (.photon i) = 1) ↔
        (∃ i ∈ S, (pre ++ [x]).count (.photon i) = 1) := by
      apply exists_congr
      intro i
      apply and_congr_right
      intro hi
      simp only [List.count_append]
      by_cases hB : B.count (.photon i) = 0
      · simp [hB]
      · have hp := hc i hi
        have hz := hd' i hi hB
        simp only [List.count_append] at hz
        omega
    simp only [blocksFrom.eq_2, he]
    simp only [List.append_assoc B pre [x]]
    split
    · exact ih _ _ hd'
    · rw [ih _ _ hd']

/-- **The blocks of a word that begins with a block** are this block and the blocks of the rest, if
no hard photon occurs more than twice. -/
theorem blocksFrom_append {S : Finset Photon} {B v : PhotonWord} (hB : IsFirstBlock S B)
    (hcnt : ∀ i ∈ S, (B ++ v).count (.photon i) ≤ 2) :
    blocksFrom S [] [] (B ++ v) = B :: blocksFrom S [] [] v := by
  have he := blocksFrom_to_close S [] [] B v hB.1 (by simpa using hB.2.1)
    (by simpa using hB.2.2)
  simp only [List.nil_append] at he
  rw [he]
  congr 1
  have sk := blocksFrom_skip S B [] [] v hB.2.1
  simp only [List.append_nil, List.nil_append] at sk
  apply sk
  intro i hi hn
  have h := hcnt i hi
  have hc := hB.2.1 i hi
  simp only [List.count_append] at h
  omega

/-- A word that is not empty and after which no hard photon is open begins with a block. -/
theorem exists_firstBlock {S : Finset Photon} {v : PhotonWord} (hne : v ≠ []) (hc : AllClosed S v) :
    ∃ B r, v = B ++ r ∧ IsFirstBlock S B := by
  have hn : ∃ n : ℕ, 0 < n ∧ AllClosed S (v.take n) :=
    ⟨v.length, by simpa [List.length_pos_iff] using hne, by simpa using hc⟩
  let n := Nat.find hn
  have h : 0 < n ∧ AllClosed S (v.take n) := Nat.find_spec hn
  have hle : n ≤ v.length := Nat.find_min' hn (by
    simpa [List.length_pos_iff, hc] using hne)
  refine ⟨v.take n, v.drop n, (List.take_append_drop n v).symm, ?_, h.2, ?_⟩
  · have hp : 0 < (v.take n).length := by simpa [List.length_take, min_eq_left hle] using h.1
    exact List.length_pos_iff.mp hp
  · intro m hm hlt
    rw [List.length_take, min_eq_left hle] at hlt
    rw [List.take_take, min_eq_left hlt.le]
    exact fun hp => Nat.find_min hn hlt ⟨hm, hp⟩

/-- The hard photons of a block with the set `W`: an irreducible word, or the empty word if `W` is
empty. -/
def IsCore (W : Finset Photon) (w : List Photon) : Prop :=
  (W = ∅ ∧ w = []) ∨ IsIrreducibleWord W w

/-- The places for the loose point: inside of the hard photons, or place `0` if there are none. -/
def IsSlot (W : Finset Photon) (x : Option (Point 4)) (p : ℕ) : Prop :=
  match x with
  | none => W.Nonempty ∧ p = 0
  | some _ => if W = ∅ then p = 0 else 0 < p ∧ p < 2 * W.card

/-- The list with the loose point, or the empty list. -/
abbrev loosePointList (x : Option (Point 4)) : PhotonWord := x.toList

/-- The block with the hard photons `w` and the loose point `x` behind the first `p` of them. -/
def blockWord (w : List Photon) (x : Option (Point 4)) (p : ℕ) : PhotonWord :=
  (w.take p).map Point.photon ++ loosePointList x ++ (w.drop p).map Point.photon

/-- The loose point is not the point of a hard photon. -/
def IsSlowPoint (S : Finset Photon) (x : Option (Point 4)) : Prop :=
  ∀ y ∈ loosePointList x, ¬ IsHardPoint S y

/-- The point of a photon is a hard point exactly if the photon is hard. -/
@[simp] theorem isHardPoint_photon {S : Finset Photon} {i : Photon} :
    IsHardPoint S (.photon i) ↔ i ∈ S := by simp [IsHardPoint]

/-- The external vertex is not a hard point. -/
@[simp] theorem not_isHardPoint_external (S : Finset Photon) :
    ¬ IsHardPoint S .external := by simp [IsHardPoint]

/-- A unit point is not a hard point. -/
@[simp] theorem not_isHardPoint_unit (S : Finset Photon) : ¬ IsHardPoint S .unit := by
  simp [IsHardPoint]

/-- The transfer point is not a hard point. -/
@[simp] theorem not_isHardPoint_transfer (S : Finset Photon) : ¬ IsHardPoint S .transfer := by
  simp [IsHardPoint]

/-- The hard photons as points are the hard points of the word. -/
private theorem map_hard (S : Finset Photon) (B : PhotonWord) :
    (hardNames S B).map Point.photon = B.filter fun x => IsHardPoint S x := by
  induction B with
  | nil => rfl
  | cons x B ih =>
    cases x with
    | photon i =>
      by_cases hi : i ∈ S <;> simpa [hardNames, List.filterMap_cons, List.filter_cons, hi]
        using ih
    | external => simpa [hardNames, List.filter_cons] using ih
    | unit => simpa [hardNames, List.filter_cons] using ih
    | transfer => simpa [hardNames, List.filter_cons] using ih

/-- The members of the list of the hard photons. -/
private theorem hard_mem {S : Finset Photon} {B : PhotonWord} {i : Photon} :
    i ∈ hardNames S B ↔ i ∈ S ∧ Point.photon i ∈ B := by
  change _ ∈ List.filterMap _ _ ↔ _
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp_all only [reduceCtorEq]
    next j =>
      split at h
      · cases h; exact ⟨by assumption, hx⟩
      · contradiction
  · rintro ⟨hi, hx⟩
    exact ⟨.photon i, hx, by simp [hi]⟩

/-- Different photons have different points. -/
private theorem photon_inj : Function.Injective (Point.photon : Photon → Point 4) :=
  fun _ _ h => Point.photon.inj h

/-- The number of the points of a photon in a word of photon points. -/
@[simp] theorem count_photon_map (w : List Photon) (i : Photon) :
    (w.map Point.photon).count (.photon i) = w.count i :=
  List.count_map_of_injective w Point.photon photon_inj i

/-- A hard photon occurs in the list of the hard photons as often as in the word. -/
private theorem count_hard (S : Finset Photon) (B : PhotonWord) {i : Photon} (hi : i ∈ S) :
    (hardNames S B).count i = B.count (.photon i) := by
  rw [← count_photon_map, map_hard, List.count_filter]
  simp [hi]

/-- A word of hard photons has only hard points. -/
private theorem hard_allPoints (S : Finset Photon) {w : List Photon} (hs : w.toFinset ⊆ S) :
    ∀ y ∈ w.map Point.photon, IsHardPoint S y := by
  rintro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact isHardPoint_photon.mpr (hs (List.mem_toFinset.mpr hi))

/-- The hard photons of a word of hard photons. -/
private theorem hard_map (S : Finset Photon) {w : List Photon} (hs : w.toFinset ⊆ S) :
    hardNames S (w.map Point.photon) = w := by
  apply List.map_injective_iff.mpr photon_inj
  rw [map_hard, List.filter_eq_self.mpr]
  exact fun y hy => decide_eq_true (hard_allPoints S hs y hy)

/-- A word of hard photons has no loose point. -/
private theorem loosePoints_map (S : Finset Photon) {w : List Photon} (hs : w.toFinset ⊆ S) :
    loosePoints S (w.map Point.photon) = [] := by
  rw [loosePoints, List.filter_eq_nil_iff]
  exact fun y hy => by simp [hard_allPoints S hs y hy]

/-- The hard photons of two words one after the other. -/
private theorem hard_append (S : Finset Photon) (B C : PhotonWord) :
    hardNames S (B ++ C) = hardNames S B ++ hardNames S C :=
  List.filterMap_append

/-- The loose points of two words one after the other. -/
private theorem loosePoints_append (S : Finset Photon) (B C : PhotonWord) :
    loosePoints S (B ++ C) = loosePoints S B ++ loosePoints S C :=
  List.filter_append B C

/-- The set of the photons, and each of them occurs twice. -/
theorem IsCore.count {W : Finset Photon} {w : List Photon} (hw : IsCore W w) :
    w.toFinset = W ∧ ∀ i, w.count i = if i ∈ W then 2 else 0 := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨_, hs, hc, _⟩
  · simp
  · refine ⟨hs, fun i => ?_⟩
    by_cases hi : i ∈ W
    · simp [hi, hc i hi]
    · have hm : i ∉ w := fun h => hi (hs ▸ List.mem_toFinset.mpr h)
      simp [hi, List.count_eq_zero_of_not_mem hm]

/-- There are two points for each photon. -/
theorem IsCore.length {W : Finset Photon} {w : List Photon} (hw : IsCore W w) :
    w.length = 2 * W.card := by
  obtain ⟨hs, hc⟩ := IsCore.count hw
  have he := Multiset.toFinset_sum_count_eq (w : Multiset Photon)
  simp only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card] at he
  rw [hs] at he
  simp only [hc] at he
  have hsum : ∑ i ∈ W, (if i ∈ W then 2 else 0) = W.card * 2 :=
    (Finset.sum_congr rfl fun i hi => ite_eq_left hi).trans (by simp)
  omega

/-- The photons in the first part of a list. -/
private theorem subset_take (w : List Photon) (p : ℕ) : (w.take p).toFinset ⊆ w.toFinset :=
  fun _ hi => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))

/-- The photons in the last part of a list. -/
private theorem subset_drop (w : List Photon) (p : ℕ) : (w.drop p).toFinset ⊆ w.toFinset :=
  fun _ hi => List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hi))

/-- **The data of a block can be read from it**: the hard photons, the loose point and its place. -/
theorem hardNames_blockWord {S W : Finset Photon} {w : List Photon} {x : Option (Point 4)} {p : ℕ}
    (hw : IsCore W w) (hs : W ⊆ S) (hx : IsSlowPoint S x) (hp : p ≤ w.length) :
    hardNames S (blockWord w x p) = w ∧ loosePoints S (blockWord w x p) = loosePointList x ∧
      (x.isSome → ((blockWord w x p).takeWhile fun y => IsHardPoint S y).length = p) := by
  have hs' : w.toFinset ⊆ S := (IsCore.count hw).1 ▸ hs
  have ht := (subset_take w p).trans hs'
  have hd := (subset_drop w p).trans hs'
  have hf : hardNames S (loosePointList x) = [] := by
    cases x with
    | none => rfl
    | some y =>
      have h := hx y (by simp)
      cases y <;> simp_all [hardNames]
  have hl : loosePoints S (loosePointList x) = loosePointList x := by
    simp only [loosePoints]
    exact List.filter_eq_self.mpr fun y hy => decide_eq_true (hx y hy)
  refine ⟨?_, ?_, ?_⟩
  · simp only [blockWord, hard_append, hard_map S ht, hard_map S hd, hf, List.append_nil,
      List.take_append_drop]
  · simp only [blockWord, loosePoints_append, loosePoints_map S ht, loosePoints_map S hd, hl,
        List.nil_append,
      List.append_nil]
  · cases x with
    | none => simp
    | some y =>
      intro _
      have h := hx y (by simp)
      rw [blockWord, List.append_assoc, List.takeWhile_append_of_pos
        (fun z hz => decide_eq_true (hard_allPoints S ht z hz))]
      simp [h, min_eq_left hp]

/-- The number of a point in the block. -/
theorem count_blockWord (w : List Photon) (x : Option (Point 4)) (p : ℕ) (y : Point 4) :
    (blockWord w x p).count y = (w.map Point.photon).count y + (loosePointList x).count y := by
  have h := congrArg (List.count y) (congrArg (List.map (Point.photon : Photon → Point 4))
    (List.take_append_drop p w))
  simp only [List.map_append, List.count_append] at h
  simp only [blockWord, List.count_append]
  omega

/-- A word of photon points has no external vertex. -/
@[simp] theorem count_external_map (w : List Photon) : (w.map Point.photon).count .external = 0 :=
  List.count_eq_zero_of_not_mem (by simp)

/-- A word of photon points has no transfer point. -/
@[simp] theorem count_transfer_map (w : List Photon) : (w.map Point.photon).count .transfer = 0 :=
  List.count_eq_zero_of_not_mem (by simp)

/-- A word of photon points has no unit point. -/
@[simp] theorem count_unit_map (w : List Photon) : (w.map Point.photon).count .unit = 0 :=
  List.count_eq_zero_of_not_mem (by simp)

/-- The number of the points of the block. -/
theorem length_blockWord (w : List Photon) (x : Option (Point 4)) (p : ℕ) :
    (blockWord w x p).length = w.length + (loosePointList x).length := by
  simp only [blockWord, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

/-- If the first word has no external vertex, all of it stands before the external vertex. -/
private theorem beforeVertex_append_of_no_external {B v : PhotonWord} (h : .external ∉ B) :
    beforeVertex (B ++ v) = B ++ beforeVertex v :=
  List.takeWhile_append_of_pos fun _ hx => decide_eq_true (fun eq => h (eq ▸ hx))

/-- The points before the external vertex in a word that begins with the block. -/
theorem beforeVertex_blockWord {w : List Photon} {x : Option (Point 4)} {p : ℕ} (v : PhotonWord) :
    beforeVertex (blockWord w x p ++ v) =
      if x = some .external then (w.take p).map Point.photon else blockWord w x p ++ beforeVertex
          v := by
  by_cases h : x = some .external
  · subst x
    have h' : ∀ y ∈ (w.take p).map Point.photon, decide (y ≠ Point.external) := by
      rintro _ hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      simp
    rw [ite_eq_left rfl, blockWord, List.append_assoc, List.append_assoc, beforeVertex,
      List.takeWhile_append_of_pos h']
    simp
  · rw [ite_eq_right h, beforeVertex_append_of_no_external]
    cases x <;> simp_all [blockWord, -List.map_take, -List.map_drop, ne_comm]

/-- The block without loose point. -/
@[simp] theorem blockWord_none (w : List Photon) (p : ℕ) :
    blockWord w none p = w.map Point.photon := by
  simp only [blockWord, Option.toList_none, List.append_nil, ← List.map_append,
      List.take_append_drop]

/-- The place of the loose point is not behind the block. -/
theorem IsSlot.le_length {W : Finset Photon} {w : List Photon} {x : Option (Point 4)} {p : ℕ}
    (hw : IsCore W w) (hp : IsSlot W x p) : p ≤ w.length := by
  cases x with
  | none => simp [(show p = 0 from hp.2)]
  | some y =>
    by_cases h : W = ∅
    · simp [IsSlot, h] at hp
      simp [hp]
    · rw [IsCore.length hw]
      exact (show 0 < p ∧ p < 2 * W.card from by simpa [IsSlot, h] using hp).2.le

/-- The number of a hard photon in the first `n` points of the block. -/
private theorem hard_take {S : Finset Photon} {w : List Photon} {x : Option (Point 4)} {p n : ℕ}
    {i : Photon} (hi : i ∈ S) (hx : IsSlowPoint S x) (hp : p ≤ w.length) :
    ((blockWord w x p).take n).count (.photon i) =
      (w.take (if n ≤ p then n else n - (loosePointList x).length)).count i := by
  cases x with
  | none =>
    simp [← List.map_take]
  | some y =>
    have hne : Point.photon i ≠ y := fun h => hx y (by simp) (h ▸ isHardPoint_photon.mpr hi)
    have leadingPairing : ((w.take p).map Point.photon).length = p := by simp [min_eq_left hp]
    by_cases hn : n ≤ p
    · rw [ite_eq_left hn, blockWord, List.append_assoc,
          List.take_append_of_le_length (show n ≤ ((w.take p).map Point.photon).length by omega),
        ← List.map_take, count_photon_map, List.take_take, min_eq_left hn]
    · have hn' : n - p = n - 1 - p + 1 := by omega
      have hn'' : p ≤ n - 1 := by omega
      rw [ite_eq_right hn, blockWord, List.append_assoc, List.take_append, leadingPairing, hn']
      have hr := @List.take_append Photon (w.take p) (w.drop p) (n - 1)
      rw [List.take_append_drop, List.length_take, min_eq_left hp, List.take_take,
        min_eq_right hn''] at hr
      simp only [Option.toList_some, List.singleton_append, List.take_succ_cons, List.count_append,
        List.count_cons, beq_iff_eq, Ne.symm hne, ite_false, Nat.add_zero, ← List.map_take,
        count_photon_map,
        List.length_singleton, hr, List.take_take,
        min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hn))]

/-- **With hard photons `W` and a permitted place** the word `blockWord w x p` is a block. -/
theorem isFirstBlock_blockWord {S W : Finset Photon} {w : List Photon} {x : Option (Point 4)}
    {p : ℕ} (hw : IsCore W w) (hs : W ⊆ S) (hx : IsSlowPoint S x) (hp : IsSlot W x p) :
    IsFirstBlock S (blockWord w x p) := by
  have hclosed : AllClosed S (blockWord w x p) := by
    intro i hi
    have hn : Point.photon i ∉ loosePointList x := fun h => hx _ h (isHardPoint_photon.mpr hi)
    rw [count_blockWord, count_photon_map, List.count_eq_zero_of_not_mem hn, Nat.add_zero,
      (IsCore.count hw).2]
    split <;> decide
  rcases hw with ⟨rfl, rfl⟩ | h
  · cases x with
    | none => exact (by simpa [IsSlot] using hp.1 : False).elim
    | some y =>
      refine ⟨by simp [blockWord], hclosed, ?_⟩
      intro n hn hlt
      simp [blockWord] at hlt
      omega
  · have hle := IsSlot.le_length (Or.inr h) hp
    have hlen := IsCore.length (Or.inr h)
    have hnlen := h.1.card_pos
    refine ⟨List.length_pos_iff.mp (by rw [length_blockWord]; omega), hclosed, ?_⟩
    intro n hn hlt hCl
    let j := if n ≤ p then n else n - (loosePointList x).length
    rw [length_blockWord] at hlt
    have hj : 0 < j ∧ j < w.length := by
      cases x with
      | none => simpa [j, hn] using hlt
      | some y =>
        have hp' : 0 < p ∧ p < w.length := by
          simpa [IsSlot, h.1.ne_empty, ← hlen] using hp
        by_cases hnp : n ≤ p <;> simp [j, hnp] at hlt ⊢ <;> omega
    obtain ⟨i, hi, hc⟩ := h.2.2.2 j hj.1 hj.2
    exact hCl i (hs hi) ((hard_take (hs hi) hx hle).trans hc)

/-- A word without loose point is the word of its hard photons. -/
private theorem all_hard {S : Finset Photon} {u : PhotonWord} (h : loosePoints S u = []) :
    (hardNames S u).map Point.photon = u := by
  rw [map_hard, List.filter_eq_self]
  simpa [loosePoints] using (List.filter_eq_nil_iff.mp h)

/-- A word with at most one loose point is `blockWord` of its hard photons. -/
private theorem eq_blockWord_hardNames {S : Finset Photon} {B : PhotonWord}
    (h : (loosePoints S B).length ≤ 1) :
    ∃ x p, IsSlowPoint S x ∧ p ≤ (hardNames S B).length ∧
      B = blockWord (hardNames S B) x p ∧ (x = none → p = 0) := by
  cases hl : loosePoints S B with
  | nil =>
    exact ⟨none, 0, by simp [IsSlowPoint], Nat.zero_le _, by simpa using (all_hard hl).symm,
      fun _ => rfl⟩
  | cons y ys =>
    have hy : ys = [] := by
      have : ys.length = 0 := by simpa [hl] using h
      simpa using this
    subst ys
    obtain ⟨u, v, rfl, hu, hy, hv⟩ := List.filter_eq_cons_iff.mp hl
    have hu' : loosePoints S u = [] := List.filter_eq_nil_iff.mpr hu
    have hy' : ¬ IsHardPoint S y := of_decide_eq_true hy
    have hf : hardNames S (y :: v) = hardNames S v := by
      cases y <;> simp_all [hardNames]
    have he : hardNames S (u ++ y :: v) = hardNames S u ++ hardNames S v := by rw [hard_append, hf]
    refine ⟨some y, (hardNames S u).length, by simpa [IsSlowPoint], by simp [he], ?_, by simp⟩
    simp [he, blockWord, all_hard hu', all_hard hv]

/-- **Every block with at most one loose point** comes from hard photons `W` and a permitted place.
-/
theorem exists_blockWord {S : Finset Photon} {B : PhotonWord} (hB : IsFirstBlock S B)
    (hlo : (loosePoints S B).length ≤ 1) (hc : ∀ i ∈ S, B.count (.photon i) ≤ 2) :
    ∃ W w x p, IsCore W w ∧ W ⊆ S ∧ IsSlowPoint S x ∧ IsSlot W x p ∧ B = blockWord w x p := by
  obtain ⟨x, p, hx, hp, he, hnone⟩ := eq_blockWord_hardNames hlo
  let w := hardNames S B
  let W := w.toFinset
  change p ≤ w.length at hp
  change B = blockWord w x p at he
  have hs : W ⊆ S := fun _ hi => (hard_mem.mp (List.mem_toFinset.mp hi)).1
  have hcount : ∀ i, w.count i = if i ∈ W then 2 else 0 := by
    intro i
    by_cases hi : i ∈ W
    · have hS := hs hi
      have hpos := List.count_pos_iff.mpr (List.mem_toFinset.mp hi)
      rw [count_hard S B hS] at hpos
      have hclosed := hB.2.1 i hS
      have hbound := hc i hS
      rw [ite_eq_left hi, count_hard S B hS]
      omega
    · rw [ite_eq_right hi, List.count_eq_zero]
      exact fun hm => hi (List.mem_toFinset.mpr hm)
  by_cases hW : W = ∅
  · have hw : w = [] := by simpa [W] using hW
    have hp' : p = 0 := by simp [hw] at hp; exact hp
    refine ⟨W, w, x, p, Or.inl ⟨hW, hw⟩, hs, hx, ?_, he⟩
    cases x with
    | none => exact (hB.1 (by rw [he, hw, blockWord_none]; rfl)).elim
    | some y => simpa [IsSlot, hW] using hp'
  · have hp' : x.isSome → 0 < p ∧ p < w.length := by
      cases x with
      | none => simp
      | some y =>
        intro _
        have hw' : 0 < w.length := List.length_pos_iff.mpr (fun h => hW (by simp [W, h]))
        constructor
        · by_contra! hz
          have h0 : p = 0 := by omega
          have hlen := length_blockWord w (some y) p
          have ht := hB.2.2 1 (by decide) (by rw [he, hlen]; simp; omega)
          apply ht
          intro i hi
          rw [he, hard_take hi hx hp]
          simp [h0]
        · by_contra! hz
          have h' : p = w.length := by omega
          have hlen := length_blockWord w (some y) p
          have ht := hB.2.2 p (by omega) (by rw [he, hlen]; simp; omega)
          apply ht
          intro i hi
          rw [he, hard_take hi hx hp, ite_eq_left le_rfl, h', List.take_length, hcount]
          split <;> decide
    have hw : IsIrreducibleWord W w := by
      refine ⟨Finset.nonempty_iff_ne_empty.mpr hW, rfl, fun i hi => by simp [hcount, hi], ?_⟩
      intro j hj hj'
      let n := if j ≤ p then j else j + (loosePointList x).length
      have hn : 0 < n ∧ n < B.length := by
        rw [he, length_blockWord]
        dsimp [n]
        split <;> omega
      have hopen : ∃ i ∈ S, (B.take n).count (.photon i) = 1 := by
        simpa [AllClosed] using hB.2.2 n hn.1 hn.2
      obtain ⟨i, hi, h⟩ := hopen
      have hn' : (if n ≤ p then n else n - (loosePointList x).length) = j := by
        dsimp [n]
        split <;> rename_i hh
        · simp
        · rw [ite_eq_right (by omega)]
          omega
      rw [he, hard_take hi hx hp, hn'] at h
      exact ⟨i, List.mem_toFinset.mpr
          (List.mem_of_mem_take (List.count_pos_iff.mp (by rw [h]; decide))), h⟩
    refine ⟨W, w, x, p, Or.inr hw, hs, hx, ?_, he⟩
    cases x with
    | none => exact ⟨hw.1, hnone rfl⟩
    | some y => simpa [IsSlot, hW, ← IsCore.length (Or.inr hw)] using hp' (by rfl)

/-! ### The state at the end of the first block -/

/-- The photon that opens in the block: the loose point is its first end. -/
def newPhotons (O : Finset Photon) (x : Option (Point 4)) : Finset Photon :=
  match x with
  | some (.photon i) => if i ∈ O then ∅ else {i}
  | _ => ∅

/-- The photons that are open behind the block. -/
def openBehind (O : Finset Photon) (x : Option (Point 4)) : Finset Photon :=
  match x with
  | some (.photon i) => if i ∈ O then O.erase i else insert i O
  | _ => O

/-- The external vertex, or the transfer point, is still to come behind the block. -/
def isStillOpen (q : Bool) (z : Point 4) (x : Option (Point 4)) : Bool :=
  if x = some z then false else q

/-- The number of the ends of a photon that are still to come: one if it is open, two if it is in
`U`. -/
def endsLeft (O U : Finset Photon) (i : Photon) : ℕ :=
  if i ∈ O then 1 else if i ∈ U then 2 else 0

/-- The members of `newPhotons`. -/
private theorem mem_newPhotons (O : Finset Photon) (x : Option (Point 4)) (i : Photon) :
    i ∈ newPhotons O x ↔ x = some (.photon i) ∧ i ∉ O := by
  cases x with
  | none => simp [newPhotons]
  | some y =>
    cases y <;> simp [newPhotons]
    next j =>
      by_cases h : i = j
      · subst j
        by_cases ho : i ∈ O <;> simp [ho]
      · by_cases ho : j ∈ O <;> simp [ho, h, Ne.symm h]

/-- The members of `openBehind`. -/
private theorem mem_openBehind (O : Finset Photon) (x : Option (Point 4)) (i : Photon) :
    i ∈ openBehind O x ↔ if x = some (.photon i) then i ∉ O else i ∈ O := by
  cases x with
  | none => simp [openBehind]
  | some y =>
    cases y <;> simp [openBehind]
    next j =>
      by_cases h : i = j
      · subst j
        by_cases ho : i ∈ O <;> simp [ho]
      · by_cases ho : j ∈ O <;> simp [ho, h, Ne.symm h]

/-- The number of a point in the list with the loose point. -/
theorem count_loosePointList (x : Option (Point 4)) (y : Point 4) :
    (loosePointList x).count y = if x = some y then 1 else 0 := by
  cases x <;> simp [List.count_cons]

/-- The photon that opens is not hard. -/
theorem disjoint_newPhotons {S W O : Finset Photon} {x : Option (Point 4)}
    (hs : W ⊆ S) (hx : IsSlowPoint S x) : Disjoint W (newPhotons O x) := by
  refine Finset.disjoint_left.mpr (fun i hi hf => ?_)
  obtain ⟨rfl, _⟩ := (mem_newPhotons O x i).mp hf
  exact hx _ (by simp) (isHardPoint_photon.mpr (hs hi))

/-- The number of the ends of a photon in the block. -/
private theorem count_block_photon {W : Finset Photon} {w : List Photon} (hw : IsCore W w)
    (x : Option (Point 4)) (p : ℕ) (i : Photon) :
    (blockWord w x p).count (.photon i) =
      (if i ∈ W then 2 else 0) + (if x = some (.photon i) then 1 else 0) := by
  rw [count_blockWord, count_photon_map, (IsCore.count hw).2, count_loosePointList]

/-- The photons of the block that are not open before it belong to the word. -/
theorem photons_subset {O U W : Finset Photon} {w : List Photon} {x : Option (Point 4)} {p : ℕ}
    {v : PhotonWord} (hw : IsCore W w)
    (hcnt : ∀ i, (blockWord w x p ++ v).count (.photon i) = endsLeft O U i) :
    W ∪ newPhotons O x ⊆ U := by
  intro i hi
  have h := hcnt i
  rw [List.count_append, count_block_photon hw] at h
  rcases Finset.mem_union.mp hi with hW | hF
  · rw [ite_eq_left hW] at h
    by_contra hi
    by_cases ho : i ∈ O <;> simp [endsLeft, ho, hi] at h
    omega
  · obtain ⟨hp, ho⟩ := (mem_newPhotons O x i).mp hF
    by_contra hi
    simp [endsLeft, hp, ho, hi] at h

/-- The cases for one photon and the first block: `h` it is a hard photon of the block, `x` it is
the loose point, `o` it is open before the block, `o'` it is open behind it, `u` both ends are in
the word, `r` both ends are behind the block; `n` is the number of its ends in the block. -/
private inductive PhotonStep (h x o o' u r : Prop) (n : ℕ) : Prop
  | hard : h → ¬ x → ¬ o → ¬ o' → u → ¬ r → n = 2 → PhotonStep h x o o' u r n
  | close : ¬ h → x → o → ¬ o' → ¬ u → ¬ r → n = 1 → PhotonStep h x o o' u r n
  | openEnd : ¬ h → x → ¬ o → o' → u → ¬ r → n = 1 → PhotonStep h x o o' u r n
  | stay : ¬ h → ¬ x → (o ↔ o') → (u ↔ r) → n = 0 → PhotonStep h x o o' u r n

/-- Every photon is in one of these cases. -/
private theorem photonStep {S O W R : Finset Photon} {w : List Photon} {x : Option (Point 4)}
    {p : ℕ} (hw : IsCore W w) (hs : W ⊆ S) (hx : IsSlowPoint S x)
    (hO : Disjoint O (W ∪ newPhotons O x ∪ R)) (hR : Disjoint (W ∪ newPhotons O x) R) (i : Photon) :
    PhotonStep (i ∈ W) (x = some (.photon i)) (i ∈ O) (i ∈ openBehind O x)
      (i ∈ W ∪ newPhotons O x ∪ R) (i ∈ R) ((blockWord w x p).count (.photon i)) := by
  have ho : i ∈ O → i ∉ W ∪ newPhotons O x ∪ R := fun hi => Finset.disjoint_left.mp hO hi
  have hr : i ∈ W ∪ newPhotons O x → i ∉ R := fun hi => Finset.disjoint_left.mp hR hi
  rw [count_block_photon hw]
  by_cases hW : i ∈ W
  · have hu : i ∈ W ∪ newPhotons O x ∪ R :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hW)
    have hnot : x ≠ some (.photon i) := fun eq =>
        (eq ▸ hx) _ (by simp) (isHardPoint_photon.mpr (hs hW))
    exact .hard hW hnot (fun h => ho h hu)
      (by simpa [mem_openBehind, hnot] using fun h => ho h hu) hu
      (hr (Finset.mem_union_left _ hW)) (by simp [hW, hnot])
  · by_cases hp : x = some (.photon i)
    · by_cases hO' : i ∈ O
      · have hu : i ∉ W ∪ newPhotons O x ∪ R := ho hO'
        exact .close hW hp hO' (by simp [mem_openBehind, hp, hO']) hu
          (fun h => hu (Finset.mem_union_right _ h)) (by simp [hW, hp])
      · have hF : i ∈ newPhotons O x := (mem_newPhotons O x i).mpr ⟨hp, hO'⟩
        have hWF : i ∈ W ∪ newPhotons O x := Finset.mem_union_right _ hF
        exact .openEnd hW hp hO' (by simp [mem_openBehind, hp, hO'])
          (Finset.mem_union_left _ hWF) (hr hWF) (by simp [hW, hp])
    · exact .stay hW hp (by simp [mem_openBehind, hp]) (by simp [hW, mem_newPhotons, hp])
        (by simp [hW, hp])

/-- The number of the ends in the word is the number in the block and the number behind it. -/
private theorem photon_count_step {h x o o' u r : Prop} [Decidable o] [Decidable o']
    [Decidable u] [Decidable r] {n : ℕ} (tr : PhotonStep h x o o' u r n) :
    n + (if o' then 1 else if r then 2 else 0) = (if o then 1 else if u then 2 else 0) := by
  cases tr <;> simp_all

/-- A photon is open after more points of the word exactly if it is open there in the rest. -/
private theorem photon_open_step {h x o o' u r : Prop} {n : ℕ}
    (tr : PhotonStep h x o o' u r n) (k : ℕ) :
    (o ∧ n + k = 0 ∨ u ∧ n + k = 1) ↔ (o' ∧ k = 0 ∨ r ∧ k = 1) := by
  cases tr <;> simp_all
  omega

/-- A photon that is open behind the block does not have both ends there. -/
private theorem photon_disjoint_step {h x o o' u r : Prop} {n : ℕ}
    (tr : PhotonStep h x o o' u r n) (ho : o → ¬ u) : o' → ¬ r := by
  cases tr <;> simp_all

/-- The conditions of the first block on the sides of the photons. -/
def HasBlockSides (c : Sides) (a : Side) (q : Bool) (O W : Finset Photon)
    (w : List Photon) (x : Option (Point 4)) (p : ℕ) : Prop :=
  ∀ i, (i ∈ W → c i = if x = some .external then sidesAt w p i else currentSide a q) ∧
    (x = some .external → i ∈ O → c i = Side.crossing) ∧
    (x = some (.photon i) → if i ∈ O then (q = true → c i = Side.before)
      else c i = currentSide a q ∨ (q = true ∧ c i = Side.crossing))

/-- The conditions of a word on the sides of the photons, if the points `pre` stand before the
external vertex. -/
private def HasWordSides (c : Sides) (a : Side) (q : Bool) (O U : Finset Photon)
    (pre : PhotonWord) : Prop :=
  ∀ i, (i ∈ U → c i = if q then
    (if pre.count (.photon i) = 0 then a else if pre.count (.photon i) =
      1 then Side.crossing else Side.before) else a) ∧
    (i ∈ O → q = true → c i = if pre.count (.photon i) = 0 then Side.crossing else Side.before)

/-- The conditions for one photon, if the external vertex is not in the block. -/
private theorem sides_step_without_external {h x o o' u r : Prop} [Decidable o] {n : ℕ}
    (tr : PhotonStep h x o o' u r n) (a k : Side) (q : Bool) (t : ℕ) :
    ((u → k = if q then (if n + t = 0 then a else if n + t =
      1 then Side.crossing else Side.before) else a) ∧
     (o → q = true → k = if n + t = 0 then Side.crossing else Side.before)) ↔
    ((h → k = currentSide a q) ∧ (x → if o then (q = true → k = Side.before)
      else k = currentSide a q ∨ (q = true ∧ k = Side.crossing))) ∧
    ((r → k = if q then (if t = 0 then a else if t =
      1 then Side.crossing else Side.before) else a) ∧
     (o' → q = true → k = if t = 0 then Side.crossing else Side.before)) := by
  cases tr <;> cases q <;> cases t <;> simp_all [currentSide]
  all_goals (split <;> (try simp_all); first | tauto | omega)

/-- The conditions of the word are those of the first block and those of the rest. -/
private theorem sides_split {S O W R : Finset Photon} {w : List Photon} {x : Option (Point 4)}
    {p : ℕ} (c : Sides) (a : Side) (q : Bool) (v : PhotonWord) (hw : IsCore W w) (hs : W ⊆ S)
    (hx : IsSlowPoint S x) (hO : Disjoint O (W ∪ newPhotons O x ∪ R))
    (hR : Disjoint (W ∪ newPhotons O x) R) (ha : q = true → a = Side.after)
    (hq : x = some .external → q = true) :
    HasWordSides c a q O (W ∪ newPhotons O x ∪ R) (beforeVertex (blockWord w x p ++ v)) ↔
      HasBlockSides c a q O W w x p ∧
          HasWordSides c a (isStillOpen q .external x) (openBehind O x) R (beforeVertex v) := by
  unfold HasWordSides HasBlockSides
  rw [← forall_and, beforeVertex_blockWord]
  apply forall_congr'
  intro i
  have tr := photonStep (p := p) hw hs hx hO hR i
  by_cases h : x = some .external
  · obtain rfl := h
    obtain rfl := hq rfl
    obtain rfl := ha rfl
    have hzero (hi : i ∉ W) : (w.take p).count i = 0 := by
      apply List.count_eq_zero.mpr
      exact fun hm => hi ((IsCore.count hw).1 ▸ List.mem_toFinset.mpr (List.mem_of_mem_take hm))
    cases tr with
    | hard hW _ ho ho' hu hr _ =>
      simp only [hW, ho, ho', hu, hr, count_photon_map, isStillOpen, sidesAt, true_and,
          false_implies,
        eq_self, ite_eq_left, Bool.false_eq_true, and_true]
      cases (w.take p).count i with
      | zero => simp
      | succ j => cases j <;> simp
    | stay hW _ ho hu _ =>
      simp [-List.map_take, hW, hzero hW, newPhotons, openBehind, isStillOpen, and_comm]
    | close _ hx' => cases hx'
    | openEnd _ hx' => cases hx'
  · simpa [h, isStillOpen, List.count_append] using
      (sides_step_without_external tr a (c i) q ((beforeVertex v).count (.photon i)))

/-- **A word behind a cut is a block and a word behind the next cut.** -/
theorem isRestWord_append {S O W R : Finset Photon} {w : List Photon} {x : Option (Point 4)} {p : ℕ}
    (c : Sides) (a : Side) (b q κ : Bool) (v : PhotonWord)
    (hw : IsCore W w) (hs : W ⊆ S) (hx : IsSlowPoint S x) (hp : IsSlot W x p)
    (hOS : Disjoint O S) (hO : Disjoint O (W ∪ newPhotons O x ∪ R))
    (hR : Disjoint (W ∪ newPhotons O x) R) (hb : b = true → O = ∅)
    (hstart : b = true ∨ O.Nonempty) (ha : q = true → a = Side.after) :
    IsRestWord c a b O q κ (W ∪ newPhotons O x ∪ R) (blockWord w x p ++ v) ↔
      (b = true → W.Nonempty ∨ (newPhotons O x).Nonempty) ∧
      (x = some .external → q = true) ∧ (x = some .transfer → κ = true) ∧
      HasBlockSides c a q O W w x p ∧
      IsRestWord c a false (openBehind O x) (isStillOpen q .external x) (isStillOpen κ .transfer x)
      R v := by
  let B := blockWord w x p
  let U := W ∪ newPhotons O x ∪ R
  let O' := openBehind O x
  have tr (i : Photon) := photonStep (p := p) hw hs hx hO hR i
  have counts (i : Photon) : (B ++ v).count (.photon i) = endsLeft O U i ↔
      v.count (.photon i) = endsLeft O' R i := by
    have h : B.count (.photon i) + endsLeft O' R i = endsLeft O U i := photon_count_step (tr i)
    rw [List.count_append, ← h, Nat.add_left_cancel_iff]
  have hcountExternal : (B ++ v).count .external = (if q then 1 else 0) ↔
      (x = some .external → q = true) ∧ v.count .external =
        (if isStillOpen q .external x then 1 else 0) := by
    cases q <;> by_cases h : x = some .external <;>
      simp [B, List.count_append, count_blockWord, count_loosePointList, isStillOpen, h]
  have hcountTransfer : (B ++ v).count .transfer = (if κ then 1 else 0) ↔
      (x = some .transfer → κ = true) ∧ v.count .transfer =
        (if isStillOpen κ .transfer x then 1 else 0) := by
    cases κ <;> by_cases h : x = some .transfer <;>
      simp [B, List.count_append, count_blockWord, count_loosePointList, isStillOpen, h]
  have tail_disjoint : Disjoint O' R :=
    Finset.disjoint_left.mpr (fun i =>
        photon_disjoint_step (tr i) (fun hi => Finset.disjoint_left.mp hO hi))
  have open_shift (u : PhotonWord) : openAfter O U (B ++ u) = openAfter O' R u := by
    ext i
    simpa only [openAfter, B, U, O', Finset.mem_union, Finset.mem_filter, List.count_append] using
      photon_open_step (tr i) (u.count (.photon i))
  have hbPos := (isFirstBlock_blockWord hw hs hx hp).1
  have nB : 0 < B.length := List.length_pos_iff.mpr hbPos
  have prefix_iff (hc : ∀ i, (B ++ v).count (.photon i) = endsLeft O U i) :
      (∀ n < (B ++ v).length, (b = true → 0 < n) → (openAfter O U ((B ++ v).take n)).Nonempty) ↔
      (∀ n < v.length, (openAfter O' R (v.take n)).Nonempty) := by
    constructor
    · intro h n hn
      have he := h (B.length + n) (by simp; omega) (by omega)
      simpa [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), open_shift] using he
    · intro h n hn hn'
      by_cases hnB : B.length ≤ n
      · rw [List.take_append, List.take_of_length_le hnB, open_shift]
        exact h _ (by simp at hn; omega)
      · rw [List.take_append_of_le_length (Nat.le_of_lt (Nat.lt_of_not_ge hnB))]
        by_cases hz : n = 0
        · subst n
          have hne := hstart.resolve_left (fun ht => Nat.lt_irrefl 0 (hn' ht))
          simpa [openAfter] using hne
        · have hopen : ∃ i ∈ S, (B.take n).count (.photon i) = 1 := by
            simpa [AllClosed] using (isFirstBlock_blockWord hw hs hx hp).2.2 n
                (Nat.pos_of_ne_zero hz)
              (Nat.lt_of_not_ge hnB)
          obtain ⟨i, hi, he⟩ := hopen
          have niO : i ∉ O := fun h => Finset.disjoint_left.mp hOS h hi
          have hiU : i ∈ U := by
            by_contra niU
            have h := hc i
            have hle := List.Sublist.count_le (a := Point.photon i) (List.take_sublist n B)
            simp only [List.count_append, endsLeft, ite_eq_right niO, ite_eq_right niU] at h
            omega
          exact ⟨i, by simp [openAfter, hiU, he]⟩
  constructor
  · rintro ⟨_, hn, hc, hq, hk, hline, hT, hO'⟩
    obtain ⟨hq', hqv⟩ := hcountExternal.mp hq
    obtain ⟨hk', hkv⟩ := hcountTransfer.mp hk
    have hsides : HasWordSides c a q O U (beforeVertex (B ++ v)) := fun i => ⟨hT i, hO' i⟩
    obtain ⟨hf, hv⟩ := (sides_split c a q v hw hs hx hO hR ha hq').mp hsides
    refine ⟨?_, hq', hk', hf, tail_disjoint, by simp,
      fun i => (counts i).mp (hc i), hqv, hkv, fun n hn _ => (prefix_iff hc).mp hline n hn,
      fun i => (hv i).1, fun i => (hv i).2⟩
    intro hbt
    by_contra! hbad
    have hW := hbad.1
    have hF := hbad.2
    have hBlen : B.length = 1 := by
      have hlen := IsCore.length hw
      cases x with
      | none => exact (hp.1.ne_empty hW).elim
      | some y => simp [B, length_blockWord, hlen, hW]
    have hOempty : O' = ∅ := by
      ext i
      have ho := hb hbt
      have hph : x ≠ some (.photon i) := fun h => by
        have ht : i ∈ newPhotons O x := (mem_newPhotons O x i).mpr ⟨h, by simp [ho]⟩
        simp [hF] at ht
      simp [O', mem_openBehind, hph, ho]
    obtain ⟨i, hi⟩ := hn hbt
    have hlen : B.length < (B ++ v).length := by
      have h := hc i
      have le := List.count_le_length (a := Point.photon i) (l := B ++ v)
      rw [ite_eq_right (show i ∉ O by simp [hb hbt]), ite_eq_left hi] at h
      change (B ++ v).count (.photon i) = 2 at h
      omega
    have hg := hline B.length hlen (fun _ => nB)
    rw [List.take_append_length, ← List.append_nil B, open_shift, hOempty] at hg
    simp [openAfter] at hg
  · rintro ⟨hbegin, hq', hk', hf, _, _, hc, hqv, hkv, hline, hT, hO'⟩
    have hcnt : ∀ i, (B ++ v).count (.photon i) = endsLeft O U i := fun i => (counts i).mpr (hc i)
    have hv : HasWordSides c a (isStillOpen q .external x) O' R (beforeVertex v) :=
        fun i => ⟨hT i, hO' i⟩
    have hsides := (sides_split c a q v hw hs hx hO hR ha hq').mpr ⟨hf, hv⟩
    refine ⟨hO, ?_, hcnt, hcountExternal.mpr ⟨hq', hqv⟩, hcountTransfer.mpr ⟨hk', hkv⟩,
      (prefix_iff hcnt).mpr (fun n hn => hline n hn (by simp)),
      fun i => (hsides i).1, fun i => (hsides i).2⟩
    intro hbt
    rcases hbegin hbt with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, Finset.mem_union_left _ (Finset.mem_union_left _ hi)⟩
    · exact ⟨i, Finset.mem_union_left _ (Finset.mem_union_right _ hi)⟩

/-! ### Series products and word weights -/

/-- The series that is `1` for the photons `U`. -/
private def basis (U : Finset Photon) : Series := fun T => if T = U then 1 else 0

/-- A product with this series takes the photons `U` away. -/
private theorem mul_basis (U : Finset Photon) (f : Series) (T : Finset Photon) :
    Series.mul (basis U) f T = if U ⊆ T then f (T \ U) else 0 := by
  by_cases h : U ⊆ T
  · rw [ite_eq_left h, Series.mul, Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr h)]
    · simp [basis]
    · intro R _ hR
      simp [basis, hR]
  · rw [ite_eq_right h, Series.mul]
    exact Finset.sum_eq_zero fun R hR => by
      have hne : R ≠ U := fun e => h (e ▸ Finset.mem_powerset.mp hR)
      simp [basis, hne]

/-- A product with the series of one photon takes this photon away. -/
theorem single_mul_apply_sdiff (i : Photon) (f : Series) (T : Finset Photon) :
    Series.mul (Series.single i) f T = if {i} ⊆ T then f (T \ {i}) else 0 :=
  mul_basis {i} f T

/-- The sum of the series `f U`, where the photons of `U` are taken away. -/
def sumOverParts (f : Finset Photon → Series) : Series := fun T => ∑ U ∈ T.powerset, f U (T \ U)

/-- This sum with the series `basis U`. -/
private theorem sumOverParts_eq_sum_basis (f : Finset Photon → Series) :
    sumOverParts f = ∑ U ∈ Finset.univ.powerset, Series.mul (basis U) (f U) := by
  funext T
  simp only [sumOverParts, Finset.sum_apply, mul_basis, ← Finset.sum_filter]
  congr 1
  ext U
  simp

/-- A common factor can be taken out of the sum. -/
theorem sumOverParts_mul (m : Series) (f : Finset Photon → Series) :
    sumOverParts (fun R => Series.mul m (f R)) = Series.mul m (sumOverParts f) := by
  rw [sumOverParts_eq_sum_basis, sumOverParts_eq_sum_basis f, Series.mul_sum]
  exact Finset.sum_congr rfl fun R _ => by rw [← Series.mul_assoc, Series.mul_comm (basis R) m,
      Series.mul_assoc]

/-- If the factors have no terms with fewer than `m` and `n` photons, the product has none with
fewer than `m + n`. -/
private theorem mul_eq_zero_of_card_lt {f g : Series} {j k : ℕ}
    (hf : ∀ U, U.card < j → f U = 0) (hg : ∀ U, U.card < k → g U = 0)
    {T : Finset Photon} (ht : T.card < j + k) : Series.mul f g T = 0 := by
  apply Finset.sum_eq_zero
  intro U hU
  have hcard := Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)
  have hle := Finset.card_le_card (Finset.mem_powerset.mp hU)
  by_cases hu : U.card < j
  · simp [hf U hu]
  · simp [hg (T \ U) (by omega)]

/-- The mass shifts of the units have no term with fewer photons than units. -/
private theorem unitMasses_eq_zero_of_card_lt {m : Side → Series} (hm : ∀ k, m k ∅ = 0)
    (a : Side) (q : Bool) (v : PhotonWord) (T : Finset Photon) (h : T.card < v.count .unit) :
    unitMasses m a q v T = 0 := by
  cases q with
  | false => exact pow_eq_zero_of_card_lt (hm a) _ _ h
  | true =>
    have hle : (beforeVertex v).count .unit ≤ v.count .unit :=
      List.Sublist.count_le .unit (List.takeWhile_sublist _ (l := v))
    apply mul_eq_zero_of_card_lt (pow_eq_zero_of_card_lt (hm Side.before) _)
        (pow_eq_zero_of_card_lt (hm a) _)
    omega

/-- The contribution of one word to `restSum`. -/
def wordWeight (D : BlockNumbers) (S : Finset Photon) (a : Side) (m : Side → Series) (q : Bool)
    (V : PhotonWord → ℂ) (v : PhotonWord) (L : Finset Photon) : ℂ :=
  transferSign q v * contractBlocks D S V (blocksFrom S [] [] v) * unitMasses m a q v L

/-- The number of the points of a word, by kinds of points. -/
private theorem length_count (v : PhotonWord) :
    v.length = (∑ i : Photon, v.count (.photon i)) + v.count .external + v.count .transfer +
        v.count .unit := by
  induction v with
  | nil => simp
  | cons y v ih =>
    cases y <;> simp [List.count_cons, Finset.sum_add_distrib, ih, Nat.add_assoc] <;> omega

/-- In a word behind a cut each photon occurs at most twice. -/
theorem count_photon_le_two {c : Sides} {a : Side} {b q κ : Bool} {O U : Finset Photon}
    {v : PhotonWord} (h : IsRestWord c a b O q κ U v) (i : Photon) : v.count (.photon i) ≤ 2 := by
  rw [h.2.2.1]
  split <;> [decide; split <;> decide]

/-- Words with more than 14 points do not contribute. -/
theorem length_le_of_wordWeight_ne_zero {D : BlockNumbers} {S : Finset Photon} {c : Sides}
    {a : Side} {m : Side → Series} {b q κ : Bool} {O U L : Finset Photon} {v : PhotonWord}
    {V : PhotonWord → ℂ} (hm : ∀ k, m k ∅ = 0) (h : IsRestWord c a b O q κ U v)
    (hne : wordWeight D S a m q V v L ≠ 0) : v.length ≤ 14 := by
  have hU : v.count .unit ≤ L.card := by
    by_contra! hlt
    exact hne (by simp [wordWeight, unitMasses_eq_zero_of_card_lt hm a q v L hlt])
  have hL : L.card ≤ 4 := by simpa using Finset.card_le_univ L
  have hsum : ∑ i : Photon, v.count (.photon i) ≤ 8 := by
    exact (Finset.sum_le_sum (fun i _ => count_photon_le_two h i)).trans (by simp)
  have hP := h.2.2.2.1
  have hK := h.2.2.2.2.1
  rw [length_count]
  cases q <;> cases κ <;> simp at hP hK <;> omega

/-- At the beginning, or if a photon is open, the word is not empty. -/
theorem ne_nil_of_isRestWord {c : Sides} {a : Side} {b q κ : Bool} {O U : Finset Photon}
    {v : PhotonWord} (h : IsRestWord c a b O q κ U v) (hstart : b = true ∨ O.Nonempty) :
    v ≠ [] := by
  rintro rfl
  rcases hstart with hbt | ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := h.2.1 hbt
    have he := h.2.2.1 i
    by_cases h' : i ∈ O <;> simp [hi, h'] at he
  · simpa [hi] using h.2.2.1 i

/-- If no photon is open behind a cut and the external vertex is still to come, there is no word. -/
theorem restSum_external_eq_zero {D : BlockNumbers} {S : Finset Photon} {c : Sides} {a : Side}
    {m : Side → Series} {κ : Bool} {V : PhotonWord → ℂ} :
    restSum D S c a m false ∅ true κ V = 0 := by
  funext T
  unfold restSum
  generalize wordsUpTo 14 = s
  apply Finset.sum_eq_zero
  intro U _
  apply Finset.sum_eq_zero
  intro v hv
  have h : IsRestWord c a false ∅ true κ U v := (Finset.mem_filter.mp hv).2
  cases v with
  | nil =>
    have hp := h.2.2.2.1
    change 0 = 1 at hp
    omega
  | cons x v =>
    have he := h.2.2.2.2.2.1 0 (by simp) (by simp)
    simp [openAfter] at he

/-- A block with two or more loose points has the value zero. -/
theorem contractBlocks_eq_zero_of_loosePoints {D : BlockNumbers} {S : Finset Photon}
    {V : PhotonWord → ℂ} {B : PhotonWord} {bs : List PhotonWord}
    (h : 1 < (loosePoints S B).length) : contractBlocks D S V (B :: bs) = 0 := by
  have hle : (loosePoints S B).length ≤ B.length := List.length_filter_le _ _
  have hne : B.length ≠ 1 := by omega
  rw [contractBlocks, blockReplacements, ite_eq_right hne]
  cases hl : loosePoints S B with
  | nil => simp [hl] at h
  | cons x R =>
    cases R with
    | nil => simp [hl] at h
    | cons y R => cases x <;> rfl

/-- The factor of the transfer point, if it is the loose point of the first block. -/
def blockSign (q : Bool) (x : Option (Point 4)) : ℂ :=
  if x = some .transfer then (if q then -1 / 2 else 1 / 2) else 1

/-- The factor of the transfer point in a word that begins with the block. -/
theorem transferSign_blockWord (w : List Photon) (x : Option (Point 4)) (p : ℕ) (v : PhotonWord)
    (q κ : Bool) (hk : v.count .transfer = (if isStillOpen κ .transfer x then 1 else 0)) :
    transferSign q (blockWord w x p ++ v) =
      blockSign q x * transferSign (isStillOpen q .external x) v := by
  have hmem : ∀ u : PhotonWord, Point.transfer ∈ u ↔ 0 < u.count .transfer :=
      fun _ => List.count_pos_iff.symm
  by_cases hx : x = some .transfer
  · simp only [isStillOpen, hx, ite_true, Bool.false_eq_true, ite_false] at hk
    simp [transferSign, blockSign, hx, beforeVertex_blockWord, hmem, count_blockWord, hk,
        -List.count_pos_iff]
  · by_cases hp : x = some .external
    · simp [transferSign, blockSign, isStillOpen, hp, beforeVertex_blockWord, hmem, count_blockWord,
          -List.map_take,
        -List.count_pos_iff]
    · simp [transferSign, blockSign, isStillOpen, hx, hp, beforeVertex_blockWord, hmem,
          count_blockWord, count_loosePointList,
        -List.map_take, -List.count_pos_iff]

/-- The mass shifts of the units in a word that begins with the block. -/
theorem unitMasses_blockWord (m : Side → Series) (a : Side) (q : Bool) (w : List Photon)
    (x : Option (Point 4)) (p : ℕ) (v : PhotonWord) :
    unitMasses m a q (blockWord w x p ++ v) =
      if x = some .unit then Series.mul (m (currentSide a q))
          (unitMasses m a (isStillOpen q .external x) v)
      else unitMasses m a (isStillOpen q .external x) v := by
  cases q <;> by_cases hp : x = some .external <;> by_cases hu : x = some .unit <;>
    simp_all [unitMasses, beforeVertex_blockWord, List.count_append, count_blockWord,
        count_loosePointList,
      isStillOpen, currentSide, Nat.one_add, -List.map_take, Series.pow, Series.mul_assoc]

/-- The replacements of the block with their factors. -/
def blockCoefficients (D : BlockNumbers) (W : Finset Photon) (w : List Photon)
    (x : Option (Point 4)) (p : ℕ) :
    List (ℂ × PhotonWord) :=
  if W = ∅ then [(1, loosePointList x)]
  else match x with
    | none => [(sumOverLines D.a w, []), (sumOverLines D.a w + sumOverLines D.b w, [.unit])]
    | some .unit => [(D.g w (p - 1), [.unit])]
    | some y => [(D.v w (p - 1), [y])]

/-- These are the replacements in `blockReplacements`. -/
theorem blockReplacements_blockWord {D : BlockNumbers} {S W : Finset Photon} {w : List Photon}
    {x : Option (Point 4)} {p : ℕ} (hw : IsCore W w) (hs : W ⊆ S) (hx : IsSlowPoint S x)
    (hp : IsSlot W x p) :
    blockReplacements D S (blockWord w x p) = blockCoefficients D W w x p := by
  have hlen := IsCore.length hw
  have ⟨hf, hl, hpos⟩ := hardNames_blockWord hw hs hx (IsSlot.le_length hw hp)
  by_cases he : W = ∅
  · have hw' : w = [] := List.length_eq_zero_iff.mp (by simp [hlen, he])
    cases x with
    | none => exact (hp.1.ne_empty he).elim
    | some y => simp [blockReplacements, blockCoefficients, hw', he, blockWord]
  · have hcard := (Finset.nonempty_iff_ne_empty.mpr he).card_pos
    have hlong : (blockWord w x p).length ≠ 1 := by rw [length_blockWord, hlen]; omega
    rw [blockReplacements, ite_eq_right hlong, hf, hl, blockCoefficients.eq_def, ite_eq_right he]
    cases x with
    | none => rfl
    | some y =>
      rw [loosePosition, hpos rfl]
      cases y <;> rfl

end

end QED.FourLoop.GroupV.Word.FirstBlock

end
