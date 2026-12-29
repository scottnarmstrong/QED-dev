/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TermListSeries
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.Dedup

/-!
# The irreducible words as a list

`wordList N` contains the irreducible words with `N` photons, with letters in the order of their
first occurrence. Every irreducible word with the photons `T` comes from exactly one word of the
list and one choice of names (`sum_irreducibleWords`). So the lists of the self-energy and of the
vertex represent their series.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-! ### Words in first-occurrence order -/

/-- The photons of a word in the order in which they first occur. -/
def firsts (w : List Photon) : List Photon := w.reverse.dedup.reverse

/-- Taking the first occurrences preserves membership. -/
private theorem mem_firsts {w : List Photon} {i : Photon} : i ∈ firsts w ↔ i ∈ w := by
  simp [firsts]

/-- The first occurrences list each photon only once. -/
private theorem firsts_nodup (w : List Photon) : (firsts w).Nodup := by
  simpa [firsts] using List.nodup_dedup w.reverse

/-- Taking first occurrences preserves the set of photons. -/
private theorem firsts_toFinset (w : List Photon) : (firsts w).toFinset = w.toFinset := by
  ext i
  simp only [List.mem_toFinset, mem_firsts]

/-- A letter appended to a word enters the first-occurrence list exactly when it is new. -/
private theorem firsts_snoc (w : List Photon) (i : Photon) :
    firsts (w ++ [i]) = if i ∈ w then firsts w else firsts w ++ [i] := by
  simp only [firsts, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.dedup_cons, List.mem_reverse]
  split <;> simp

/-- Reading a longer prefix can only append to the list of first occurrences. -/
private theorem firsts_prefix (w u : List Photon) : firsts w <+: firsts (w ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u i ih =>
    rw [← List.append_assoc, firsts_snoc]
    split
    · exact ih
    · exact ih.trans (List.prefix_append _ _)

/-- The first `N` labels, in increasing order. -/
def firstPhotons (N : ℕ) : List Photon := (List.finRange 4).take N

/-- Membership in the initial segment is the bound on the label. -/
private theorem mem_letters {N : ℕ} {i : Photon} : i ∈ firstPhotons N ↔ i.val < N := by
  simp only [firstPhotons, List.mem_take_iff_getElem, List.length_finRange, List.getElem_finRange]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (Nat.lt_min.mp hj).1
  · intro hi
    exact ⟨i.val, Nat.lt_min.mpr ⟨hi, i.isLt⟩, Fin.ext rfl⟩

/-- The initial segment has its prescribed length. -/
private theorem letters_length {N : ℕ} (hN : N ≤ 4) : (firstPhotons N).length = N := by
  simp [firstPhotons, Nat.min_eq_left hN]

/-- Increasing the bound by one appends the next letter. -/
private theorem letters_succ {k : ℕ} (hk : k < 4) :
    firstPhotons (k + 1) = firstPhotons k ++ [⟨k, hk⟩] := by
  unfold firstPhotons
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_finRange]
  rfl

/-- The initial segment is the list of values of the natural inclusion. -/
private theorem letters_ofFn {N : ℕ} (hN : N ≤ 4) :
    firstPhotons N = List.ofFn (Fin.castLEEmb hN : Fin N → Photon) := by
  apply List.ext_getElem
  · simp [letters_length hN]
  · intro j hj hj'
    apply Fin.ext
    simp [firstPhotons, List.getElem_take, List.getElem_ofFn]

/-- The finite image of an embedding is the set of photons of its list of values. -/
private theorem toFinset_ofFn_names {N : ℕ} (β : Fin N ↪ Photon) :
    (List.ofFn β).toFinset = Finset.univ.map β := by
  ext i
  simp [List.mem_ofFn]

/-- The set of photons of an unnamed word of size `N`. -/
def firstPhotonSet (N : ℕ) : Finset Photon := (firstPhotons N).toFinset

/-- There are exactly `N` tags among the first `N` labels. -/
private theorem card_firstPhotonSet {N : ℕ} (hN : N ≤ 4) : (firstPhotonSet N).card = N := by
  rw [firstPhotonSet, letters_ofFn hN, toFinset_ofFn_names, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- A proper word has two endpoints for each of its tags. -/
private theorem proper_length {T : Finset Photon} {w : List Photon} (hw : IsIrreducibleWord T w) :
    w.length = 2 * T.card := by
  rw [← List.sum_toFinset_count_eq_length w, hw.2.1]
  calc
    _ = ∑ _ ∈ T, (2 : ℕ) := Finset.sum_congr rfl fun i hi => hw.2.2.1 i hi
    _ = 2 * T.card := by simp [Nat.mul_comm]

/-- The executable tests for first-occurrence order, multiplicities and interior cuts. -/
private def canonicalCheck (N : ℕ) (w : List Photon) : Bool :=
  (firsts w == firstPhotons N) &&
  (firstPhotons N).all (fun i => w.count i == 2) &&
  (List.range (w.length - 1)).all
    (fun j => (firstPhotons N).any fun i => (w.take (j + 1)).count i == 1)

/-- Kernel evaluation verifies the tests and absence of duplicates on all supported rows. -/
private theorem words_checked (N : ℕ) (hN : N ≤ 4) :
    (wordList N).Nodup ∧ (wordList N).all (canonicalCheck N) = true := by
  interval_cases N <;> decide +kernel

/-- Every generated word is proper and has the prescribed first-occurrence order. -/
theorem wordList_sound {N : ℕ} {w : List Photon} (hN : N ≤ 4) (hw : w ∈ wordList N) :
    IsIrreducibleWord (firstPhotonSet N) w ∧ firsts w = firstPhotons N := by
  have hpos : 0 < N := by
    by_contra! h
    have he : N = 0 := by omega
    simp [he, wordList] at hw
  have ht : (firstPhotonSet N).Nonempty := by
    rw [← Finset.card_pos, card_firstPhotonSet hN]
    exact hpos
  have hc := List.all_eq_true.mp (words_checked N hN).2 w hw
  simp only [canonicalCheck, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hfirst, hcount⟩, hcuts⟩ := hc
  refine ⟨⟨ht, ?_, ?_, ?_⟩, hfirst⟩
  · rw [← firsts_toFinset w, hfirst, firstPhotonSet]
  · intro i hi
    exact beq_iff_eq.mp (List.all_eq_true.mp hcount i (List.mem_toFinset.mp hi))
  · intro j hj hlt
    have hm : j - 1 ∈ List.range (w.length - 1) := List.mem_range.mpr (by omega)
    obtain ⟨i, hi, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcuts (j - 1) hm)
    have he : j - 1 + 1 = j := by omega
    exact ⟨i, List.mem_toFinset.mpr hi, by simpa only [he, beq_iff_eq] using h⟩

/-- The open list contains exactly the photons with one endpoint in the prefix. -/
def OpenState (v o : List Photon) : Prop :=
  o.Nodup ∧ ∀ i, i ∈ o ↔ v.count i = 1

/-- A first occurrence adds a photon to the open list. -/
theorem OpenState.first {v o : List Photon} {i : Photon} (h : OpenState v o) (hi : i ∉ v) :
    OpenState (v ++ [i]) (o ++ [i]) := by
  have hi0 := List.count_eq_zero.mpr hi
  have hnot : i ∉ o := by simp [h.2 i, hi0]
  refine ⟨h.1.append (by simp) (by simpa using hnot), ?_⟩
  intro a
  by_cases he : a = i
  · subst a
    simp [List.count_append, hi0]
  · simp [List.count_append, h.2 a, he, Ne.symm he]

/-- A second occurrence erases a photon from the open list. -/
private theorem OpenState.second {v o : List Photon} {i : Photon} (h : OpenState v o)
    (hi : v.count i = 1) : OpenState (v ++ [i]) (o.erase i) := by
  refine ⟨(List.erase_sublist (a := i) (l := o)).nodup h.1, ?_⟩
  intro a
  rw [h.1.mem_erase_iff]
  by_cases he : a = i
  · subst a
    simp [List.count_append, hi]
  · simp [List.count_append, h.2 a, he, Ne.symm he]

/-- The first new letter after a prefix is exactly its next unused label. -/
private theorem next_label {N k : ℕ} {v u : List Photon} {i : Photon} (hN : N ≤ 4) (hk : k ≤ N)
    (hv : firsts v = firstPhotons k) (hfull : firsts ((v ++ [i]) ++ u) = firstPhotons N)
    (hi : i ∉ v) : k < N ∧ i.val = k := by
  have hp := firsts_prefix (v ++ [i]) u
  rw [hfull, firsts_snoc, ite_eq_right hi, hv] at hp
  have hl := hp.length_le
  have hlen : (firstPhotons k ++ [i]).length = k + 1 := by
    simp [letters_length (hk.trans hN)]
  rw [hlen, letters_length hN] at hl
  have hlt : k < N := by omega
  have ht := List.prefix_iff_eq_take.mp hp
  rw [hlen] at ht
  have htake : (firstPhotons N).take (k + 1) = firstPhotons (k + 1) := by
    simp [firstPhotons, List.take_take, Nat.min_eq_left hl]
  rw [htake, letters_succ (hlt.trans_le hN)] at ht
  exact ⟨hlt, congrArg Fin.val (List.singleton_inj.mp ((List.append_right_inj _).mp ht))⟩

/-- Closing the only open photon is possible only at the final endpoint. -/
private theorem final_close {T : Finset Photon} {v u o : List Photon} {i : Photon}
    (hproper : IsIrreducibleWord T ((v ++ [i]) ++ u)) (ho : OpenState (v ++ [i]) (o.erase i))
    (hi : i ∈ o) (hlen : o.length = 1) : u = [] := by
  by_contra hne
  have hlt : (v ++ [i]).length < ((v ++ [i]) ++ u).length := by
    simpa using List.ne_nil_iff_length_pos.mp hne
  obtain ⟨a, _, ha⟩ := hproper.2.2.2 (v ++ [i]).length (by simp) hlt
  have hmem : a ∈ o.erase i := (ho.2 a).mpr (by simpa only [List.take_left] using ha)
  have hz : (o.erase i).length = 0 := by simp [List.length_erase_of_mem hi, hlen]
  rw [List.length_eq_zero_iff.mp hz] at hmem
  exact List.not_mem_nil hmem

/-- A canonical proper completion follows the generator from every matching prefix. -/
private theorem mem_grow_of_canonical {N : ℕ} (hN : N ≤ 4) {v u o : List Photon} {k : ℕ}
    (hk : k ≤ N) (hprefix : firsts v = firstPhotons k) (ho : OpenState v o)
    (hp : IsIrreducibleWord (firstPhotonSet N) (v ++ u)) (hf : firsts (v ++ u) = firstPhotons N) :
    v ++ u ∈ extendWord N u.length v o k := by
  induction u generalizing v o k with
  | nil =>
    simp only [List.append_nil] at hp hf ⊢
    have hkN : k = N := by
      have hh := congrArg List.length (hprefix.symm.trans hf)
      simpa only [letters_length (hk.trans hN), letters_length hN] using hh
    have he : o = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      have hc := (ho.2 a).mp ha
      have hm := List.count_pos_iff.mp (show 0 < v.count a by omega)
      have ht : a ∈ firstPhotonSet N := hp.2.1 ▸ List.mem_toFinset.mpr hm
      have := hp.2.2.1 a ht
      omega
    simp [extendWord, he, hkN]
  | cons i u ih =>
    have hword : (v ++ [i]) ++ u = v ++ i :: u := by simp
    have hp' : IsIrreducibleWord (firstPhotonSet N) ((v ++ [i]) ++ u) := hword ▸ hp
    have hf' : firsts ((v ++ [i]) ++ u) = firstPhotons N := hword ▸ hf
    rw [List.length_cons, extendWord, List.mem_append]
    by_cases hi : i ∈ v
    · right
      have hmem : i ∈ (v ++ i :: u).toFinset :=
        List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_cons_self ..))
      have hc := hp.2.2.1 i (hp.2.1 ▸ hmem)
      have hpos := List.count_pos_iff.mpr hi
      have hi1 : v.count i = 1 := by
        simp only [List.count_append, List.count_cons_self] at hc
        omega
      have hio := (ho.2 i).mpr hi1
      have hs := ho.second hi1
      have hstep := ih hk (by simp [firsts_snoc, hi, hprefix]) hs hp' hf'
      refine List.mem_flatMap.mpr ⟨i, hio, ?_⟩
      by_cases hl : o.length = 1
      · have hnil := final_close hp' hs hio hl
        simpa [hl, hnil, hword] using hstep
      · simpa [hl, hword] using hstep
    · left
      obtain ⟨hlt, hiVal⟩ := next_label hN hk hprefix hf' hi
      have hk4 := hlt.trans_le hN
      have he : (⟨k, hk4⟩ : Photon) = i := Fin.ext hiVal.symm
      simp only [dite_eq_left hk4, ite_eq_left hlt, he]
      have hfirst : firsts (v ++ [i]) = firstPhotons (k + 1) := by
        rw [firsts_snoc, ite_eq_right hi, hprefix, letters_succ hk4, he]
      rw [← hword]
      exact ih hlt hfirst (ho.first hi) hp' hf'

/-- Every proper word in first-occurrence order is generated. -/
private theorem canonical_complete {N : ℕ} {w : List Photon} (hN : N ≤ 4)
    (hp : IsIrreducibleWord (firstPhotonSet N) w) (hf : firsts w = firstPhotons N) :
        w ∈ wordList N := by
  have hpos := Finset.card_pos.mpr hp.1
  rw [card_firstPhotonSet hN] at hpos
  have hl := proper_length hp
  rw [card_firstPhotonSet hN] at hl
  have h := mem_grow_of_canonical hN (v := []) (u := w) (o := []) (Nat.zero_le N)
    (by simp [firsts, firstPhotons]) (by simp [OpenState]) (by simpa using hp) (by simpa using hf)
  simpa [wordList, Nat.ne_of_gt hpos, hl] using h

/-! ### The correspondence with named words -/

/-- Every letter occurs in the first-occurrence list, so that list bounds its value. -/
private theorem bound_of_firsts {N : ℕ} {w : List Photon} (hf : firsts w = firstPhotons N) :
    ∀ i ∈ w, i.val < N := by
  intro i hi
  apply mem_letters.mp
  rw [← hf]
  exact mem_firsts.mpr hi

/-- A permutation acts on the set of photons of a list by the same permutation. -/
private theorem tags_map_perm (π : Equiv.Perm Photon) (w : List Photon) :
    (w.map π).toFinset = w.toFinset.map π.toEmbedding := by
  ext i
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]

/-- Permuting names preserves all the conditions of a proper word. -/
private theorem proper_map_perm (π : Equiv.Perm Photon) (T : Finset Photon) (w : List Photon) :
    IsIrreducibleWord (T.map π.toEmbedding) (w.map π) ↔ IsIrreducibleWord T w := by
  have hc (u : List Photon) (i : Photon) : (u.map π).count (π i) = u.count i :=
    List.count_map_of_injective u π π.injective i
  have hcut (p : ℕ) :
      (∃ i ∈ T.map π.toEmbedding, ((w.map π).take p).count i = 1) ↔
        ∃ i ∈ T, (w.take p).count i = 1 := by
    rw [Finset.map_eq_image, Finset.exists_mem_image]
    simp only [Equiv.toEmbedding_apply, ← List.map_take, hc]
  simp only [IsIrreducibleWord, Finset.map_nonempty, tags_map_perm, Finset.map_inj,
      Finset.forall_mem_map,
    Equiv.toEmbedding_apply, hc, List.length_map, hcut]

/-- A permutation of the letters commutes with taking first occurrences. -/
private theorem firsts_map_perm (π : Equiv.Perm Photon) (w : List Photon) :
    firsts (w.map π) = (firsts w).map π := by
  rw [firsts, firsts, ← List.map_reverse, List.dedup_map_of_injective π.injective, List.map_reverse]

/-- Every naming of an initial segment extends to a permutation of all four labels. -/
private theorem extend_names {N : ℕ} (hN : N ≤ 4) (β : Fin N ↪ Photon) :
    ∃ π : Equiv.Perm Photon, ∀ i : Photon, i.val < N → π i = extendNames β i := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb hN) β
    (Fin.castLEEmb hN).injective β.injective
  refine ⟨π, fun i hi => ?_⟩
  simpa [extendNames, hi] using hπ ⟨i.val, hi⟩

/-- Naming the initial segment lists the values of the embedding in order. -/
private theorem map_letters_names {N : ℕ} (hN : N ≤ 4) (β : Fin N ↪ Photon) :
    (firstPhotons N).map (extendNames β) = List.ofFn β := by
  rw [letters_ofFn hN, List.map_ofFn]
  congr 1
  funext i
  simp [extendNames, i.isLt]

/-- Applying an extending permutation to the initial segment gives the ordered names. -/
private theorem map_letters_perm {N : ℕ} (hN : N ≤ 4) {β : Fin N ↪ Photon} {π : Equiv.Perm Photon}
    (hπ : ∀ i : Photon, i.val < N → π i = extendNames β i) :
    (firstPhotons N).map π = List.ofFn β := by
  rw [← map_letters_names hN β]
  exact List.map_inj_left.mpr fun i hi => hπ i (mem_letters.mp hi)

/-- The permutation takes the standard set of photons to the image of the naming. -/
private theorem map_firstPhotonSet {N : ℕ} (hN : N ≤ 4) {β : Fin N ↪ Photon} {π : Equiv.Perm Photon}
    (hπ : ∀ i : Photon, i.val < N → π i = extendNames β i) :
    (firstPhotonSet N).map π.toEmbedding = Finset.univ.map β := by
  rw [firstPhotonSet, ← tags_map_perm, map_letters_perm hN hπ, toFinset_ofFn_names]

/-- The set of photons and ordered first occurrences of a generated word with names. -/
private theorem name_generated {T : Finset Photon} {β : Fin T.card ↪ Photon} {w : List Photon}
    (hβ : Finset.univ.map β = T) (hw : w ∈ wordList T.card) :
    IsIrreducibleWord T (w.map (extendNames β)) ∧ firsts (w.map (extendNames β)) = List.ofFn β := by
  have hN := card_le_four T
  obtain ⟨hp, hf⟩ := wordList_sound hN hw
  obtain ⟨π, hπ⟩ := extend_names hN β
  have hmap : w.map π = w.map (extendNames β) :=
    List.map_inj_left.mpr fun i hi => hπ i (bound_of_firsts hf i hi)
  rw [← hmap, firsts_map_perm, hf, map_letters_perm hN hπ]
  refine ⟨?_, rfl⟩
  simpa only [map_firstPhotonSet hN hπ, hβ] using
    (proper_map_perm π (firstPhotonSet T.card) w).mpr hp

/-- A proper word defines an embedding by listing its first occurrences. -/
private theorem firsts_embedding {T : Finset Photon} {u : List Photon} (hu :
    IsIrreducibleWord T u) :
    ∃ β : Fin T.card ↪ Photon, List.ofFn β = firsts u ∧ Finset.univ.map β = T := by
  have hlen : (firsts u).length = T.card := by
    rw [← List.toFinset_card_of_nodup (firsts_nodup u), firsts_toFinset, hu.2.1]
  let β : Fin T.card ↪ Photon :=
    ⟨fun i => (firsts u).get (Fin.cast hlen.symm i),
      (List.nodup_iff_injective_get.mp (firsts_nodup u)).comp (Fin.cast_injective _)⟩
  have hf : List.ofFn β = firsts u :=
    (List.ofFn_congr hlen (firsts u).get).symm.trans (List.ofFn_get _)
  exact ⟨β, hf, by rw [← toFinset_ofFn_names, hf, firsts_toFinset, hu.2.1]⟩

/-- Numbering the first occurrences produces a generated word that renames back to the input. -/
private theorem name_surjective {T : Finset Photon} {u : List Photon} (hu : IsIrreducibleWord T u) :
    ∃ (β : Fin T.card ↪ Photon) (w : List Photon),
      Finset.univ.map β = T ∧ w ∈ wordList T.card ∧ w.map (extendNames β) = u := by
  have hN := card_le_four T
  obtain ⟨β, hfirst, hβ⟩ := firsts_embedding hu
  obtain ⟨π, hπ⟩ := extend_names hN β
  let w := u.map π.symm
  have hmap : w.map π = u := by simp [w, List.map_map, Function.comp_def]
  have hproper : IsIrreducibleWord (firstPhotonSet T.card) w := by
    apply (proper_map_perm π _ _).mp
    simpa only [map_firstPhotonSet hN hπ, hβ, hmap] using hu
  have horder : firsts w = firstPhotons T.card := by
    apply (List.map_inj_right (f := π) fun _ _ he => π.injective he).mp
    rw [← firsts_map_perm, hmap, map_letters_perm hN hπ, hfirst]
  refine ⟨β, w, hβ, canonical_complete hN hproper horder, ?_⟩
  rw [← hmap]
  exact List.map_inj_left.mpr fun i hi => (hπ i (bound_of_firsts horder i hi)).symm

/-- The named word determines both its embedding and its numbered word. -/
private theorem name_injective {T : Finset Photon} {β γ : Fin T.card ↪ Photon} {w v : List Photon}
    (hβ : Finset.univ.map β = T) (hγ : Finset.univ.map γ = T)
    (hw : w ∈ wordList T.card) (hv : v ∈ wordList T.card)
    (he : w.map (extendNames β) = v.map (extendNames γ)) : β = γ ∧ w = v := by
  have hnames : List.ofFn β = List.ofFn γ :=
    (name_generated hβ hw).2.symm.trans
      ((congrArg firsts he).trans (name_generated hγ hv).2)
  have hb : β = γ := DFunLike.coe_injective (List.ofFn_injective hnames)
  subst γ
  have hN := card_le_four T
  obtain ⟨π, hπ⟩ := extend_names hN β
  have hagree {u : List Photon} (hu : u ∈ wordList T.card) : u.map π = u.map (extendNames β) :=
    List.map_inj_left.mpr fun i hi => hπ i (bound_of_firsts (wordList_sound hN hu).2 i hi)
  exact ⟨rfl, (List.map_inj_right fun _ _ e => π.injective e).mp
    ((hagree hw).trans (he.trans (hagree hv).symm))⟩

/-- The images of the finite functions are exactly its proper lists. -/
private theorem mem_proper_image {T : Finset Photon} {u : List Photon} :
    u ∈ (irreducibleWords T).image List.ofFn ↔ IsIrreducibleWord T u := by
  constructor
  · intro hu
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hf).2
  · intro hu
    have hlen := proper_length hu
    let f (i : Fin (2 * T.card)) : Photon := u.get (Fin.cast hlen.symm i)
    have hf : List.ofFn f = u :=
      (List.ofFn_congr hlen u.get).symm.trans (List.ofFn_get u)
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ hu⟩, hf⟩

/-- **The words of the list** have two letters for each photon and letters below `N`. -/
theorem wordList_spec (N : ℕ) (hN : N ≤ 4) (w : List Photon) (hw : w ∈ wordList N) :
    w.length = 2 * N ∧ ∀ i ∈ w, i.val < N := by
  obtain ⟨hp, hf⟩ := wordList_sound hN hw
  exact ⟨by simpa only [card_firstPhotonSet hN] using proper_length hp, bound_of_firsts hf⟩

/-- **Every irreducible word with the photons `T` is a word of the list with names, in one way.** -/
theorem sum_irreducibleWords (T : Finset Photon) (g : List Photon → ℂ) :
    ∑ w ∈ irreducibleWords T, g (List.ofFn w) =
      ∑ β : Fin T.card ↪ Photon, if Finset.univ.map β = T
        then ((wordList T.card).map fun w => g (w.map (extendNames β))).sum else 0 := by
  let namesT : Finset (Fin T.card ↪ Photon) := Finset.univ.filter fun β => Finset.univ.map β = T
  have hnd := (words_checked T.card (card_le_four T)).1
  calc
    _ = ∑ u ∈ (irreducibleWords T).image List.ofFn, g u := by
      rw [Finset.sum_image fun _ _ _ _ he => List.ofFn_injective he]
    _ = ∑ x ∈ namesT ×ˢ (wordList T.card).toFinset, g (x.2.map (extendNames x.1)) := by
      symm
      refine Finset.sum_nbij (fun x => x.2.map (extendNames x.1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨β, w⟩ hx
        obtain ⟨hβ, hw⟩ := Finset.mem_product.mp hx
        exact mem_proper_image.mpr
          (name_generated (Finset.mem_filter.mp hβ).2 (List.mem_toFinset.mp hw)).1
      · rintro ⟨β, w⟩ hx ⟨γ, v⟩ hy he
        obtain ⟨hβ, hw⟩ := Finset.mem_product.mp hx
        obtain ⟨hγ, hv⟩ := Finset.mem_product.mp hy
        obtain ⟨rfl, rfl⟩ := name_injective (Finset.mem_filter.mp hβ).2
          (Finset.mem_filter.mp hγ).2 (List.mem_toFinset.mp hw) (List.mem_toFinset.mp hv) he
        rfl
      · intro u hu
        obtain ⟨β, w, hβ, hw, he⟩ := name_surjective (mem_proper_image.mp hu)
        exact ⟨(β, w), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩, List.mem_toFinset.mpr hw⟩, he⟩
    _ = _ := by
      rw [Finset.sum_product]
      simp_rw [List.sum_toFinset _ hnd]
      exact Finset.sum_filter _ _

/-! ### The self-energy and the vertex -/

/-- Looking up a naming tests a predicate at every image tag. -/
private theorem forall_names {T : Finset Photon} {β : Fin T.card ↪ Photon} (hβ : Finset.univ.map β =
    T)
    (P : Photon → Prop) : (∀ i : Fin T.card, P (β i)) ↔ ∀ i ∈ T, P i := by
  calc
    _ ↔ ∀ i ∈ Finset.univ.map β, P i := by simp
    _ ↔ _ := by rw [hβ]

/-- Agreement with a monochromatic row is the constant colour condition on the set of photons. -/
private theorem sides_replicate_iff {T : Finset Photon} {β : Fin T.card ↪ Photon} (hβ :
    Finset.univ.map β = T)
    (c : Sides) (a : Side) :
    (List.finRange T.card).map (fun i => c (β i)) = List.replicate T.card a ↔
      ∀ i ∈ T, c i = a := by
  have hr : (List.finRange T.card).map (fun _ => a) = List.replicate T.card a := by simp
  rw [← hr, List.map_inj_left]
  simpa only [List.mem_finRange, true_implies] using forall_names hβ (fun i => c i = a)

/-- Renaming preserves a tint if it creates no collision with the letter being tested. -/
private theorem sidesAt_map {f : Photon → Photon} {w : List Photon} (p : ℕ) {i : Photon}
    (hinj : ∀ a ∈ w, f a = f i → a = i) : sidesAt (w.map f) p (f i) = sidesAt w p i := by
  have he : ((w.map f).take p).count (f i) = (w.take p).count i := by
    rw [← List.map_take, List.count_eq_countP, List.countP_map, List.count_eq_countP]
    apply List.countP_congr
    intro a ha
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨hinj a (List.mem_of_mem_take ha), congrArg f⟩
  simp only [sidesAt, he]

/-- Colour agreement for an ordered vertex row is equivalent to tint agreement on its tags. -/
private theorem sides_sidesAt_iff {T : Finset Photon} {β : Fin T.card ↪ Photon} (hβ :
    Finset.univ.map β = T)
    (c : Sides) {w : List Photon} (hw : ∀ i ∈ w, i.val < T.card) (p : ℕ) :
    (List.finRange T.card).map (fun i => c (β i)) = (firstPhotons T.card).map (sidesAt w p) ↔
      ∀ i ∈ T, c i = sidesAt (w.map (extendNames β)) p i := by
  have hN := card_le_four T
  obtain ⟨π, hπ⟩ := extend_names hN β
  rw [letters_ofFn hN, ← List.ofFn_eq_map, List.map_ofFn, List.ofFn_injective.eq_iff,
    funext_iff, ← forall_names hβ (fun i => c i = sidesAt (w.map (extendNames β)) p i)]
  apply forall_congr'
  intro i
  have hi : (Fin.castLEEmb hN i).val < T.card := i.isLt
  have hname : extendNames β (Fin.castLEEmb hN i) = β i := by simp [extendNames]
  have ht := sidesAt_map (f := extendNames β) p (i := Fin.castLEEmb hN i) fun a ha he =>
    π.injective ((hπ a (hw a ha)).trans (he.trans (hπ _ hi).symm))
  rw [hname] at ht
  simp only [Function.comp_apply, ht]

/-- Each generated probe is attached to a word in its row. -/
private theorem word_mem_of_place {N : ℕ} {w : List Photon} {p : ℕ} (h : (w, p) ∈ wordPlaces N) :
    w ∈ wordList N := by
  obtain ⟨v, hv, hpos⟩ := List.mem_flatMap.mp h
  obtain ⟨j, _, he⟩ := List.mem_map.mp hpos
  have he' : v = w := congrArg Prod.fst he
  exact he' ▸ hv

/-- Adding one to the range enumerates the interior probe positions once each. -/
private theorem sum_probe_range (N : ℕ) (f : ℕ → ℂ) :
    ((List.range (2 * N - 1)).map (fun p => f (p + 1))).sum =
      ∑ p ∈ Finset.Ico 1 (2 * N), f p := by
  let positions := (List.range (2 * N - 1)).map (· + 1)
  have hnd : positions.Nodup := List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h)
  have hpositions : positions.toFinset = Finset.Ico 1 (2 * N) := by
    ext p
    simp only [positions, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨hstart, hend⟩
      exact ⟨p - 1, by omega, by omega⟩
  rw [← hpositions, List.sum_toFinset f hnd, List.map_map]
  rfl

/-- The flat list of probes sums as a word sum with one interior interval per word. -/
private theorem sum_places (N : ℕ) (F : List Photon → ℕ → ℂ) :
    ((wordPlaces N).map (fun x => F x.1 x.2)).sum =
      ((wordList N).map (fun w => ∑ p ∈ Finset.Ico 1 (2 * N), F w p)).sum := by
  simp only [wordPlaces, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def]
  exact congrArg List.sum (List.map_inj_left.mpr fun w _ => sum_probe_range N (F w))

/-- There is no proper word on the empty set of photons. -/
private theorem irreducibleWords_empty : irreducibleWords (∅ : Finset Photon) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hw).2.1
  simp at hi

/-- Each named mass row evaluates to the monochromatic word sum. -/
private theorem sumOverNames_selfEnergy (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    (a : Side) (j : ℕ) (T : Finset Photon) :
    sumOverNames W d t c T ((TermSeries.selfEnergy a j).getD T.card []) =
        bareSelfEnergy W d t c a j T := by
  rw [TermSeries.selfEnergy, getD_ofSizes _ (card_le_four T)]
  by_cases hT : T = ∅
  · subst T
    rw [bareSelfEnergy, irreducibleWords_empty, Finset.sum_empty]
    simp [sumOverNames, wordList]
  let g : List Photon → ℂ := fun w => if ∀ i ∈ T, c i = a then W.selfEnergy d t w j else 0
  have hsum : bareSelfEnergy W d t c a j T = ∑ w ∈ irreducibleWords T, g (List.ofFn w) := by
    by_cases hc : ∀ i ∈ T, c i = a <;> simp [bareSelfEnergy, g, hc]
  rw [hsum, sum_irreducibleWords T g]
  unfold sumOverNames
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hβ : Finset.univ.map β = T
  · simp [hβ, List.map_map, Function.comp_def, sides_replicate_iff hβ, g, SidedTerm.val,
      ReadingFactor.rename,
      ReadingFactor.val]
  · simp [hβ]

/-- Each named vertex row evaluates to the coloured word and probe sum. -/
private theorem sumOverNames_vertex (W : WordValues) (d : ℝ) (t : Times) (c : Sides)
    (mag : Bool) (j k : ℕ) (T : Finset Photon) :
    sumOverNames W d t c T ((TermSeries.vertex mag j k).getD T.card []) =
        bareVertex W mag d t c j k T := by
  have hN := card_le_four T
  rw [TermSeries.vertex, getD_ofSizes _ hN]
  by_cases hT : T = ∅
  · subst T
    rw [bareVertex, irreducibleWords_empty, Finset.sum_empty]
    simp [sumOverNames, wordPlaces, wordList]
  let g : List Photon → ℂ := fun w => ∑ p ∈ Finset.Ico 1 (2 * T.card),
    if ∀ i ∈ T, c i = sidesAt w p i then W.vertex mag d t w p j k else 0
  change _ = ∑ w ∈ irreducibleWords T, g (List.ofFn w)
  rw [sum_irreducibleWords T g]
  unfold sumOverNames
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases hβ : Finset.univ.map β = T
  · simp only [ite_eq_left hβ, List.map_map, g]
    rw [← sum_places T.card (fun w p => if ∀ i ∈ T, c i = sidesAt (w.map (extendNames β)) p i
      then W.vertex mag d t (w.map (extendNames β)) p j k else 0)]
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    rintro ⟨w, p⟩ hwp
    have hw := (wordList_spec T.card hN w (word_mem_of_place hwp)).2
    change (if _ = (firstPhotons T.card).map (sidesAt w p) then _ else _) = _
    simp [sides_sidesAt_iff hβ c hw p, SidedTerm.val, ReadingFactor.rename, ReadingFactor.val]
  · simp [hβ]

/-- A mass row has the correct number of colours and all its letters are in range. -/
private theorem selfEnergy_size (a : Side) (j N : ℕ) (x : SidedTerm)
    (hx : x ∈ (TermSeries.selfEnergy a j).getD N []) :
    x.2.1.length = N ∧ ∀ q ∈ x.2.2, ∀ i ∈ q.word, i.val < N := by
  by_cases hN : N ≤ 4
  · rw [TermSeries.selfEnergy, getD_ofSizes _ hN] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp, ?_⟩
    rintro q hq i hi
    rcases List.mem_singleton.mp hq with rfl
    exact (wordList_spec N hN w hw).2 i hi
  · rw [TermSeries.selfEnergy, getD_ofSizes_of_lt _ (not_le.mp hN)] at hx
    simp at hx

/-- A vertex row has the correct number of colours and all its letters are in range. -/
private theorem vertex_size (mag : Bool) (j k N : ℕ) (x : SidedTerm)
    (hx : x ∈ (TermSeries.vertex mag j k).getD N []) :
    x.2.1.length = N ∧ ∀ q ∈ x.2.2, ∀ i ∈ q.word, i.val < N := by
  by_cases hN : N ≤ 4
  · rw [TermSeries.vertex, getD_ofSizes _ hN] at hx
    obtain ⟨⟨w, p⟩, hw, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp [Nat.min_eq_left hN], ?_⟩
    rintro q hq i hi
    rcases List.mem_singleton.mp hq with rfl
    exact (wordList_spec N hN w (word_mem_of_place hw)).2 i hi
  · rw [TermSeries.vertex, getD_ofSizes_of_lt _ (not_le.mp hN)] at hx
    simp at hx

/-- The list of the self-energy represents its series. -/
theorem represents_selfEnergy (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (a : Side) (j : ℕ) :
    Represents W d t c (TermSeries.selfEnergy a j) (bareSelfEnergy W d t c a j) :=
  ⟨selfEnergy_size a j, sumOverNames_selfEnergy W d t c a j⟩

/-- The list of the vertex represents its series. -/
theorem represents_vertex (W : WordValues) (d : ℝ) (t : Times) (c : Sides) (mag : Bool) (j k : ℕ) :
    Represents W d t c (TermSeries.vertex mag j k) (bareVertex W mag d t c j k) :=
  ⟨vertex_size mag j k, sumOverNames_vertex W d t c mag j k⟩

end

end QED.FourLoop.GroupV.Word

end
