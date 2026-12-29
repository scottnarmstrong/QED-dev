/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.CodeOrders

/-!
# The codes of the words with counterterms and those of the catalogue

A code is a list of pairs of natural numbers; the comparison of two lists of codes is a comparison
of sorted lists of numbers.
-/

@[expose] public section

open QED QED.ChainProof.SetCLink
open scoped BigOperators

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The code of a graph: for each vertex along the line its order in `e` and the position of its
photon partner, counted from `1`; `0` if there is none. -/
abbrev GraphCode := List (ℕ × ℕ)

/-- The first `n` photons. -/
def alphabet (n : ℕ) : List Photon :=
  (List.finRange 4).filter fun i => decide (i.val < n)

private theorem alphabet_nodup (n : ℕ) : (alphabet n).Nodup :=
  (List.nodup_finRange 4).filter _

private theorem alphabet_finset (n : ℕ) : (alphabet n).toFinset = firstPhotons n := by
  ext i
  simp [alphabet, firstPhotons]

private theorem alphabet_sort (n : ℕ) : (firstPhotons n).sort (· ≤ ·) = alphabet n := by
  rw [← alphabet_finset]
  have h : (List.finRange 4).Pairwise ((· ≤ ·) : Photon → Photon → Prop) :=
    (List.sortedLT_finRange 4).sortedLE.pairwise
  exact (List.toFinset_sort (r := (· ≤ ·)) (alphabet_nodup n)).mpr (h.filter _)

private theorem first_card {n : ℕ} (hn : n ≤ 4) : (firstPhotons n).card = n := by
  interval_cases n <;> decide +kernel

/-- All lists that arise when one photon is inserted into a list. -/
def insertCopies (a : Photon) : List Photon → List (List Photon)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertCopies a bs).map (b :: ·)

private theorem filter_other_self {a : Photon} {xs : List Photon} (h : a ∉ xs) :
    xs.filter (· != a) = xs := by
  apply List.filter_eq_self.mpr
  intro b hb
  exact bne_iff_ne.mpr (fun he => h (he ▸ hb))

private theorem count_filter_other {a b : Photon} (h : b ≠ a) (xs : List Photon) :
    (xs.filter (· != a)).count b = xs.count b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = a
    · subst x
      simp [List.count_cons_of_ne h.symm, ih]
    · simp [hx, List.count_cons, ih]

/-- An inserted letter can be removed without changing the remaining word. -/
private theorem inserted_spec {a : Photon} {xs ys : List Photon} (ha : a ∉ xs)
    (hy : ys ∈ insertCopies a xs) :
    ys.filter (· != a) = xs ∧ ys.count a = 1 ∧ ys.length = xs.length+1 := by
  induction xs generalizing ys with
  | nil =>
    simp only [insertCopies, List.mem_singleton] at hy
    subst ys
    simp
  | cons b xs ih =>
    have hb : b ≠ a := fun he => ha (he ▸ List.mem_cons_self)
    have hx : a ∉ xs := fun h => ha (List.mem_cons_of_mem _ h)
    rw [insertCopies, List.mem_cons] at hy
    rcases hy with rfl | hy
    · have hc : (b::xs).count a = 0 := List.count_eq_zero_of_not_mem ha
      simp [filter_other_self ha, hc]
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hf, hc, hl⟩ := ih hx hv
      simp [hb, List.count_cons_of_ne hb, hf, hc, hl]

/-- Every word with exactly one copy of a letter is one of the insertions. -/
private theorem mem_insertCopies_of_count {a : Photon} {ys : List Photon} (h : ys.count a = 1) :
    ys ∈ insertCopies a (ys.filter (· != a)) := by
  induction ys with
  | nil => simp at h
  | cons b ys ih =>
    by_cases he : b = a
    · subst b
      have hzero : ys.count a = 0 := by simpa using h
      have hnot : a ∉ ys := List.count_eq_zero.mp hzero
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        filter_other_self hnot]
      cases ys <;> simp [insertCopies]
    · have hm := ih (by simpa [List.count_cons_of_ne he] using h)
      have hf : (b::ys).filter (· != a) = b :: ys.filter (· != a) := by
        simp [he]
      rw [hf, insertCopies]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hm)

private theorem insertCopies_nodup {a : Photon} {xs : List Photon} (h : a ∉ xs) :
    (insertCopies a xs).Nodup := by
  induction xs with
  | nil => simp [insertCopies]
  | cons b xs ih =>
    have hb : b ≠ a := fun he => h (he ▸ List.mem_cons_self)
    have hx : a ∉ xs := fun hm => h (List.mem_cons_of_mem b hm)
    rw [insertCopies, List.nodup_cons]
    refine ⟨?_, (ih hx).map (fun _ _ he => (List.cons.inj he).2)⟩
    intro hm
    obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    exact hb (List.cons.inj he).1

/-- All words with each photon of the list twice, in the order of first occurrence. -/
def pairedWords : List Photon → List (List Photon)
  | [] => [[]]
  | a :: as => (pairedWords as).flatMap fun w => (insertCopies a w).map (a :: ·)

/-- The generator lists precisely the words with two copies in first-occurrence order. -/
private theorem mem_pairedWords {as : List Photon} (ha : as.Nodup) (w : List Photon) :
    w ∈ pairedWords as ↔ w.eraseDups = as ∧ (∀ b ∈ as, w.count b = 2) ∧ w.length = 2*as.length := by
  induction as generalizing w with
  | nil =>
    cases w with
    | nil => simp [pairedWords]
    | cons b w => simp [pairedWords, List.eraseDups_cons]
  | cons a as ih =>
    obtain ⟨hna, hn⟩ := List.nodup_cons.mp ha
    rw [pairedWords, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, hw⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      obtain ⟨he, hc, hl⟩ := (ih hn u).mp hu
      have hnu : a ∉ u := by rwa [← List.mem_eraseDups, he]
      obtain ⟨hf, hc', hl'⟩ := inserted_spec hnu hv
      refine ⟨?_, ?_, by simp [hl', hl]; omega⟩
      · rw [List.eraseDups_cons]
        change a :: (v.filter (· != a)).eraseDups = a :: as
        rw [hf, he]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp [hc']
        · have hab : a ≠ b := fun hr => hna (hr.symm ▸ hb)
          rw [List.count_cons_of_ne hab, ← count_filter_other hab.symm v, hf]
          exact hc _ hb
    · rintro ⟨he, hc, hlenWord⟩
      cases w with
      | nil => simp at he
      | cons b w =>
        rw [List.eraseDups_cons] at he
        obtain ⟨hba, he'⟩ := List.cons.inj he
        subst b
        let u := w.filter (· != a)
        have hwc : w.count a = 1 := by
          have h := hc a List.mem_cons_self
          rw [List.count_cons_self] at h
          omega
        have hw := mem_insertCopies_of_count hwc
        have hlen := (inserted_spec (xs := u) (ys := w) (by simp [u]) hw).2.2
        refine ⟨u, (ih hn u).mpr ⟨he', ?_, ?_⟩, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
        · intro b hb
          have hab : a ≠ b := fun hr => hna (hr.symm ▸ hb)
          change (w.filter (· != a)).count b = 2
          rw [count_filter_other hab.symm, ← List.count_cons_of_ne hab]
          exact hc b (List.mem_cons_of_mem _ hb)
        · simp only [List.length_cons] at hlenWord ⊢
          omega

private theorem pairedWords_nodup {as : List Photon} (h : as.Nodup) : (pairedWords as).Nodup := by
  induction as with
  | nil => simp [pairedWords]
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    have hnot (u : List Photon) (hu : u ∈ pairedWords as) : a ∉ u := by
      rwa [← List.mem_eraseDups, ((mem_pairedWords hs u).mp hu).1]
    rw [pairedWords, List.nodup_flatMap]
    refine ⟨fun u hu => (insertCopies_nodup (hnot u hu)).map (fun _ _ he => (List.cons.inj he).2),
      (ih hs).imp_of_mem ?_⟩
    intro u v hu hv hne
    apply List.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hw
    obtain ⟨v', hv', he⟩ := List.mem_map.mp hw'
    obtain rfl := (List.cons.inj he).2
    exact hne ((inserted_spec (hnot u hu) hu').1.symm.trans (inserted_spec (hnot v hv) hv').1)

/-- The test that a word over the given photons is irreducible: each photon occurs twice, and each
cut between two vertices is crossed by a photon. -/
def properCheck (letters : List Photon) (w : List Photon) : Bool :=
  decide (letters ≠ []) && (w.toFinset == letters.toFinset) &&
  letters.all (fun i => w.count i == 2) &&
  (List.range (w.length - 1)).all
    (fun j => letters.any (fun i => (w.take (j+1)).count i == 1))

private theorem properCheck_iff (n : ℕ) (w : List Photon) :
    properCheck (alphabet n) w = true ↔ IsIrreducibleWord (firstPhotons n) w := by
  have hmem (i : Photon) : i ∈ alphabet n ↔ i ∈ firstPhotons n := by
    rw [← alphabet_finset, List.mem_toFinset]
  have hne : alphabet n ≠ [] ↔ (firstPhotons n).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ← alphabet_finset]
    exact (not_congr (List.toFinset_eq_empty_iff _)).symm
  simp only [properCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, alphabet_finset, hne,
    List.all_eq_true, List.any_eq_true, List.mem_range, hmem, IsIrreducibleWord]
  constructor
  · rintro ⟨⟨⟨hn, htags⟩, hcount⟩, hcuts⟩
    refine ⟨hn, htags, hcount, fun j hj hlt => ?_⟩
    simpa [Nat.sub_add_cancel hj] using hcuts (j-1) (by omega)
  · rintro ⟨hn, htags, hcount, hcuts⟩
    exact ⟨⟨⟨hn, htags⟩, hcount⟩, fun j hj => hcuts (j+1) (by omega) (by omega)⟩

/-- The places of the external vertex: between two vertices, or `none` for a self-energy. -/
def wordPlaces (v : Bool) (w : List Photon) : List (Option ℕ) :=
  if v then (List.range (w.length - 1)).map (fun j => some (j+1)) else [none]

private theorem mem_wordPlaces (v : Bool) (w : List Photon) (p : Option ℕ) :
    p ∈ wordPlaces v w ↔ p ∈ places v w := by
  cases v with
  | false => simp [wordPlaces, places]
  | true =>
    simp only [wordPlaces, places, ↓reduceIte, List.mem_map, List.mem_range,
      Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j+1, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hlen⟩, rfl⟩
      exact ⟨j-1, by omega, by simp [Nat.sub_add_cancel hj]⟩

private theorem wordPlaces_nodup (v : Bool) (w : List Photon) : (wordPlaces v w).Nodup := by
  cases v with
  | false => simp [wordPlaces]
  | true =>
    unfold wordPlaces
    exact List.nodup_range.map (fun _ _ h => Nat.succ.inj (Option.some.inj h))

/-- The irreducible words with `n` photons in which the photons appear in increasing order. -/
def canonicalWords (n : ℕ) : List (List Photon) :=
  (pairedWords (alphabet n)).filter (properCheck (alphabet n))

/-- The irreducible words with `n` photons and all places of the external vertex. -/
def wordKeys (v : Bool) (n : ℕ) : List PlacedWord :=
  (canonicalWords n).flatMap fun w => (wordPlaces v w).map fun p => ⟨w, p⟩

/-- The proper words are normalized by the order of first occurrence. -/
private theorem mem_canonicalWords (n : ℕ) (hc : (firstPhotons n).card = n) (w : List Photon) :
    w ∈ canonicalWords n ↔
      IsIrreducibleWord (firstPhotons n) w ∧ w.length = 2*n ∧ w.eraseDups = alphabet n := by
  have hlen : (alphabet n).length = n := by
    rw [← List.toFinset_card_of_nodup (alphabet_nodup n), alphabet_finset, hc]
  simp only [canonicalWords, List.mem_filter, mem_pairedWords (alphabet_nodup n), properCheck_iff,
    hlen]
  constructor
  · rintro ⟨⟨hcanonical, _, hlen⟩, hproper⟩
    exact ⟨hproper, hlen, hcanonical⟩
  · rintro ⟨hproper, hlen, hcanonical⟩
    refine ⟨⟨hcanonical, ?_, hlen⟩, hproper⟩
    intro b hb
    exact hproper.2.2.1 b (by rwa [← alphabet_finset, List.mem_toFinset])

/-- Membership in the original finset reduces to the same word and position tests. -/
private theorem mem_keys_spec {n : ℕ} (hc : (firstPhotons n).card = n) (v : Bool) (u : PlacedWord) :
    u ∈ representatives v n ↔
      u.w ∈ canonicalWords n ∧ u.p ∈ wordPlaces v u.w := by
  classical
  rw [representatives, Finset.mem_filter, placedWords, Finset.mem_biUnion, mem_canonicalWords n hc,
      mem_wordPlaces]
  constructor
  · rintro ⟨⟨f, hf, hu⟩, _, hcanonical⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨⟨(Finset.mem_filter.mp hf).2, by simp [hc], hcanonical.trans (alphabet_sort n)⟩, hp⟩
  · rintro ⟨⟨hproper, hlen, hcanonical⟩, hp⟩
    let f : Fin (2*(firstPhotons n).card) → Photon :=
      fun i => u.w.get (Fin.cast (by rw [hc, hlen]) i)
    have hf : List.ofFn f = u.w := by
      apply List.ext_getElem
      · simp [hc, hlen]
      · intro i hi hi'
        simp [f]
    refine ⟨⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm ▸ hproper⟩, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨u.p, hf.symm ▸ hp, by rw [hf]⟩
    · change u.w.toFinset.card = n
      rw [hproper.2.1, hc]
    · rwa [alphabet_sort]

private theorem wordKeys_nodup (v : Bool) (n : ℕ) : (wordKeys v n).Nodup := by
  rw [wordKeys, List.nodup_flatMap]
  refine ⟨fun w _ => (wordPlaces_nodup v w).map (fun _ _ h => congrArg PlacedWord.p h), ?_⟩
  refine ((pairedWords_nodup (alphabet_nodup n)).filter _).imp ?_
  intro w w' hne
  apply List.disjoint_left.mpr
  intro u hu hu'
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
  obtain ⟨_, _, he⟩ := List.mem_map.mp hu'
  exact hne (congrArg PlacedWord.w he).symm

/-- The key list enumerates the same keys with the same multiplicities. -/
private theorem keys_perm_wordKeys (v : Bool) (n : ℕ) (hn : n ≤ 4) :
    (representatives v n).toList.Perm (wordKeys v n) := by
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (wordKeys_nodup v n)).mpr ?_
  intro u
  rw [Finset.mem_toList, mem_keys_spec (first_card hn), wordKeys, List.mem_flatMap]
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨u.w, hw, List.mem_map.mpr ⟨u.p, hp, by cases u; rfl⟩⟩
  · rintro ⟨w, hw, hu⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact ⟨hw, hp⟩

/-- The codes of the words with `i + 1` photons and all their counterterms, of total order `n`. -/
def decoratedCodes (v : Bool) (n i : ℕ) : List GraphCode :=
  (wordKeys v (i+1)).flatMap fun u => (contactsOfOrder u.sites.length (n-(i+1))).map (wordCode u)

/-- The codes of the graph without photons and of all words with counterterms, of total order `n`.
-/
def bookCodes (v : Bool) (n : ℕ) : List GraphCode :=
  treeCode v n :: (List.range n).flatMap (decoratedCodes v n)

/-- The explicit list of codes is a permutation of `codeList`. -/
theorem book_perm (v : Bool) (n : ℕ) (hn : n ≤ 4) :
    (codeList v n).Perm (bookCodes v n) := by
  apply List.Perm.cons
  apply List.Perm.flatMap (List.Perm.refl _)
  intro i hi
  have h := List.mem_range.mp hi
  exact (keys_perm_wordKeys v (i+1) (by omega)).flatMap_right _

/-- The vertex graphs with `n` vertices and order `k` in `e`, as entries of the catalogue. -/
def vertexSamples (k n : ℕ) : List (CatalogueEntry 1) :=
  (OpenCatalogue.entries k n).map fun r => ⟨n, r.kinds, r.rep, r.grad⟩

/-- On the standard electron line `lineOrder` lists all vertices in decreasing order. -/
private theorem order_of_standard_aux (e : CatalogueEntry 1)
    (hk : ∀ i, e.kinds i ≠ .photonCt) (hs : OpenCatalogue.Std e.C) :
    e.lineOrder = (List.finRange e.N).reverse := by
  have hr : List.range e.N = (List.finRange e.N).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [CatalogueEntry.lineOrder, hr, List.filterMap_map, List.finRange_reverse,
      ← List.filterMap_eq_map']
  apply List.filterMap_congr
  intro i _
  rw [Function.comp_apply, standard_walk e hk hs i.val i.isLt,
    OpenCatalogue.node hk (by have := i.isLt; omega)]
  rfl

/-- The actual catalogue entries are in standard fermion order. -/
private theorem entry_order {k n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexSamples k n) :
    e.lineOrder = (List.finRange e.N).reverse := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  unfold OpenCatalogue.entries at hr
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hr
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw
  cases n with
  | zero => simp [CatalogueEntry.lineOrder]
  | succ n =>
    apply order_of_standard_aux _ (OpenCatalogue.kind_ne w)
    exact (OpenCatalogue.std_of_mem (OpenCatalogue.kind_ne w) (Nat.succ_pos _) hC).1

/-- The one-based position of a vertex in reverse order is its size minus its index. -/
private theorem idxOf_reverse_finRange {n : ℕ} (i : Fin n) :
    (List.finRange n).reverse.idxOf i + 1 = n - i.val := by
  have hi : i.rev.val < (List.finRange n).reverse.length := by simpa using i.rev.isLt
  have hget : (List.finRange n).reverse[i.rev.val] = i := by
    rw [List.getElem_reverse, List.getElem_finRange]
    apply Fin.ext
    change (List.finRange n).length - 1 - i.rev.val = i.val
    rw [List.length_finRange, Fin.val_rev]
    have := i.isLt
    omega
  have hn := List.nodup_reverse.mpr (List.nodup_finRange n)
  have h := hn.idxOf_getElem _ hi
  rw [hget, Fin.val_rev] at h
  rw [h]
  have := i.isLt
  omega

/-- The position of the photon partner of a vertex, counted from `1` at the end with the highest
number; `0` if there is none. -/
def reversePartner (e : CatalogueEntry 1) (i : Fin e.N) : ℕ :=
  if h : 0 < (e.kinds i).photonSlots then
    Sum.elim (fun _ => 0) (fun s => e.N - s.1.val) (e.C.1.2 (.inr ⟨i, ⟨0, h⟩⟩))
  else 0

/-- The code of a graph whose vertices are numbered against the direction of `lineOrder`. -/
def reverseCode (e : CatalogueEntry 1) : GraphCode :=
  (List.finRange e.N).reverse.map fun i => (OpenCatalogue.cost e.g i, reversePartner e i)

/-- Reading an entry in reverse order gives its sample code. -/
private theorem entry_code {k n : ℕ} {e : CatalogueEntry 1} (he : e ∈ vertexSamples k n) :
    e.code = reverseCode e := by
  simp only [CatalogueEntry.code, entry_order he, reverseCode]
  apply List.map_congr_left
  intro i _
  congr 1
  unfold CatalogueEntry.partner reversePartner
  split <;> rename_i h
  · cases e.C.1.2 (.inr ⟨i, ⟨0, h⟩⟩) with
    | inl _ => rfl
    | inr s =>
      exact (congrArg (·.idxOf s.1 + 1) (entry_order he)).trans (idxOf_reverse_finRange s.1)
  · rfl

/-- The codes of the vertex graphs of the catalogue of order `n`. -/
def vertexCodes (n : ℕ) : List GraphCode :=
  (List.range (2*n+2)).flatMap fun k => (vertexSamples (2*n+1) k).map reverseCode

/-- The codes of the vertex graphs of the catalogue are the list `vertexCodes`. -/
theorem vertex_codes_eq (n : ℕ) : (vertexCatalogue n).map CatalogueEntry.code = vertexCodes n := by
  change ((List.range (2*n+2)).flatMap (vertexSamples (2*n+1))).map CatalogueEntry.code = _
  rw [vertexCodes, List.map_flatMap]
  exact List.flatMap_congr fun _ _ => List.map_congr_left fun _ he => entry_code he

/-- A code as one number: two decimal digits for each vertex and a leading `1`. It is `0` if an
entry has more than one digit. -/
def packCode : GraphCode → ℕ
  | [] => 1
  | a :: xs =>
    if a.1 < 10 ∧ a.2 < 10 then
      let rest := packCode xs
      if rest = 0 then 0 else rest * 100 + a.1 * 10 + a.2
    else 0

private theorem pack_cons {a : ℕ × ℕ} {xs : GraphCode} {n : ℕ} (hn : n ≠ 0) :
    packCode (a :: xs) = n ↔
      a.1 < 10 ∧ a.2 < 10 ∧ packCode xs ≠ 0 ∧
        packCode xs * 100 + a.1 * 10 + a.2 = n := by
  by_cases h₁ : a.1 < 10 <;> by_cases h₂ : a.2 < 10 <;> by_cases ht : packCode xs = 0 <;>
    simp [packCode, h₁, h₂, ht, Ne.symm hn]

/-- Two codes with the same number are equal, if the number is not `0`. -/
theorem pack_inj {xs ys : GraphCode} (hx : packCode xs ≠ 0)
    (h : packCode xs = packCode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons a ys =>
      obtain ⟨_, _, _, hp⟩ := (pack_cons (n := 1) (by decide)).mp h.symm
      omega
  | cons a xs ih =>
    obtain ⟨ha₁, ha₂, ht, hp⟩ := (pack_cons hx).mp rfl
    cases ys with
    | nil =>
      change packCode (a :: xs) = 1 at h
      omega
    | cons b ys =>
      obtain ⟨hb₁, hb₂, _, hq⟩ := (pack_cons hx).mp h.symm
      have he : packCode xs = packCode ys := by
        rcases lt_trichotomy (packCode xs) (packCode ys) with hlt | he | hgt
        · omega
        · exact he
        · omega
      rw [he] at hp
      have h₁ : a.1 = b.1 := by
        rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
        · omega
        · exact he
        · omega
      have h₂ : a.2 = b.2 := by omega
      rw [Prod.ext h₁ h₂, ih ht he]

/-- Merge two lists of numbers. The first argument bounds the number of steps, so that the kernel
can evaluate it. -/
def mergeCodes : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if x ≤ y then x :: mergeCodes k xs (y::ys) else y :: mergeCodes k (x::xs) ys

private theorem mergeCodes_perm (k : ℕ) (xs ys : List ℕ) :
    (mergeCodes k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simp [mergeCodes]
      | cons y ys =>
        rw [mergeCodes]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans List.perm_middle.symm

/-- Merge sort for lists of numbers, in a form that the kernel can evaluate. -/
def sortCodes : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [a] => [a]
  | k+1, xs@(_::_::_) =>
    let n := xs.length
    let parts := xs.splitAt (n/2)
    mergeCodes n (sortCodes k parts.1) (sortCodes k parts.2)

/-- Sorting keeps the members. -/
theorem sortCodes_perm (k : ℕ) (xs : List ℕ) : (sortCodes k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · rw [sortCodes, List.splitAt_eq]
      refine (mergeCodes_perm _ _ _).trans (((ih _).append (ih _)).trans ?_)
      simpa only [List.take_append_drop] using (List.Perm.refl (x::y::xs))

/-- The numbers of the codes in increasing order. -/
def sortedCodes (xs : List GraphCode) : List ℕ :=
  sortCodes 11 (xs.map packCode)

/-- The test that two lists of numbers are equal and strictly increasing, with all members greater
than the first argument. -/
def sameIncreasing : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | prev, a::as, b::bs => (a == b && decide (prev < a)) && sameIncreasing a as bs
  | _, _, _ => false

/-- The test shows that the lists are equal and strictly increasing. -/
theorem sameIncreasing_sound {prev : ℕ} {as bs : List ℕ}
    (h : sameIncreasing prev as bs = true) :
    as = bs ∧ (∀ a ∈ as, prev < a) ∧ as.Pairwise (· < ·) := by
  induction as generalizing prev bs with
  | nil =>
    cases bs with
    | nil => simp
    | cons b bs => simp [sameIncreasing] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [sameIncreasing] at h
    | cons b bs =>
      rcases (by simpa only [sameIncreasing, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] using h :
        (a = b ∧ prev < a) ∧ sameIncreasing a as bs = true) with ⟨⟨rfl, hlt⟩, hrest⟩
      obtain ⟨rfl, hbound, hpair⟩ := ih hrest
      refine ⟨rfl, ?_, List.pairwise_cons.mpr ⟨hbound, hpair⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact hlt.trans (hbound x hx)

/-- If the sorted numbers of two lists of codes pass the test, the lists are permutations of each
other. -/
theorem perm_of_check {xs ys : List GraphCode}
    (h : sameIncreasing 0 (sortedCodes xs) (sortedCodes ys) = true) : xs.Perm ys := by
  obtain ⟨he, hpos, hstrict⟩ := sameIncreasing_sound h
  have hx : (sortedCodes xs).Perm (xs.map packCode) := sortCodes_perm _ _
  have hy : (sortedCodes xs).Perm (ys.map packCode) :=
    he.symm ▸ (sortCodes_perm _ _ : (sortedCodes ys).Perm _)
  have hn : (sortedCodes xs).Nodup := hstrict.imp Nat.ne_of_lt
  refine (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (hx.nodup_iff.mp hn))
    (List.Nodup.of_map _ (hy.nodup_iff.mp hn))).mpr ?_
  have transfer {l r : List GraphCode} {a : GraphCode}
      (hl : (sortedCodes xs).Perm (l.map packCode))
      (hr : (sortedCodes xs).Perm (r.map packCode)) (ha : a ∈ l) : a ∈ r := by
    have hp := hl.mem_iff.mpr (List.mem_map_of_mem (f := packCode) ha)
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp (hr.mem_iff.mp hp)
    rwa [pack_inj (Nat.ne_of_gt (hpos _ (hab.symm ▸ hp))) hab] at hb
  exact fun _ => ⟨transfer hx hy, transfer hy hx⟩

/-- The order of the vertex `i`. -/
def costAt (xs : GraphCode) (i : ℕ) : ℕ :=
  (xs[i]?.getD (0, 0)).1

/-- The partner of the vertex `i`. -/
def mateAt (xs : GraphCode) (i : ℕ) : ℕ :=
  (xs[i]?.getD (0, 0)).2

/-- The position of the external vertex. -/
def probeOf (xs : GraphCode) : ℕ :=
  ((List.range xs.length).find? fun i => costAt xs i % 2 == 1 && mateAt xs i == 0).getD xs.length

/-- The conditions on the code of an irreducible vertex graph with one open line and total order
`k` in `e`: one external vertex, photon partners that belong to each other, and no cut without a
photon. -/
def validVertexCode (k : ℕ) (xs : GraphCode) : Prop :=
  (xs.map Prod.fst).sum = k ∧
  probeOf xs < xs.length ∧ costAt xs (probeOf xs) % 2 = 1 ∧ mateAt xs (probeOf xs) = 0 ∧
  (∀ i : Fin xs.length, 0 < costAt xs i ∧
    if costAt xs i % 2 = 1 then
      if mateAt xs i = 0 then i.val = probeOf xs
      else mateAt xs i ≤ xs.length ∧ costAt xs (mateAt xs i - 1) % 2 = 1 ∧
        mateAt xs (mateAt xs i - 1) = i.val + 1 ∧ mateAt xs i ≠ i.val + 1
    else mateAt xs i = 0) ∧
  ∀ t : Fin xs.length, t.val + 1 < xs.length →
    ∃ i : Fin xs.length, i ≤ t ∧ 0 < mateAt xs i.rev ∧ t.val < xs.length - mateAt xs i.rev

/-- The orders of the vertices from the incoming end. -/
private def standardCost (xs : GraphCode) (i : Fin xs.length) : ℕ :=
  costAt xs i.rev

/-- The photon ends of a graph with this code, and the external one. -/
private abbrev codeSlots (xs : GraphCode) :=
  Fin 1 ⊕ Wick.PhotonSlot (OpenCatalogue.kinds (standardCost xs))

/-- Label the external slot by zero and internal slots by reversed one-based position. -/
private def slotLabel {xs : GraphCode} : codeSlots xs → ℕ
  | .inl _ => 0
  | .inr s => s.1.rev.val + 1

/-- There is a photon end with the number `j`. -/
private def hasSlot (xs : GraphCode) (j : ℕ) : Prop :=
  j = 0 ∨ (0 < j ∧ j ≤ xs.length ∧ costAt xs (j-1) % 2 = 1)

/-- The number of the photon end that is paired with `j`. -/
private def mateLabel (xs : GraphCode) (j : ℕ) : ℕ :=
  if j = 0 then probeOf xs + 1 else mateAt xs (j-1)

private theorem kind_slots (c : ℕ) : (OpenCatalogue.kind c).photonSlots = c % 2 := by
  unfold OpenCatalogue.kind
  split
  · rename_i h
    subst c
    rfl
  · split <;> rename_i h
    · simp [Wick.VertexKind.photonSlots, h]
    · change 1 = c % 2
      omega

private theorem slot_count (xs : GraphCode) (i : Fin xs.length) :
    (OpenCatalogue.kinds (standardCost xs) i).photonSlots = costAt xs i.rev % 2 :=
  kind_slots _

private theorem slot_label_inj (xs : GraphCode) : Function.Injective (@slotLabel xs) := by
  intro a b hab
  rcases a with a | ⟨i, s⟩ <;> rcases b with b | ⟨j, t⟩
  · exact congrArg Sum.inl (Subsingleton.elim _ _)
  · simp [slotLabel] at hab
  · simp [slotLabel] at hab
  · have h : i.rev = j.rev := Fin.ext (Nat.succ.inj hab)
    have hij : i = j := by simpa only [Fin.rev_rev] using congrArg Fin.rev h
    subst j
    have hs := s.isLt.trans_le (slot_count xs i).le
    have ht := t.isLt.trans_le (slot_count xs i).le
    have he : s = t := Fin.ext (by omega)
    subst t
    rfl

private theorem label_hasSlot {xs : GraphCode} (s : codeSlots xs) : hasSlot xs (slotLabel s) := by
  rcases s with _ | ⟨i, s⟩
  · exact Or.inl rfl
  · have hi := i.rev.isLt
    have hs := s.isLt.trans_le (slot_count xs i).le
    have ho : costAt xs i.rev % 2 = 1 := by omega
    refine Or.inr ⟨by change 0 < i.rev.val + 1; omega,
      by change i.rev.val + 1 ≤ xs.length; omega, ?_⟩
    change costAt xs (i.rev.val+1-1) % 2 = 1
    rwa [Nat.add_sub_cancel]

/-- Every admissible numeric slot label names a unique contraction slot. -/
private theorem slot_exists {xs : GraphCode} {j : ℕ} (hj : hasSlot xs j) :
    ∃ s : codeSlots xs, slotLabel s = j := by
  rcases hj with rfl | ⟨hp, hj, ho⟩
  · exact ⟨.inl 0, rfl⟩
  · let i : Fin xs.length := ⟨j-1, by omega⟩
    have hs : 0 < (OpenCatalogue.kinds (standardCost xs) i.rev).photonSlots := by
      rw [slot_count, Fin.rev_rev]
      change 0 < costAt xs (j-1) % 2
      omega
    refine ⟨.inr ⟨i.rev, ⟨0,hs⟩⟩, ?_⟩
    change (i.rev.rev).val + 1 = j
    rw [Fin.rev_rev]
    change j - 1 + 1 = j
    omega

/-- The code pairs each admissible photon slot with a different admissible slot. -/
private theorem mate_spec {k : ℕ} {xs : GraphCode} (h : validVertexCode k xs)
    {i : ℕ} (hi : hasSlot xs i) :
    hasSlot xs (mateLabel xs i) ∧ mateLabel xs (mateLabel xs i) = i ∧ mateLabel xs i ≠ i := by
  rcases h with ⟨_, hp, hpo, hpm, hr, _⟩
  rcases hi with rfl | ⟨hi, hil, ho⟩
  · simp only [mateLabel, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    exact ⟨Or.inr ⟨by omega, by omega, by simpa only [Nat.add_sub_cancel] using hpo⟩,
      hpm, by omega⟩
  · let ii : Fin xs.length := ⟨i-1, by omega⟩
    have hrow := (hr ii).2
    change (if costAt xs (i-1) % 2 = 1 then
      if mateAt xs (i-1) = 0 then i-1 = probeOf xs else
        mateAt xs (i-1) ≤ xs.length ∧ costAt xs (mateAt xs (i-1)-1) % 2 = 1 ∧
        mateAt xs (mateAt xs (i-1)-1) = i-1+1 ∧ mateAt xs (i-1) ≠ i-1+1
      else mateAt xs (i-1) = 0) at hrow
    rw [ite_eq_left ho] at hrow
    rw [mateLabel, ite_eq_right (Nat.ne_of_gt hi)]
    split at hrow
    · rename_i hz
      rw [hz, mateLabel, ite_eq_left rfl]
      exact ⟨Or.inl rfl, by omega, by omega⟩
    · rename_i hn
      obtain ⟨hl, hodd, hb, hne⟩ := hrow
      refine ⟨Or.inr ⟨Nat.pos_of_ne_zero hn, hl, hodd⟩, ?_, ?_⟩
      · rw [mateLabel, ite_eq_right hn, hb]
        omega
      · rwa [Nat.sub_add_cancel hi] at hne

private theorem cost_at_fin {xs : GraphCode} (i : Fin xs.length) :
    costAt xs i = (xs.get i).1 := by simp [costAt, i.isLt]

private theorem mate_at_fin {xs : GraphCode} (i : Fin xs.length) :
    mateAt xs i = (xs.get i).2 := by simp [mateAt, i.isLt]

/-- Reversing the costs preserves the total degree and the lower bound on size. -/
private theorem degree_of_code {k : ℕ} {xs : GraphCode} (h : validVertexCode k xs) :
    (∑ i, standardCost xs i) = k ∧ xs.length ≤ k := by
  have hcosts : List.ofFn (fun i : Fin xs.length => costAt xs i) = xs.map Prod.fst := by
    simpa only [cost_at_fin, List.get_eq_getElem] using
      (List.ofFn_getElem_eq_map xs Prod.fst)
  have hsum : (∑ i, standardCost xs i) = k := calc
    _ = ∑ i : Fin xs.length, costAt xs i :=
      Equiv.sum_comp Fin.revPerm (fun i : Fin xs.length => costAt xs i)
    _ = k := by
      rw [← List.sum_ofFn, hcosts]
      exact h.1
  refine ⟨hsum, ?_⟩
  have hb : (∑ _i : Fin xs.length, (1 : ℕ)) ≤ ∑ i, standardCost xs i :=
    Finset.sum_le_sum fun i _ => (h.2.2.2.2.1 i.rev).1
  simpa [hsum] using hb

/-- A valid packed-list source code is realized by a standard catalogue contraction. -/
private theorem realize_vertex_code {k : ℕ} {xs : GraphCode} (h : validVertexCode k xs) :
    ∃ e ∈ vertexSamples k xs.length, reverseCode e = xs := by
  classical
  have hp : ∀ i, 0 < standardCost xs i := fun i => (h.2.2.2.2.1 i.rev).1
  have hN := h.2.1
  let κ := OpenCatalogue.kinds (standardCost xs)
  let f (s : codeSlots xs) : codeSlots xs :=
    Classical.choose (slot_exists (mate_spec h (label_hasSlot s)).1)
  have hf (s : codeSlots xs) : slotLabel (f s) = mateLabel xs (slotLabel s) :=
    Classical.choose_spec (slot_exists (mate_spec h (label_hasSlot s)).1)
  have hinv : Function.Involutive f := by
    intro s
    apply slot_label_inj xs
    rw [hf, hf]
    exact (mate_spec h (label_hasSlot s)).2.1
  have hfixed (s : codeSlots xs) : f s ≠ s := fun he =>
    (mate_spec h (label_hasSlot s)).2.2 ((hf s).symm.trans (congrArg slotLabel he))
  let τ : Equiv.Perm (codeSlots xs) := ⟨f, f, hinv, hinv⟩
  let C : WickModel.Contraction 1 1 κ :=
    ⟨(stdSigma κ xs.length false, τ), fun s => ⟨hinv s, hfixed s⟩⟩
  have hstd : OpenCatalogue.Std C := by
    intro z
    change stdSigma κ xs.length false z = _
    rw [stdSigma, dite_eq_left (OpenCatalogue.std_bij (OpenCatalogue.kind_ne _) (by omega))]
    rfl
  have hmate (i : Fin xs.length) (hi : 0 < (κ i).photonSlots) :
      slotLabel (C.1.2 (.inr ⟨i, ⟨0, hi⟩⟩)) = mateAt xs i.rev := by
    change slotLabel (f (.inr ⟨i, ⟨0, hi⟩⟩)) = _
    rw [hf]
    simp [slotLabel, mateLabel]
  have hcov : QED.ChainProof.SetEEnum.SeCovered C := by
    intro t ht
    obtain ⟨i, hit, hpos, hj⟩ := h.2.2.2.2.2 t ht
    have hi : 0 < (κ i).photonSlots := by
      change 0 < (OpenCatalogue.kinds (standardCost xs) i).photonSlots
      rw [slot_count]
      by_contra hn
      have he : costAt xs i.rev % 2 ≠ 1 := by omega
      have := (h.2.2.2.2.1 i.rev).2
      simp only [ite_eq_right he] at this
      omega
    refine ⟨⟨i, ⟨0, hi⟩⟩, hit, ?_⟩
    have hm := hmate i hi
    generalize C.1.2 (.inr ⟨i, ⟨0, hi⟩⟩) = s at hm ⊢
    rcases s with s | ⟨j, s⟩
    · change 0 = _ at hm
      omega
    · change decide (t < j) = true
      apply decide_eq_true
      change t.val < j.val
      change j.rev.val + 1 = mateAt xs i.rev at hm
      rw [Fin.val_rev] at hm
      have := j.isLt
      omega
  have hc : C ∈ OpenCatalogue.standard κ :=
    List.mem_filter.mpr ⟨mem_stdContractions C _ _ hstd, decide_eq_true hcov⟩
  let e : CatalogueEntry 1 := ⟨xs.length, κ, C, OpenCatalogue.grad (standardCost xs)⟩
  refine ⟨e, ?_, ?_⟩
  · have hw : standardCost xs ∈ OpenCatalogue.codes xs.length k :=
      (OpenCatalogue.mem_codes _).mpr ⟨hp, (degree_of_code h).1⟩
    exact List.mem_map.mpr ⟨OpenCatalogue.pack (standardCost xs) C,
      List.mem_flatMap.mpr ⟨_, hw, List.mem_map.mpr ⟨C, hc, rfl⟩⟩, rfl⟩
  · have hread (i : Fin xs.length) :
        (OpenCatalogue.cost e.g i.rev, reversePartner e i.rev) = xs.get i := by
      apply Prod.ext
      · change OpenCatalogue.cost (OpenCatalogue.grad (standardCost xs)) i.rev = _
        rw [OpenCatalogue.cost_grad hp, standardCost, Fin.rev_rev, cost_at_fin]
      · change reversePartner e i.rev = (xs.get i).2
        rw [← mate_at_fin]
        have hslots : (e.kinds i.rev).photonSlots = costAt xs i % 2 := by
          change (OpenCatalogue.kinds (standardCost xs) i.rev).photonSlots = _
          rw [slot_count, Fin.rev_rev]
        unfold reversePartner
        by_cases ho : costAt xs i % 2 = 1
        · have hs : 0 < (e.kinds i.rev).photonSlots := by omega
          rw [dite_eq_left hs]
          have hm := hmate i.rev hs
          rw [Fin.rev_rev] at hm
          change Sum.elim _ _ (C.1.2 (.inr ⟨i.rev, ⟨0, hs⟩⟩)) = _
          generalize C.1.2 (.inr ⟨i.rev, ⟨0, hs⟩⟩) = s at hm ⊢
          rcases s with s | ⟨j, s⟩
          · exact hm
          · change j.rev.val + 1 = mateAt xs i at hm
            rw [Fin.val_rev] at hm
            change xs.length - j.val = mateAt xs i
            have := j.isLt
            omega
        · have hs : ¬ 0 < (e.kinds i.rev).photonSlots := by omega
          rw [dite_eq_right hs]
          exact ((ite_eq_right ho) ▸ (h.2.2.2.2.1 i).2).symm
    change (List.finRange xs.length).reverse.map
      (fun i => (OpenCatalogue.cost e.g i, reversePartner e i)) = xs
    rw [List.finRange_reverse, List.map_map, ← List.ofFn_eq_map]
    change List.ofFn (fun i => (OpenCatalogue.cost e.g i.rev, reversePartner e i.rev)) = xs
    simp only [hread]
    exact List.ofFn_get xs

private theorem valid_mem_vertexCodes {n : ℕ} {xs : GraphCode}
    (h : validVertexCode (2*n+1) xs) : xs ∈ vertexCodes n := by
  obtain ⟨e, he, hcode⟩ := realize_vertex_code h
  apply List.mem_flatMap.mpr
  refine ⟨xs.length, List.mem_range.mpr ?_, List.mem_map.mpr ⟨e, he, hcode⟩⟩
  have hb := (degree_of_code h).2
  omega

/-- The test of the conditions on one vertex: its order is positive, and its partner has it as
partner. -/
def checkSite (xs : GraphCode) (i : ℕ) : Bool :=
  decide (0 < costAt xs i) &&
    (if costAt xs i % 2 == 1 then
      if mateAt xs i == 0 then i == probeOf xs
      else decide (mateAt xs i ≤ xs.length) && (costAt xs (mateAt xs i - 1) % 2 == 1) &&
        (mateAt xs (mateAt xs i - 1) == i + 1) && (mateAt xs i != i + 1)
    else mateAt xs i == 0)

private theorem checkSite_iff (xs : GraphCode) (i : ℕ) :
    checkSite xs i = true ↔ 0 < costAt xs i ∧
      if costAt xs i % 2 = 1 then
        if mateAt xs i = 0 then i = probeOf xs else
          mateAt xs i ≤ xs.length ∧ costAt xs (mateAt xs i - 1) % 2 = 1 ∧
          mateAt xs (mateAt xs i - 1) = i + 1 ∧ mateAt xs i ≠ i + 1
      else mateAt xs i = 0 := by
  by_cases ho : costAt xs i % 2 = 1 <;> by_cases hm : mateAt xs i = 0 <;>
    simp [checkSite, ho, hm, and_assoc]

/-- The test of the conditions `validVertexCode`. -/
def checkValid (k : ℕ) (xs : GraphCode) : Bool :=
  ((xs.map Prod.fst).sum == k) && decide (probeOf xs < xs.length) &&
  (costAt xs (probeOf xs) % 2 == 1) && (mateAt xs (probeOf xs) == 0) &&
  (List.range xs.length).all (checkSite xs) &&
  (List.range (xs.length-1)).all fun t =>
    (List.range (t+1)).any fun i =>
      let j := mateAt xs (xs.length - (i+1))
      decide (0 < j) && decide (t < xs.length - j)

/-- A code that passes the test satisfies `validVertexCode`. -/
theorem checkValid_sound {k : ℕ} {xs : GraphCode} (h : checkValid k xs = true) :
    validVertexCode k xs := by
  simp only [checkValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, checkSite_iff] at h
  obtain ⟨⟨⟨⟨⟨hsum, hp⟩, hodd⟩, hzero⟩, hsite⟩, hcut⟩ := h
  refine ⟨hsum, hp, hodd, hzero, fun i => hsite i i.isLt, ?_⟩
  intro t ht
  obtain ⟨i, hi, hpos, hlt⟩ := hcut t (by omega)
  let j : Fin xs.length := ⟨i, by have := t.isLt; omega⟩
  refine ⟨j, by change i ≤ t.val; omega, ?_⟩
  rw [Fin.val_rev]
  exact ⟨hpos, hlt⟩

/-- The number of vertex graphs, from the count of the catalogue. -/
theorem vertex_length (n : ℕ) :
    (vertexCodes n).length = (OpenCatalogue.census (2*n+1)).1 := by
  rw [OpenCatalogue.first_count, vertexCodes, List.length_flatMap]
  simp only [vertexSamples, List.length_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The test that the codes in `bookCodes` are valid and distinct, and that their number is
`count`. -/
def checkBook (n count : ℕ) : Bool :=
  let xs := bookCodes true n
  let packed := sortedCodes xs
  (xs.length == count) && xs.all (checkValid (2*n+1)) && sameIncreasing 0 packed packed

/-- If the codes in `bookCodes` are valid and distinct and as many as the graphs of the catalogue,
they are the codes of the catalogue. -/
theorem vertex_perm_of_codes {n : ℕ}
    (hnodup : (bookCodes true n).Nodup)
    (hv : ∀ c ∈ bookCodes true n, validVertexCode (2*n+1) c)
    (hlen : (bookCodes true n).length = (vertexCodes n).length) :
    (vertexCodes n).Perm (bookCodes true n) := by
  have hsub : bookCodes true n ⊆ vertexCodes n :=
    fun c hm => valid_mem_vertexCodes (hv c hm)
  obtain ⟨rows, hp, hrows⟩ := List.subperm_iff.mp (hnodup.subperm hsub)
  rw [hrows.eq_of_length (hlen.trans hp.length_eq.symm)]
  exact hp.symm

/-- If the test `checkBook` succeeds with the number of graphs of the catalogue, the codes in
`bookCodes` are the codes of the catalogue. -/
theorem vertex_perm_of_bookCheck {n count : ℕ} (hc : checkBook n count = true)
    (hlen : (OpenCatalogue.census (2*n+1)).1 = count) :
    (vertexCodes n).Perm (bookCodes true n) := by
  simp only [checkBook, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨hl, hv⟩, hs⟩ := hc
  have hsorted : (sortedCodes (bookCodes true n)).Perm ((bookCodes true n).map packCode) :=
    sortCodes_perm _ _
  have hnodup : (bookCodes true n).Nodup :=
    List.Nodup.of_map _ (hsorted.nodup_iff.mp ((sameIncreasing_sound hs).2.2.imp Nat.ne_of_lt))
  exact vertex_perm_of_codes hnodup (fun c hm => checkValid_sound (hv c hm))
    (hl.trans ((vertex_length n).trans hlen).symm)

/-- There are `2` vertex graphs of order `e³` in the catalogue. -/
theorem census_three : (OpenCatalogue.census 3).1 = 2 := by decide +kernel

/-- There are `12` vertex graphs of order `e⁵` in the catalogue. -/
theorem census_five : (OpenCatalogue.census 5).1 = 12 := by decide +kernel

/-- The test for the `2` graphs of order `e³`. -/
theorem book_check_one : checkBook 1 2 = true := by decide +kernel

/-- The test for the `12` graphs of order `e⁵`. -/
theorem book_check_two : checkBook 2 12 = true := by decide +kernel

/-- The test for the `122` graphs of order `e⁷`. -/
theorem book_check_three : checkBook 3 122 = true := by decide +kernel

/-- The code of a number, read from its decimal digits. The first argument bounds the number of
vertices. -/
def unpackCode : ℕ → ℕ → GraphCode
  | 0, _ => []
  | k+1, x =>
    if 1 < x then (x / 10 % 10, x % 10) :: unpackCode k (x/100) else []

/-- The test that a number belongs to a valid code of order `k` in `e`. -/
def checkPacked (k x : ℕ) : Bool :=
  let c := unpackCode 9 x
  (packCode c == x) && checkValid k c

end

end QED.FourLoop.GroupV.Link
