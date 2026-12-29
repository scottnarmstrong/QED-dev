/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# The terms of the self-energies, and of their skeletons with strings

Both sums over words are written as lists of terms, with functions that can be evaluated.

* `WordSum.termSum_selfEnergyTerms`, `WordSum.termSum_skeletonTerms`: the two sums as lists.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical
open scoped BigOperators List

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace WordSum

/-- A list of photons as two complementary parts, in the order of the list. -/
def splits : List Photon → List (List Photon × List Photon)
  | [] => [([], [])]
  | i :: xs => (splits xs).flatMap fun p => [(p.1, i :: p.2), (i :: p.1, p.2)]

/-- The orders of the letters of a list, each order once. The first letter is chosen, then the
others. -/
def orders : ℕ → List Photon → List (List Photon)
  | 0, _ => [[]]
  | n + 1, xs => xs.dedup.flatMap fun i => (orders n (xs.erase i)).map (i :: ·)

/-- Each gap of the word has an open photon. -/
def isCovered (xs : List Photon) : Bool :=
  (List.range (xs.length - 1)).all fun e =>
    xs.any fun i => ((xs.take (e + 1)).count i == 1)

/-- The irreducible words on the photons of a list, as lists. -/
def irreducibleLists (T : List Photon) : List (List Photon) :=
  if T.isEmpty then [] else (orders (2 * T.length) (T ++ T)).filter isCovered

/-- Each proper piece of the word has a photon with exactly one end in it. -/
def isSkeletonList (xs : List Photon) : Bool :=
  (List.range xs.length).all fun a =>
    (List.range (xs.length - a)).all fun e =>
      (e + 1 == xs.length) ||
        let w := (xs.drop a).take (e + 1)
        w.any fun i => w.count i == 1

/-- The words with `j` unit points behind the photons of `w`, none of them at the end. -/
def spreads : List Photon → ℕ → List (List (Point 4))
  | [], j => if j = 0 then [[]] else []
  | x :: xs, j =>
    if xs.isEmpty then (if j = 0 then [[.photon x]] else [])
    else (List.range (j + 1)).flatMap fun m =>
      (spreads xs (j - m)).map fun v => (.photon x :: List.replicate m .unit) ++ v

/-- The ways to write a set as an ordered list of `n` nonempty disjoint parts. -/
def massLabels : ℕ → List Photon → List (List (List Photon))
  | 0, T => if T.isEmpty then [[]] else []
  | n + 1, T => (splits T).flatMap fun (S, R) =>
    if S.isEmpty then [] else (massLabels n R).map (S :: ·)

/-- A term of an expansion: its word, and the sets of photons of its powers of the mass. -/
abbrev Term := (List (Point 4)) × List (List Photon)

/-- A sum of terms, as a list. -/
abbrev Terms := List Term

/-- The product of two sums: words and lists of parts are joined. -/
def mulTerms (a b : Terms) : Terms :=
  a.flatMap fun x => b.map fun y => (x.1 ++ y.1, x.2 ++ y.2)

/-- The terms of the self-energies on `T`, for a given list of irreducible words. -/
def selfEnergyTermsOf (photonLists : List Photon → List (List Photon)) (T : List Photon) :
    Terms :=
  (splits T).flatMap fun (U, X) =>
    (List.range 5).flatMap fun j =>
      (massLabels j X).flatMap fun labels =>
        (photonLists U).flatMap fun w => (spreads w j).map fun v => (v, labels)

/-- The terms of the self-energies on `T`. -/
def selfEnergyTerms := selfEnergyTermsOf irreducibleLists

/-- The terms of a string. The last insertion is split off at each step. -/
def stringTerms : ℕ → List Photon → Terms
  | 0, T => if T.isEmpty then [([], [])] else []
  | n + 1, T => if T.isEmpty then [([], [])] else
    (splits T).flatMap fun (U, R) =>
      if U.isEmpty then [] else
        mulTerms (stringTerms n R) (selfEnergyTerms U ++ [([.unit], [U])])

/-- The terms of a skeleton with a string in each gap. The first gap takes a part of the photons,
the others share the rest. -/
def fillTerms : List Photon → List Photon → Terms
  | [], T => if T.isEmpty then [([], [])] else []
  | i :: w, T =>
    if w.isEmpty then (if T.isEmpty then [([.photon i], [])] else [])
    else (splits T).flatMap fun (S, R) =>
      mulTerms [([.photon i], [])] (mulTerms (stringTerms S.length S)
          (fillTerms w R))

/-- The terms of all skeletons with strings in their gaps, for a given list of irreducible words.
-/
def skeletonTermsOf (photonLists : List Photon → List (List Photon)) (T : List Photon) :
    Terms :=
  (splits T).flatMap fun (U, X) =>
    ((photonLists U).filter isSkeletonList).flatMap fun w => fillTerms w X

/-- The terms of all skeletons with strings in their gaps. -/
def skeletonTerms := skeletonTermsOf irreducibleLists

section Indexing

/-- The first parts of the splittings are the sublists. -/
private theorem map_fst_splits (T : List Photon) : (splits T).map Prod.fst =
    T.sublists := by
  induction T with
  | nil => rfl
  | cons i T ih =>
    rw [splits, List.sublists_cons, ← ih]
    simp only [List.bind_eq_flatMap, List.map_flatMap, List.flatMap_map, List.map_cons,
      List.map_nil]

/-- A sublist of a list without repetition is found by its members. -/
theorem filter_mem_eq_of_sublist {U T : List Photon} (hT : T.Nodup) (hU : U <+ T) :
    T.filter (fun i => decide (i ∈ U)) = U := by
  have h := hU.filter (fun i => decide (i ∈ U))
  have hf : U.filter (fun i => decide (i ∈ U)) = U :=
    List.filter_eq_self.mpr (fun i hi => decide_eq_true hi)
  rw [hf] at h
  symm
  apply h.eq_of_length
  rw [← List.toFinset_card_of_nodup (hU.nodup hT), ← List.toFinset_card_of_nodup (hT.filter _)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hi => ⟨hU.subset hi, hi⟩, And.right⟩

/-- The two parts of a splitting are sublists, and the second is the complement of the first. -/
theorem splits_complement {T : List Photon} (hT : T.Nodup) {p : List Photon × List Photon}
    (hp : p ∈ splits T) : p.1 <+ T ∧ p.2 <+ T ∧ p.2.toFinset = T.toFinset \ p.1.toFinset :=
        by
  induction T generalizing p with
  | nil =>
    have he : p = ([], []) := by simpa [splits] using hp
    subst p
    simp
  | cons i T ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hT
    rw [splits, List.mem_flatMap] at hp
    obtain ⟨⟨S, R⟩, hp, he⟩ := hp
    obtain ⟨hS, hR, h⟩ := ih hn hp
    change S <+ T at hS
    change R <+ T at hR
    change R.toFinset = T.toFinset \ S.toFinset at h
    have hiS : i ∉ S.toFinset := fun hm => hi (hS.subset (List.mem_toFinset.mp hm))
    have hiT : i ∉ T.toFinset := by simpa using hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨hS.cons i, hR.cons_cons i, ?_⟩
      change (i :: R).toFinset = (i :: T).toFinset \ S.toFinset
      rw [List.toFinset_cons, List.toFinset_cons, h]
      ext j
      by_cases hji : j = i <;> simp [hji, hiS]
    · refine ⟨hS.cons_cons i, hR.cons i, ?_⟩
      change R.toFinset = (i :: T).toFinset \ (i :: S).toFinset
      rw [List.toFinset_cons, List.toFinset_cons, h]
      ext j
      by_cases hji : j = i <;> simp [hji, hiT]

/-- The first parts of the splittings are all subsets, each once. -/
private theorem splits_powerset {T : List Photon} (hT : T.Nodup) :
    ((splits T).map fun p => p.1.toFinset).Nodup ∧
    ((splits T).map fun p => p.1.toFinset).toFinset = T.toFinset.powerset := by
  have hmap : (splits T).map (fun p => p.1.toFinset) = T.sublists.map List.toFinset := by
    rw [← map_fst_splits T, List.map_map]
    rfl
  rw [hmap]
  constructor
  · apply (List.nodup_sublists.mpr hT).map_on
    intro U hU V hV he
    rw [← filter_mem_eq_of_sublist hT (List.mem_sublists.mp hU),
      ← filter_mem_eq_of_sublist hT (List.mem_sublists.mp hV)]
    simp only [← List.mem_toFinset, he]
  · ext U
    simp only [List.mem_toFinset, List.mem_map, List.mem_sublists, Finset.mem_powerset]
    constructor
    · rintro ⟨V, hV, rfl⟩ i hi
      exact List.mem_toFinset.mpr (hV.subset (List.mem_toFinset.mp hi))
    · intro hU
      refine ⟨T.filter (fun i => decide (i ∈ U)), List.filter_sublist, ?_⟩
      ext i
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (hU hi), hi⟩⟩

/-- A sum over the subsets is a sum over the splittings. -/
private theorem sum_splits {M : Type*} [AddCommMonoid M] {T : List Photon} (hT : T.Nodup)
    {g : List Photon × List Photon → M} {f : Finset Photon → M}
    (h : ∀ p, p.1.Nodup → p.2.Nodup →
      p.2.toFinset = T.toFinset \ p.1.toFinset → g p = f p.1.toFinset) :
    ((splits T).map g).sum = ∑ U ∈ T.toFinset.powerset, f U := by
  obtain ⟨hn, he⟩ := splits_powerset hT
  rw [← he, List.sum_toFinset _ hn, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hm
  obtain ⟨hS, hR, heq⟩ := splits_complement hT hm
  exact h p (hS.nodup hT) (hR.nodup hT) heq

/-- `orders` contains the permutations of the list. -/
theorem mem_orders {n : ℕ} {xs w : List Photon} (hn : xs.length = n) :
    w ∈ orders n xs ↔ w.Perm xs := by
  induction n generalizing xs w with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hn
    subst xs
    simp [orders]
  | succ n ih =>
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, hm⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      have hi' := List.mem_dedup.mp hi
      have hl : (xs.erase i).length = n := by rw [List.length_erase_of_mem hi', hn]; rfl
      exact List.cons_perm_iff_perm_erase.mpr ⟨hi', (ih hl).mp hv⟩
    · intro h
      cases w with
      | nil => simpa [hn] using h.length_eq
      | cons i v =>
        obtain ⟨hi, hv⟩ := List.cons_perm_iff_perm_erase.mp h
        have hl : (xs.erase i).length = n := by rw [List.length_erase_of_mem hi, hn]; rfl
        exact ⟨i, List.mem_dedup.mpr hi, List.mem_map.mpr ⟨v, (ih hl).mpr hv, rfl⟩⟩

/-- Each order occurs once. -/
private theorem nodup_orders (n : ℕ) (xs : List Photon) : (orders n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [orders]
  | succ n ih =>
    rw [orders, List.nodup_flatMap]
    refine ⟨fun i _ => (ih _).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    apply (List.nodup_dedup xs).imp
    intro i j hne
    apply List.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, _, he⟩ := List.mem_map.mp hj
    exact hne (List.cons.inj he).1.symm

/-- The meaning of `isCovered`. -/
private theorem isCovered_iff (w : List Photon) :
    isCovered w = true ↔ ∀ j : ℕ, 0 < j → j < w.length → ∃ i ∈ w, (w.take j).count i = 1 :=
        by
  simp only [isCovered, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · intro h j hj hlt
    have he := h (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at he
  · intro h e he
    exact h (e + 1) (by omega) (by omega)

/-- An irreducible word has two ends of each photon. -/
private theorem length_of_isIrreducibleWord {T : Finset Photon} {w : List Photon} (h :
    GroupV.IsIrreducibleWord T w) :
    w.length = 2 * T.card := by
  rw [← List.sum_toFinset_count_eq_length w, h.2.1]
  calc
    _ = ∑ _ ∈ T, (2 : ℕ) := Finset.sum_congr rfl fun i hi => h.2.2.1 i hi
    _ = 2 * T.card := by simp [Nat.mul_comm]

/-- `irreducibleLists` contains exactly the irreducible words. -/
theorem mem_irreducibleLists {T w : List Photon} (hT : T.Nodup) :
    w ∈ irreducibleLists T ↔ GroupV.IsIrreducibleWord T.toFinset w := by
  by_cases h0 : T = []
  · subst T
    simp [irreducibleLists, GroupV.IsIrreducibleWord]
  have hlen : (T ++ T).length = 2 * T.length := by simp [Nat.two_mul]
  simp only [irreducibleLists, List.isEmpty_eq_false_iff.mpr h0, Bool.false_eq_true,
      ite_false,
    List.mem_filter, mem_orders hlen, isCovered_iff, GroupV.IsIrreducibleWord,
        List.toFinset_nonempty_iff,
    List.mem_toFinset]
  constructor
  · rintro ⟨hp, hc⟩
    have hs : w.toFinset = T.toFinset := by
      ext i
      simpa using hp.mem_iff (a := i)
    refine ⟨h0, hs, fun i hi => ?_, fun j hj hlt => ?_⟩
    · simpa [List.count_append, List.count_eq_one_of_mem hT hi] using hp.count_eq i
    · obtain ⟨i, hi, he⟩ := hc j hj hlt
      exact ⟨i, by simpa using hp.mem_iff.mp hi, he⟩
  · rintro ⟨_, hs, hn, hc⟩
    have he (i : Photon) : i ∈ w ↔ i ∈ T := by simpa using Finset.ext_iff.mp hs i
    refine ⟨List.perm_iff_count.mpr fun i => ?_, fun j hj hlt => ?_⟩
    · by_cases hi : i ∈ T
      · simp [List.count_append, hn i hi, List.count_eq_one_of_mem hT hi]
      · simp [List.count_append, List.count_eq_zero.mpr hi,
          List.count_eq_zero.mpr (mt (he i).mp hi)]
    · obtain ⟨i, hi, hh⟩ := hc j hj hlt
      exact ⟨i, (he i).mpr hi, hh⟩

/-- A sum over the irreducible words as a sum over a list. -/
private theorem sum_irreducibleLists {M : Type*} [AddCommMonoid M] {T : List Photon} (hT :
    T.Nodup)
    (f : List Photon → M) :
    ((irreducibleLists T).map f).sum = ∑ w ∈ irreducibleWords T.toFinset,
        f (List.ofFn w) := by
  classical
  have hn : (irreducibleLists T).Nodup := by
    unfold irreducibleLists
    split
    · simp
    · exact (nodup_orders _ _).filter _
  have he : (irreducibleLists T).toFinset =
      (irreducibleWords T.toFinset).image List.ofFn := by
    ext w
    rw [List.mem_toFinset, mem_irreducibleLists hT]
    constructor
    · intro hw
      let f (i : Fin (2 * T.toFinset.card)) : Photon :=
          w.get (Fin.cast (length_of_isIrreducibleWord hw).symm i)
      have hf : List.ofFn f = w := by
        rw [← List.ofFn_get w]
        exact (List.ofFn_congr (length_of_isIrreducibleWord hw) w.get).symm
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ hw⟩, hf⟩
    · intro hw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hf).2
  rw [← List.sum_toFinset f hn, he, Finset.sum_image]
  exact fun _ _ _ _ he => List.ofFn_injective he

/-- The number of ends of a photon in a word of photons. -/
theorem count_map_photon (w : List Photon) (i : Photon) :
    (w.map Word.Point.photon).count (.photon i) = w.count i :=
  List.count_map_of_injective w Word.Point.photon (fun _ _ h => Word.Point.photon.inj h) i

/-- `isSkeletonList` is `IsSkeleton` for words of photons. -/
private theorem isSkeletonList_iff (xs : List Photon) :
    isSkeletonList xs = true ↔ IsSkeleton (xs.map Word.Point.photon) := by
  simp only [isSkeletonList, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true]
  constructor
  · intro h a b w he hn hw _
    have hl := congrArg List.length he
    simp only [List.length_map, List.length_append] at hl
    have hp := List.length_pos_iff.mpr hn
    have hs : (((xs.drop a.length).take w.length).map Word.Point.photon) = w := by
      rw [List.map_take, List.map_drop, he, List.append_assoc, List.drop_left, List.take_left]
    have hlt : w.length < xs.length := by
      by_contra! hn'
      have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
      have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
      exact hw (by simpa [ha, hb] using he.symm)
    obtain ⟨i, _, hi⟩ := (h a.length (by omega) (w.length - 1) (by omega)).resolve_left (by omega)
    rw [show w.length - 1 + 1 = w.length by omega] at hi
    exact ⟨i, by rw [← hs, count_map_photon, hi]⟩
  · intro h a ha e he
    by_cases hfull : e + 1 = xs.length
    · exact Or.inl hfull
    · right
      let w := (xs.drop a).take (e + 1)
      have hlen : w.length = e + 1 := List.length_take_of_le (by
        rw [List.length_drop]; omega)
      have hp : xs = xs.take a ++ w ++ (xs.drop a).drop (e + 1) := by
        rw [show w = (xs.drop a).take (e + 1) from rfl, List.append_assoc, List.take_append_drop,
            List.take_append_drop]
      have hd : xs.map Word.Point.photon = (xs.take a).map Word.Point.photon ++ w.map
          Word.Point.photon ++
          ((xs.drop a).drop (e + 1)).map Word.Point.photon := by
        simpa only [List.map_append] using congrArg (List.map Word.Point.photon) hp
      obtain ⟨i, hi⟩ := h _ _ _ hd (by simp [List.ne_nil_iff_length_pos, hlen])
        (fun hh => hfull (by simpa [hlen] using congrArg List.length hh)) (by simp)
      rw [count_map_photon] at hi
      have hm : i ∈ w := List.count_pos_iff.mp (by rw [hi]; decide)
      exact ⟨i, hm, hi⟩

open scoped Classical in
/-- A sum over the irreducible skeletons as a sum over a list. -/
private theorem sum_skeletonLists {M : Type*} [AddCommMonoid M] {T : List Photon}
    (hT : T.Nodup) (f : List Photon → M) :
    (((irreducibleLists T).filter isSkeletonList).map f).sum =
      ∑ w ∈ irreducibleWords T.toFinset with IsSkeleton ((List.ofFn w).map Word.Point.photon),
          f (List.ofFn w) := by
  classical
  have h (xs : List (List Photon)) : ((xs.filter isSkeletonList).map f).sum =
      (xs.map fun w => if IsSkeleton (w.map Word.Point.photon) then f w else 0).sum := by
    induction xs with
    | nil => rfl
    | cons w ws ih =>
      cases hw : isSkeletonList w
      · have hn := mt (isSkeletonList_iff w).mpr (by simp [hw])
        simp [hw, hn, ih]
      · simp [hw, (isSkeletonList_iff w).mp hw, ih]
  rw [h, sum_irreducibleLists hT, Finset.sum_filter]

end Indexing

section Allocations

/-- A sum over `0, …, n - 1` as a sum over a list. -/
private theorem sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  have h : (List.range n).toFinset = Finset.range n := by ext j; simp
  rw [← h, List.sum_toFinset f List.nodup_range]

/-- A sum over a list that is joined from several lists. -/
private theorem sum_map_flatMap {α β M : Type*} [AddMonoid M]
    (xs : List α) (g : α → List β) (f : β → M) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  simp [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]

/-- A word with units begins with its first photon and the units behind it. -/
private theorem insertUnits_cons (i : Photon) (xs : List Photon)
    (a : Fin ((markedWord xs none).length + 1) → Fin 5) :
    insertUnits (markedWord (i :: xs) none) a =
      (.photon i :: List.replicate (a 0).val .unit) ++ insertUnits (markedWord xs none) (Fin.tail
          a) := by
  change insertUnits (some i :: markedWord xs none) a = _
  simp [insertUnits, List.ofFn_succ, Fin.tail, Point.ofMark]

/-- There is no unit behind the last photon. -/
private def LastEqZero {n : ℕ} (a : Fin n → Fin 5) : Prop :=
  ∀ i, i.val + 1 = n → a i = 0

/-- The condition for the last photon does not depend on the first photon. -/
private theorem lastEqZero_cons {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → Fin 5) :
    LastEqZero a ↔ LastEqZero (Fin.tail a) := by
  have hn0 : n ≠ 0 := by omega
  simp only [LastEqZero, Fin.forall_fin_succ]
  simp [Fin.tail, hn0]

/-- A sum over the numbers `m ≤ j`, for `j ≤ 4`. -/
private theorem sum_fin_five {M : Type*} [AddCommMonoid M] (j : ℕ) (hj : j ≤ 4)
    (f : ℕ → M) :
    (∑ m : Fin 5, if m.val ≤ j then f m.val else 0) = ((List.range (j + 1)).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ j then f m else 0), ← Finset.sum_filter,
    sum_map_range]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The first photon takes `m` of the units, the rest of the word takes the others. -/
private theorem sum_insertUnits_cons {M : Type*} [AddCommMonoid M] (i : Photon) {xs :
    List Photon}
    (hx : xs ≠ []) (j : ℕ) (hj : j ≤ 4) (f : List (Point 4) → M) :
    (∑ a : Fin ((markedWord xs none).length + 1) → Fin 5,
      if LastEqZero a ∧ (∑ k, (a k).val) = j then f (insertUnits (markedWord (i :: xs)
          none) a) else 0) =
    ((List.range (j + 1)).map fun m =>
      ∑ a : Fin (markedWord xs none).length → Fin 5,
        if LastEqZero a ∧ (∑ k, (a k).val) = j - m then
          f ((.photon i :: List.replicate m .unit) ++ insertUnits (markedWord xs none) a) else
              0).sum := by
  classical
  have hn : 0 < (markedWord xs none).length := by simpa [markedWord, List.length_pos_iff] using hx
  rw [← (Fin.consEquiv (fun _ : Fin ((markedWord xs none).length + 1) => Fin 5)).sum_comp,
    Fintype.sum_prod_type, ← sum_fin_five j hj]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Fin.consEquiv_apply, insertUnits_cons, Fin.cons_zero,
    lastEqZero_cons hn, Fin.sum_univ_succ, Fin.cons_succ]
  by_cases hm : m.val ≤ j
  · rw [ite_eq_left hm]
    apply Finset.sum_congr rfl
    intro a _
    have hb : m.val + (∑ k, (a k).val) = j ↔ (∑ k, (a k).val) = j - m.val := by omega
    have ht : Fin.tail ((Fin.consEquiv (fun _ : Fin ((markedWord xs none).length +
        1) => Fin 5)) (m, a)) =
        a := Fin.tail_cons (α := fun _ : Fin ((markedWord xs none).length + 1) => Fin 5) m a
    rw [ht]
    exact ite_cond_congr (propext (and_congr Iff.rfl hb))
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro a _
    exact ite_eq_right fun h => hm (by have := h.2; omega)

/-- A sum over `spreads` as a sum over the numbers of units behind the photons. -/
private theorem sum_spreads_eq {M : Type*} [AddCommMonoid M] (w : List Photon) (j :
    ℕ) (hj : j ≤ 4)
    (f : List (Point 4) → M) :
    (∑ a : Fin (markedWord w none).length → Fin 5,
      if LastEqZero a ∧ (∑ k, (a k).val) = j then f (insertUnits (markedWord w none) a)
          else 0) =
    ((spreads w j).map f).sum := by
  classical
  induction w generalizing j f with
  | nil =>
    change (∑ a : Fin 0 → Fin 5,
      if LastEqZero a ∧ (∑ k, (a k).val) = j then f (insertUnits [] a) else 0) = _
    by_cases h : j = 0 <;> simp [spreads, insertUnits, LastEqZero, h, eq_comm]
  | cons i xs ih =>
    by_cases h : xs = []
    · subst xs
      change (∑ a : Fin 1 → Fin 5,
        if LastEqZero a ∧ (∑ k, (a k).val) =
            j then f (insertUnits (markedWord [i] none) a) else 0) = _
      rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin 5)).sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single (0 : Fin 5)]
      · by_cases hz : j = 0 <;>
          simp [Fin.consEquiv_apply, LastEqZero, Fin.forall_fin_succ, markedWord,
              insertUnits, Point.ofMark,
            spreads, hz, eq_comm]
      · intro m _ hne
        simp [Fin.consEquiv_apply, LastEqZero, Fin.forall_fin_succ, hne]
      · simp
    · change (∑ a : Fin ((markedWord xs none).length + 1) → Fin 5,
        if LastEqZero a ∧ (∑ k, (a k).val) =
            j then f (insertUnits (markedWord (i :: xs) none) a) else 0) = _
      rw [sum_insertUnits_cons i h j hj f, spreads, ite_eq_right (by simp [h]),
          sum_map_flatMap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro m _
      rw [List.map_map]
      refine Eq.trans ?_ (ih (j - m) (by omega) (f ∘ fun v => (.photon i :: List.replicate m .unit)
          ++ v))
      apply Finset.sum_congr rfl
      intro a _
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- A sum over `spreads` as a sum over the units of a marked word. -/
private theorem sum_spreads {M : Type*} [AddCommMonoid M] (w : List Photon) (j : ℕ) (hj :
    j ≤ 4)
    (f : List (Point 4) → M) :
    ((spreads w j).map f).sum =
      ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
          f (insertUnits (markedWord w none) a) := by
  classical
  rw [← sum_spreads_eq w j hj f, Reference.massOrders, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  have hg (i : Fin (markedWord w none).length) : ¬ (markedWord w none).length ≤ i.val :=
      i.isLt.not_ge
  simp only [Fin.isLt, ite_true, hg, ite_false, Finset.sum_const_zero, and_true]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end Allocations

section Evaluation

/-- The product of the coefficients of the mass for a list of parts. -/
noncomputable def massValue (m : Series) (labels : List (List Photon)) : ℂ :=
  (labels.map fun S => m S.toFinset).prod

/-- The value of a term in the algebra of words. -/
noncomputable def termValue (m : Series) (x : Term) : FormalWords :=
  massValue m x.2 • FormalWords.single x.1

/-- The value of a sum of terms. -/
noncomputable def termSum (m : Series) (xs : Terms) : FormalWords :=
  (xs.map (termValue m)).sum

/-- The empty word is the unit. -/
private theorem wordMonomial_nil : FormalWords.single [] = 1 := rfl

/-- The product of two words is the joined word. -/
private theorem wordMonomial_append (v w : List (Point 4)) : FormalWords.single (v ++ w) =
    FormalWords.single v * FormalWords.single w := by
  simp [FormalWords.single, FreeMonoid.ofList_append, MonoidAlgebra.single_mul_single]

/-- The value of a product of two terms. -/
private theorem termValue_append (m : Series) (x y : Term) :
    termValue m (x.1 ++ y.1, x.2 ++ y.2) = termValue m x * termValue m y :=
        by
  simp only [termValue, massValue, List.map_append, List.prod_append,
      wordMonomial_append]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The value of a product of two sums. -/
private theorem termSum_mulTerms (m : Series) (xs ys : Terms) :
    termSum m (mulTerms xs ys) = termSum m xs * termSum m ys := by
  simp only [mulTerms, termSum, sum_map_flatMap, List.map_map,
      Function.comp_def,
    termValue_append, List.sum_map_mul_left, List.sum_map_mul_right]

/-- The value of a sum of two lists. -/
private theorem termSum_append (m : Series) (xs ys : Terms) :
    termSum m (xs ++ ys) = termSum m xs + termSum m ys := by
  simp [termSum]

/-- The value of a list that is joined from several lists. -/
private theorem termSum_flatMap {α : Type*} (m : Series) (xs : List α) (f : α →
    Terms) :
    termSum m (xs.flatMap f) = (xs.map fun a => termSum m (f a)).sum :=
  sum_map_flatMap xs f (termValue m)

/-- The coefficient of a list of parts, with the first part split off. -/
private theorem massValue_cons (m : Series) (S : List Photon) (xs : List (List Photon)) :
    massValue m (S :: xs) = m S.toFinset * massValue m xs := rfl

/-- The sum over the ordered parts is the power of the mass series. -/
private theorem sum_massValue (m : Series) (hm : m ∅ = 0) (j : ℕ)
    {T : List Photon} (hT : T.Nodup) :
    ((massLabels j T).map (massValue m)).sum = GroupV.Series.pow m j T.toFinset :=
        by
  induction j generalizing T with
  | zero =>
    by_cases h : T = []
    · subst T
      simp [massLabels, massValue, GroupV.Series.pow, GroupV.Series.one]
    · simp [massLabels, List.isEmpty_eq_false_iff.mpr h, GroupV.Series.pow,
        GroupV.Series.one, h]
  | succ j ih =>
    rw [massLabels, sum_map_flatMap, GroupV.Series.pow, GroupV.Series.mul]
    apply sum_splits hT
    intro ⟨S, R⟩ _ hR he
    dsimp only at he ⊢
    rw [← he]
    by_cases h : S = []
    · simp [h, hm]
    · simp only [List.isEmpty_eq_false_iff.mpr h, Bool.false_eq_true, ite_false,
        List.map_map, Function.comp_def, massValue_cons, List.sum_map_mul_left, ih hR]

/-- The terms of all words for one list of parts. -/
private theorem termSum_spreads (m : Series) {U : List Photon} (hU : U.Nodup)
    (j : ℕ) (hj : j ≤ 4) (labels : List (List Photon)) :
    ((irreducibleLists U).map fun w => termSum m ((spreads w j).map fun v
        => (v, labels))).sum =
      massValue m labels • ∑ f ∈ irreducibleWords U.toFinset,
        ∑ a ∈ Reference.massOrders (markedWord (List.ofFn f) none) (markedWord (List.ofFn f)
            none).length j 0,
          FormalWords.single (insertUnits (markedWord (List.ofFn f) none) a) := by
  rw [sum_irreducibleLists hU, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [termSum, List.map_map, sum_spreads _ j hj, Finset.smul_sum]
  rfl

/-- The value of `selfEnergyTerms`. -/
theorem termSum_selfEnergyTerms (m : Series) (hm : m ∅ = 0) {T : List Photon}
    (hT : T.Nodup) :
    termSum m (selfEnergyTerms T) = FormalWords.proper m T.toFinset := by
  simp only [selfEnergyTerms, selfEnergyTermsOf, termSum_flatMap,
      FormalWords.proper]
  apply sum_splits hT
  intro ⟨U, X⟩ hU hX he
  dsimp only at he ⊢
  rw [← he, sum_map_range, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj'
  have hj : j ≤ 4 := by have := Finset.mem_range.mp hj'; omega
  simp only [termSum_spreads m hU j hj]
  rw [← Finset.smul_sum, ← sum_massValue m hm j hX, List.sum_smul, List.map_map]
  rfl

/-- The value of `stringTerms` is a string. -/
private theorem termSum_stringTerms (m : Series) (hm : m ∅ = 0) (n : ℕ)
    {T : List Photon} (hT : T.Nodup) :
    termSum m (stringTerms n T) = FormalWords.string m n T.toFinset := by
  induction n generalizing T with
  | zero =>
    by_cases h : T = []
    · subst T
      simp [stringTerms, termSum, termValue, massValue,
          FormalWords.string, wordMonomial_nil]
    · simp [stringTerms, termSum, FormalWords.string,
        List.isEmpty_eq_false_iff.mpr h, h]
  | succ n ih =>
    by_cases h : T = []
    · subst T
      simp [stringTerms, termSum, termValue, massValue,
          FormalWords.string, wordMonomial_nil]
    · rw [stringTerms, ite_eq_right (by simp [h]), termSum_flatMap,
        FormalWords.string,
        ite_eq_right (by simpa using h), Finset.sum_filter]
      apply sum_splits hT
      intro ⟨U, R⟩ hU hR heq
      dsimp only at heq ⊢
      rw [← heq]
      by_cases he : U = []
      · simp [he, termSum]
      · have hne : U.toFinset.Nonempty := (List.toFinset_nonempty_iff U).mpr he
        rw [ite_eq_right (by simp [he]), ite_eq_left hne, termSum_mulTerms, ih hR]
        rw [termSum_append, termSum_selfEnergyTerms m hm hU]
        simp [termSum, termValue, massValue]

end Evaluation

section Fillings

/-- The fillings of `n + 1` gaps: a set for the first gap and a filling of the others. -/
private theorem fillings_cons {n : ℕ} (X S : Finset Photon) (A : Fin n → Finset Photon) :
    Fin.cons S A ∈ gapFillings (n + 1) X ↔ S ⊆ X ∧ A ∈ gapFillings n (X \ S) := by
  classical
  have hUnion : Finset.univ.biUnion (Fin.cons S A) = S ∪ Finset.univ.biUnion A := by
    ext i
    simp [Finset.mem_biUnion, Fin.exists_fin_succ]
  have hDisj :
      (∀ i k : Fin (n + 1), i ≠ k → Disjoint ((Fin.cons S A : Fin (n + 1) → Finset Photon) i)
        ((Fin.cons S A : Fin (n + 1) → Finset Photon) k)) ↔
      (∀ i, Disjoint S (A i)) ∧ (∀ i k, i ≠ k → Disjoint (A i) (A k)) := by
    constructor
    · intro h
      exact ⟨fun i => h 0 i.succ (Fin.succ_ne_zero i).symm,
        fun i k hne => h i.succ k.succ (fun he => hne (Fin.succ_inj.mp he))⟩
    · rintro ⟨hS, hA⟩ i k hne
      cases i using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ k => simpa only [Fin.cons_zero, Fin.cons_succ] using hS k
      | succ i =>
        cases k using Fin.cases with
        | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using (hS i).symm
        | succ k =>
          simpa only [Fin.cons_succ] using hA i k (fun he => hne (congrArg Fin.succ he))
  simp only [gapFillings, Finset.mem_filter, Finset.mem_univ, true_and, hUnion, hDisj]
  constructor
  · rintro ⟨⟨hS, hp⟩, hX⟩
    refine ⟨fun i hi => hX ▸ Finset.mem_union_left _ hi, hp, ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_sdiff.mpr ⟨hX ▸ Finset.mem_union_right _ hi,
        fun he => Finset.disjoint_left.mp (hS j) he hj⟩
    · intro hi
      obtain ⟨hiX, hiS⟩ := Finset.mem_sdiff.mp hi
      rw [← hX, Finset.mem_union] at hiX
      exact hiX.resolve_left hiS
  · rintro ⟨hSX, hp, hX⟩
    refine ⟨⟨fun j => Finset.disjoint_left.mpr fun i hi hj => ?_, hp⟩, ?_⟩
    · have hi' : i ∈ X \ S := hX ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
      exact (Finset.mem_sdiff.mp hi').2 hi
    · rw [hX]
      ext i
      by_cases hi : i ∈ S
      · simp [hi, hSX hi]
      · simp [hi]

/-- A sum over the fillings of `n + 1` gaps. -/
private theorem sum_fillings_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (X : Finset Photon)
    (g : (Fin (n + 1) → Finset Photon) → M) :
    ∑ A ∈ gapFillings (n + 1) X, g A =
      ∑ S ∈ X.powerset, ∑ A ∈ gapFillings n (X \ S), g (Fin.cons S A) := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun A => ⟨A 0, Fin.tail A⟩)
    (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    rw [Finset.mem_sigma, Finset.mem_powerset, ← fillings_cons, Fin.cons_self_tail]
    exact ha
  · intro p hp
    simpa only [Finset.mem_sigma, Finset.mem_powerset, ← fillings_cons] using hp
  · intro A _
    exact Fin.cons_self_tail A
  · rintro ⟨S, A⟩ _
    simp
  · intro A _
    rw [Fin.cons_self_tail]

/-- Without gaps there is one filling, for the empty set. -/
private theorem fillings_zero (X : Finset Photon) :
    gapFillings 0 X = if X = ∅ then {Fin.elim0} else ∅ := by
  classical
  by_cases h : X = ∅
  · simp [gapFillings, h]
    exact Subsingleton.elim _ _
  · simp [gapFillings, eq_comm, h]

/-- The first photon and the string behind it are split off. -/
private theorem filledWord_cons (m : Series) (i : Photon) (w : List Photon) {n : ℕ} (S :
    Finset Photon)
    (A : Fin n → Finset Photon) :
    FormalWords.filled m (i :: w) (n + 1) (Fin.cons S A) =
      FormalWords.single [.photon i] * (FormalWords.string m S.card S * FormalWords.filled m w n A)
          := by
  unfold FormalWords.filled
  rw [List.ofFn_succ, List.prod_cons]
  let C : Fin (n + 1) → Finset Photon := Fin.cons S A
  have ht (k : Fin w.length) :
      (if h : k.succ.val < n + 1 then
        FormalWords.string m (C ⟨k.succ.val, h⟩).card (C ⟨k.succ.val, h⟩) else 1) =
      (if h : k.val < n then FormalWords.string m (A ⟨k.val, h⟩).card (A ⟨k.val, h⟩) else 1) := by
    by_cases hk : k.val < n
    · have hk' : k.succ.val < n + 1 := Nat.succ_lt_succ hk
      rw [dite_eq_left hk', dite_eq_left hk]
      have he : (⟨k.succ.val, hk'⟩ : Fin (n + 1)) = (⟨k.val, hk⟩ : Fin n).succ := rfl
      simp only [he, C, Fin.cons_succ]
    · simp [hk, Fin.val_succ]
  simp only [List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, Nat.zero_lt_succ,
    List.getElem_cons_succ, Fin.val_succ, ← mul_assoc]
  congr 2
  apply congrArg List.ofFn
  funext k
  exact congrArg (FormalWords.single [.photon (w.get k)] * ·) (ht k)

/-- The value of `fillTerms` is the sum over all fillings. -/
private theorem termSum_fillTerms (m : Series) (hm : m ∅ = 0) (w : List Photon)
    {T : List Photon} (hT : T.Nodup) :
    termSum m (fillTerms w T) =
      ∑ A ∈ gapFillings (w.length - 1) T.toFinset, FormalWords.filled m w (w.length - 1) A := by
  classical
  induction w generalizing T with
  | nil =>
    by_cases he : T = [] <;>
      simp [fillTerms, he, termSum, termValue, massValue,
          wordMonomial_nil, fillings_zero, FormalWords.filled,
        List.isEmpty_eq_false_iff.mpr]
  | cons i w ih =>
    by_cases hw : w = []
    · subst w
      by_cases he : T = [] <;>
        simp [fillTerms, he, termSum, termValue, massValue,
            fillings_zero, FormalWords.filled,
          List.isEmpty_eq_false_iff.mpr, List.ofFn_succ]
    · have hlen : (i :: w).length - 1 = (w.length - 1) + 1 := by
        have := List.length_pos_iff.mpr hw
        simp only [List.length_cons]
        omega
      rw [fillTerms, ite_eq_right (by simp [hw]), termSum_flatMap, hlen,
          sum_fillings_succ]
      apply sum_splits hT
      intro ⟨S, R⟩ hS hR he
      dsimp only at he ⊢
      rw [← he]
      have hcard := List.toFinset_card_of_nodup hS
      simp only [termSum_mulTerms, hcard.symm, termSum_stringTerms m hm _ hS, ih hR]
      have hph : termSum m [([.photon i], [])] = FormalWords.single [.photon i] := by
        simp [termSum, termValue, massValue]
      simp only [hph, Finset.mul_sum, filledWord_cons]

open scoped Classical in
/-- The value of `skeletonTerms`. -/
theorem termSum_skeletonTerms (m : Series) (hm : m ∅ = 0) {T : List Photon}
    (hT : T.Nodup) :
    termSum m (skeletonTerms T) =
      ∑ U ∈ T.toFinset.powerset,
        ∑ f ∈ irreducibleWords U with IsSkeleton ((List.ofFn f).map Word.Point.photon),
          ∑ A ∈ gapFillings (2 * U.card - 1) (T.toFinset \ U),
              FormalWords.filled m (List.ofFn f) _ A := by
  classical
  simp only [skeletonTerms, skeletonTermsOf, termSum_flatMap]
  apply sum_splits hT
  intro ⟨U, X⟩ hU hX he
  dsimp only at he ⊢
  rw [← he, sum_skeletonLists hU]
  apply Finset.sum_congr rfl
  intro f _
  let g (n : ℕ) :=
    ∑ A ∈ gapFillings (n - 1) X.toFinset, FormalWords.filled m (List.ofFn f) (n - 1) A
  exact (termSum_fillTerms m hm (List.ofFn f) hX).trans (congrArg g (List.length_ofFn (f :=
      f)))

end Fillings

section Certificate

/-- A filter that depends only on the first index can be applied before the expansion. -/
theorem filter_flatMap_of_key {α β : Type*} (xs : List α) (f : α → List β)
    (p : β → Bool) (key : α → Bool)
    (h : ∀ a ∈ xs, ∀ b ∈ f a, p b = key a) :
    (xs.flatMap f).filter p = (xs.filter key).flatMap f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have hx := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases he : key a
    · have hnil : (f a).filter p = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by simp [ha b hb, he]
      simp [List.filter_append, hx, he, hnil]
    · have hall : (f a).filter p = f a :=
        List.filter_eq_self.mpr fun b hb => by simp [ha b hb, he]
      simp [List.filter_append, hx, he, hall]

end Certificate

/-- The photons with an odd number of ends in the word, as the bits of a number. -/
def parityMask : List Photon → ℕ
  | [] => 0
  | i :: w => (2 ^ i.val) ^^^ parityMask w

/-- A bit of `parityMask` is the parity of the number of ends. -/
private theorem testBit_parityMask (w : List Photon) (k : ℕ) :
    (parityMask w).testBit k = ((w.countP fun i => i.val == k) % 2 == 1) := by
  induction w with
  | nil => simp [parityMask]
  | cons i w ih =>
    rw [parityMask, Nat.testBit_xor, Nat.testBit_two_pow, ih, List.countP_cons]
    by_cases h : i.val = k
    · have parity (n : ℕ) : ((n + 1) % 2 = 1) ↔ ¬(n % 2 = 1) := by omega
      apply Bool.eq_iff_iff.mpr
      simp [h, parity]
    · simp [h]

/-- The number of ends of a photon, counted by its number. -/
private theorem countP_val_eq (w : List Photon) (i : Photon) :
    (w.countP fun j => j.val == i.val) = w.count i := by
  rw [List.count_eq_countP]
  congr 1

/-- If each photon has at most two ends, the mask is not zero exactly if some photon has one end.
-/
private theorem parityMask_ne_zero_iff {xs ys : List Photon} (hs : ys <+ xs) (hb : ∀ i,
    xs.count i ≤ 2) :
    (parityMask ys != 0) = xs.any (fun i => ys.count i == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, List.any_eq_true, beq_iff_eq]
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_parityMask, Nat.zero_testBit, beq_eq_false_iff_ne]
    by_cases hk : k < 4
    · let i : Photon := ⟨k, hk⟩
      change (ys.countP (fun j => j.val == i.val)) % 2 ≠ 1
      rw [countP_val_eq]
      have hi : ys.count i ≤ 2 := (hs.count_le i).trans (hb i)
      have hne : ys.count i ≠ 1 := fun hc =>
        h i (hs.subset (List.count_pos_iff.mp (by omega))) hc
      omega
    · have hz : (ys.countP fun j => j.val == k) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i _
        have hi := i.isLt
        exact fun he => (by omega : i.val ≠ k) (beq_iff_eq.mp he)
      simp [hz]
  · rintro ⟨i, _, hi⟩ hz
    have h := congrArg (fun n : ℕ => n.testBit i.val) hz
    simp [testBit_parityMask, countP_val_eq, hi] at h

/-- `isCovered`, with masks. -/
def isCoveredFast (xs : List Photon) : Bool :=
  (List.range (xs.length - 1)).all fun e => parityMask (xs.take (e + 1)) != 0

/-- `isSkeletonList`, with masks. -/
def isSkeletonFast (xs : List Photon) : Bool :=
  (List.range xs.length).all fun a =>
    (List.range (xs.length - a)).all fun e =>
      (e + 1 == xs.length) || parityMask ((xs.drop a).take (e + 1)) != 0

/-- The two tests of the gaps agree. -/
theorem isCoveredFast_eq {xs : List Photon} (hb : ∀ i, xs.count i ≤ 2) :
    isCoveredFast xs = isCovered xs := by
  unfold isCoveredFast isCovered
  congr 1
  funext e
  exact parityMask_ne_zero_iff (List.take_sublist _ _) hb

/-- The two tests for skeletons agree. -/
theorem isSkeletonFast_eq {xs : List Photon} (hb : ∀ i, xs.count i ≤ 2) :
    isSkeletonFast xs = isSkeletonList xs := by
  unfold isSkeletonFast isSkeletonList
  congr 1
  funext a
  congr 1
  funext e
  let w := (xs.drop a).take (e + 1)
  have hsub : w <+ xs := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  rw [parityMask_ne_zero_iff (List.Sublist.refl w) (fun i => (hsub.count_le i).trans (hb
      i))]

/-- The photon of a point, if it is one. -/
def photonOf : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- Reads one photon: it is the first of the photons that have not yet occurred, or it has occurred
before. -/
def nextFresh (fresh : List Photon) (i : Photon) : Option (List Photon) :=
  if fresh.head? == some i then some fresh.tail
  else if fresh.contains i then none else some fresh

/-- The photons of the list occur for the first time in the given order, and all of them occur. -/
def inOrder : List Photon → List Photon → Bool
  | [], fresh => fresh.isEmpty
  | i :: w, fresh =>
    match nextFresh fresh i with
    | none => false
    | some rest => inOrder w rest

/-- The photons occur for the first time in the given order; the last ones may be missing. -/
def inOrderPrefix : List Photon → List Photon → Bool
  | [], _ => true
  | i :: w, fresh =>
    match nextFresh fresh i with
    | none => false
    | some rest => inOrderPrefix w rest

/-- `isCanonical`, in one step. -/
def isCanonicalFast (T : List Photon) (q : Term) : Bool :=
  inOrderPrefix (q.1.filterMap photonOf) T

/-- The photons of the word are the first ones of `T`, and they occur for the first time in the
order of `T`. -/
def isCanonical (T : List Photon) (q : Term) : Bool :=
  let w := q.1.filterMap photonOf
  let used := T.filter fun i => w.contains i
  (used == T.take used.length) && inOrder w used

/-- The orders of a list in which the photons occur for the first time in the given order. -/
def ordersFresh : ℕ → List Photon → List Photon → List (List Photon)
  | 0, _, fresh => if fresh.isEmpty then [[]] else []
  | n + 1, xs, fresh => xs.dedup.flatMap fun i =>
    match nextFresh fresh i with
    | none => []
    | some rest => (ordersFresh n (xs.erase i) rest).map (i :: ·)

/-- The irreducible words in which the photons occur for the first time in the given order. -/
def irreducibleListsFresh (T : List Photon) : List (List Photon) :=
  if T.isEmpty then [] else (ordersFresh (2 * T.length) (T ++ T) T).filter
      isCoveredFast

/-- The terms for the photons `U` in the word and `X` in the mass. -/
def selfEnergyBlock (photonLists : List Photon → List (List Photon)) (U X : List Photon) :
    Terms :=
  (List.range 5).flatMap fun j =>
    (massLabels j X).flatMap fun labels =>
      (photonLists U).flatMap fun w => (spreads w j).map fun v => (v, labels)

/-- The canonical terms of the self-energies. -/
def canonicalSelfEnergyTerms (T : List Photon) : Terms :=
  (splits T).flatMap fun (U, X) =>
    if U == T.take U.length then
      if X.isEmpty then (irreducibleListsFresh U).map fun w => (w.map Word.Point.photon, [])
      else selfEnergyBlock irreducibleListsFresh U X
    else []

/-- The canonical terms of the skeletons with strings. -/
def canonicalSkeletonTerms (T : List Photon) : Terms :=
  ((splits T).filter fun p => p.1.head? == T.head?).flatMap fun (U, X) =>
    if X.isEmpty then ((irreducibleListsFresh U).filter isSkeletonFast).map fun w
        => (w.map Word.Point.photon, [])
    else (((irreducibleListsFresh U).filter isSkeletonFast).flatMap fun w =>
        fillTerms w X).filter
      (isCanonicalFast T)

end WordSum

end

end QED.FourLoop.GroupV.SoftLimit
