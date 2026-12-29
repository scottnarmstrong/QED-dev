/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# The terms of a half, and of its skeletons with strings

* `HalfWordSum.eval_halfTerms`, `HalfWordSum.eval_skeletonTerms`: the two sums as lists of terms.
* `HalfWordSum.perm_map`: the lists are compatible with permutations of the photons.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace HalfWordSum

/-- The photons of a set as a list, in their fixed order. -/
def photonList (X : Finset Photon) : List Photon :=
  (List.finRange 4).filter (· ∈ X)

/-- `photonList X` has the members of `X`. -/
@[simp] theorem mem_photonList (X : Finset Photon) (i : Photon) :
    i ∈ photonList X ↔ i ∈ X := by simp [photonList]

/-- `photonList` has no repetition. -/
theorem nodup_photonList (X : Finset Photon) : (photonList X).Nodup :=
  (List.nodup_finRange 4).filter _

/-- `photonList X` as a set is `X`. -/
theorem toFinset_photonList (X : Finset Photon) : (photonList X).toFinset =
    X := by
  ext i
  simp

/-- The length of `photonList X` is the number of photons of `X`. -/
private theorem length_photonList (X : Finset Photon) :
    (photonList X).length = X.card := by
  rw [← List.toFinset_card_of_nodup (nodup_photonList X),
      toFinset_photonList]

/-- All sets of photons, as a list. -/
def allSets : List (Finset Photon) :=
  (List.finRange 4).sublists.map List.toFinset

/-- `allSets` has no repetition. -/
private theorem nodup_allSets : allSets.Nodup := by decide +kernel

/-- `allSets` contains every set of photons. -/
private theorem mem_allSets (X : Finset Photon) : X ∈ allSets :=
  List.mem_map.mpr ⟨photonList X, List.mem_sublists.mpr List.filter_sublist,
    toFinset_photonList X⟩

/-- The subsets of a set, as a list. -/
def subsets (X : Finset Photon) : List (Finset Photon) :=
  allSets.filter (· ⊆ X)

/-- `subsets X` contains exactly the subsets of `X`. -/
@[simp] theorem mem_subsets (X U : Finset Photon) :
    U ∈ subsets X ↔ U ⊆ X := by
  simp [subsets, mem_allSets]

/-- `subsets` has no repetition. -/
theorem nodup_subsets (X : Finset Photon) : (subsets X).Nodup :=
  nodup_allSets.filter _

/-- A sum over a list without repetition as a sum over a finite set. -/
private theorem sum_map_eq_sum {α β R : Type*} [AddCommMonoid R]
    (s : Finset α) (l : List β) (e : α ↪ β) (nd : l.Nodup)
    (mem : ∀ b, b ∈ l ↔ ∃ a ∈ s, e a = b) (f : β → R) :
    (l.map f).sum = ∑ a ∈ s, f (e a) := by
  classical
  have h : l.toFinset = s.map e := by
    ext b
    simpa using mem b
  rw [← List.sum_toFinset f nd, h, Finset.sum_map]

/-- A sum over the subsets as a sum over the list. -/
private theorem sum_subsets {R : Type*} [AddCommMonoid R] (X : Finset Photon)
    (f : Finset Photon → R) :
    ((subsets X).map f).sum = ∑ U ∈ X.powerset, f U := by
  simpa using sum_map_eq_sum X.powerset (subsets X)
      (Function.Embedding.refl _)
    (nodup_subsets X) (by simp) f

/-- The nonempty subsets of a set, as a list. -/
def nonemptySubsets (X : Finset Photon) : List (Finset Photon) :=
  (subsets X).filter fun U => decide U.Nonempty

/-- A sum over the nonempty subsets as a sum over the list. -/
private theorem sum_nonemptySubsets {R : Type*} [AddCommMonoid R] (X : Finset Photon)
    (f : Finset Photon → R) :
    ((nonemptySubsets X).map f).sum = ∑ U ∈ X.powerset with U.Nonempty, f U := by
  classical
  simpa using sum_map_eq_sum (X.powerset.filter Finset.Nonempty)
      (nonemptySubsets X)
    (Function.Embedding.refl _) ((nodup_subsets X).filter _)
    (by simp [nonemptySubsets]) f

/-- The words of length `n` with letters from a list, each letter at most as often as in the list.
The first letter is chosen, then the others. -/
def arrange : ℕ → List Photon → List (List Photon)
  | 0, _ => [[]]
  | n + 1, pool =>
      ((List.finRange 4).filter (· ∈ pool)).flatMap fun i =>
        (arrange n (pool.erase i)).map (i :: ·)

/-- `arrange` contains the permutations of the list. -/
theorem mem_arrange (pool w : List Photon) :
    w ∈ arrange pool.length pool ↔ w.Perm pool := by
  generalize hn : pool.length = n
  induction n generalizing pool w with
  | zero =>
    have : pool = [] := List.length_eq_zero_iff.mp hn
    subst pool
    simp [arrange]
  | succ n ih =>
    rw [arrange]
    simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_map]
    have eraseLen {i : Photon} (hi : i ∈ pool) : (pool.erase i).length = n := by
      simpa [hn] using List.length_erase_of_mem hi
    constructor
    · rintro ⟨i, hi, t, ht, rfl⟩
      exact ((ih _ _ (eraseLen hi)).mp ht).cons i |>.trans (List.perm_cons_erase hi).symm
    · intro hp
      cases w with
      | nil => simpa [hn] using hp.length_eq
      | cons i t =>
        have hi := hp.mem_iff.mp (List.mem_cons_self)
        exact ⟨i, hi, t, (ih _ _ (eraseLen hi)).mpr
          (hp.trans (List.perm_cons_erase hi)).cons_inv, rfl⟩

/-- `arrange` has no repetition. -/
theorem nodup_arrange (n : ℕ) (pool : List Photon) :
    (arrange n pool).Nodup := by
  induction n generalizing pool with
  | zero => simp [arrange]
  | succ n ih =>
    rw [arrange, List.nodup_flatMap]
    refine ⟨fun i _ => (ih _).map List.cons_injective, ?_⟩
    apply ((List.nodup_finRange 4).filter _).imp
    intro a b hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨l, _, rfl⟩ ⟨r, _, hr⟩
    exact hab (List.cons.inj hr).1.symm

/-- The ends of the photons: one for each photon of `Z`, two for each photon of `U`. -/
def ends (Z U : Finset Photon) : List Photon :=
  photonList Z ++ photonList U ++ photonList U

/-- The number of ends. -/
private theorem length_ends (Z U : Finset Photon) :
    (ends Z U).length = Z.card + 2 * U.card := by
  simp [ends, two_mul, length_photonList]

/-- The number of ends of one photon. -/
theorem count_ends (Z U : Finset Photon) (i : Photon) :
    (ends Z U).count i = (if i ∈ Z then 1 else 0) + (if i ∈ U then 2 else 0) := by
  have hs (T : Finset Photon) : (photonList T).count i = if i ∈ T then 1 else 0 := by
    by_cases hi : i ∈ T
    · have hmem : i ∈ photonList T := (mem_photonList T i).mpr hi
      have hpos := List.count_pos_iff.mpr hmem
      have hle := List.nodup_iff_count_le_one.mp (nodup_photonList T) i
      rw [ite_eq_left hi]
      omega
    · simp [hi, List.count_eq_zero.mpr (mt (mem_photonList T i).mp hi)]
  simp only [ends, List.count_append, hs]
  split <;> split <;> omega

/-- The words with these ends are described by the counts of their photons. -/
private theorem perm_ends_iff {Z U : Finset Photon} (h : Disjoint Z U) (w :
    List Photon) :
    w.Perm (ends Z U) ↔
      w.toFinset = Z ∪ U ∧ (∀ i ∈ Z, w.count i = 1) ∧ (∀ i ∈ U, w.count i = 2) := by
  rw [List.perm_iff_count]
  simp_rw [count_ends]
  have hd := Finset.disjoint_left.mp h
  constructor
  · intro he
    refine ⟨?_, ?_, ?_⟩
    · ext i
      simp only [List.mem_toFinset, Finset.mem_union, ← List.count_pos_iff, he]
      by_cases hz : i ∈ Z <;> by_cases hu : i ∈ U <;> simp [hz, hu]
    · intro i hi
      simp [he, hi, hd hi]
    · intro i hi
      have hn : i ∉ Z := fun hz => hd hz hi
      simp [he, hi, hn]
  · rintro ⟨hs, hz, hu⟩ i
    by_cases hi : i ∈ Z
    · simp [hi, hd hi, hz i hi]
    by_cases hj : i ∈ U
    · simp [hj, hi, hu i hj]
    · have hn : i ∉ w := by
        rw [← List.mem_toFinset, hs]
        simp [hi, hj]
      simp [hi, hj, List.count_eq_zero.mpr hn]

/-- Each gap of the word has an open photon. If `closed`, the end of the word is not a gap. -/
def hasOpenPhotons (closed : Bool) (w : List Photon) : Bool :=
  (List.range (w.length - (if closed then 1 else 0))).all fun k =>
    (List.finRange 4).any fun i => (w.take (k + 1)).count i == 1

/-- The meaning of `hasOpenPhotons`. -/
private theorem hasOpenPhotons_iff (closed : Bool) (w : List Photon) (T : Finset Photon)
    (h : w.toFinset = T) :
    hasOpenPhotons closed w = true ↔
      ∀ k, 0 < k → k ≤ w.length - (if closed then 1 else 0) →
        ∃ i ∈ T, (w.take k).count i = 1 := by
  simp only [hasOpenPhotons, List.all_eq_true, List.mem_range, List.any_eq_true,
    List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · intro H k hk hbound
    obtain ⟨i, hi⟩ := H (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hi
    refine ⟨i, ?_, hi⟩
    rw [← h, List.mem_toFinset]
    exact List.mem_of_mem_take (List.count_pos_iff.mp (by omega : 0 < (w.take k).count i))
  · intro H k hk
    obtain ⟨i, _, hi⟩ := H (k + 1) (by omega) (by omega)
    exact ⟨i, hi⟩

/-- The half words with the crossing photons `Z` and the side photons `U`, as a list. -/
def halves (Z U : Finset Photon) : List (List Photon) :=
  let pool := ends Z U
  (arrange pool.length pool).filter (hasOpenPhotons false)

/-- The irreducible words on `U`, as a list. -/
def irreducibles (U : Finset Photon) : List (List Photon) :=
  if U = ∅ then [] else
    let pool := ends ∅ U
    (arrange pool.length pool).filter (hasOpenPhotons true)

/-- `halves Z U` contains exactly the words of `halfWords Z U`. -/
private theorem mem_halves {Z U : Finset Photon} (h : Disjoint Z U) (w : List Photon) :
    w ∈ halves Z U ↔
      ∃ f ∈ halfWords Z U, List.ofFn f = w := by
  have test (v : List Photon) (hv : v.toFinset = Z ∪ U) :=
      hasOpenPhotons_iff false v _ hv
  simp only [halves, List.mem_filter, mem_arrange,
      perm_ends_iff h]
  simp only [halfWords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hs, hz, hu⟩, hp⟩
    have hl := ((perm_ends_iff h w).mpr ⟨hs, hz,
        hu⟩).length_eq.trans (length_ends Z U)
    let f (i : Fin (Z.card + 2 * U.card)) := w.get (i.cast hl.symm)
    have hw : List.ofFn f = w := by
      rw [List.ofFn_congr hl.symm]
      simp [f]
    refine ⟨f, ?_, hw⟩
    rw [hw]
    exact ⟨hs, hz, hu, by simpa using (test w hs).mp hp⟩
  · rintro ⟨f, ⟨hs, hz, hu, hp⟩, rfl⟩
    exact ⟨⟨hs, hz, hu⟩, (test _ hs).mpr (by simpa using hp)⟩

/-- `irreducibles U` contains exactly the words of `irreducibleWords U`. -/
private theorem mem_irreducibles (U : Finset Photon) (w : List Photon) :
    w ∈ irreducibles U ↔ ∃ f ∈ irreducibleWords U, List.ofFn f = w := by
  have hd : Disjoint (∅ : Finset Photon) U := by simp
  have test (v : List Photon) (hv : v.toFinset = U) := hasOpenPhotons_iff true v _ hv
  simp only [irreducibleWords, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [GroupV.IsIrreducibleWord]
  by_cases he : U = ∅
  · subst U
    simp [irreducibles]
  have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  simp only [irreducibles, ite_eq_right he, List.mem_filter, mem_arrange,
      perm_ends_iff hd,
    Finset.empty_union, Finset.notMem_empty, false_implies, implies_true, true_and]
  constructor
  · rintro ⟨⟨hs, hc⟩, hp⟩
    have hperm := (perm_ends_iff hd w).mpr ⟨by simpa using hs, by simp, hc⟩
    have hl : w.length = 2 * U.card := by simpa [length_ends] using hperm.length_eq
    let f (i : Fin (2 * U.card)) := w.get (i.cast hl.symm)
    have hw : List.ofFn f = w := by
      rw [List.ofFn_congr hl.symm]
      simp [f]
    refine ⟨f, ?_, hw⟩
    rw [hw]
    refine ⟨hne, hs, hc, fun k hk hlt => (test w hs).mp hp k hk ?_⟩
    simp only [ite_true]
    omega
  · rintro ⟨f, ⟨_, hs, hc, hp⟩, rfl⟩
    refine ⟨⟨hs, hc⟩, (test _ hs).mpr (fun k hk hle => hp k hk ?_)⟩
    simp only [ite_true] at hle
    omega

/-- `halves` has no repetition. -/
private theorem nodup_halves (Z U : Finset Photon) : (halves Z U).Nodup :=
  (nodup_arrange _ _).filter _

/-- `irreducibles` has no repetition. -/
private theorem nodup_irreducibles (U : Finset Photon) :
    (irreducibles U).Nodup := by
  unfold irreducibles
  split
  · exact List.nodup_nil
  · exact (nodup_arrange _ _).filter _

/-- The lists of `n` numbers with the sum `j`. -/
def counts : ℕ → ℕ → List (List ℕ)
  | 0, j => if j = 0 then [[]] else []
  | n + 1, j => (List.range (j + 1)).flatMap fun k =>
      (counts n (j - k)).map (k :: ·)

/-- The meaning of `counts`. -/
theorem mem_counts (n j : ℕ) (l : List ℕ) :
    l ∈ counts n j ↔ l.length = n ∧ l.sum = j := by
  induction n generalizing j l with
  | zero =>
    cases l <;> by_cases h : j = 0 <;> simp [counts, h, eq_comm]
  | succ n ih =>
    simp only [counts, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    cases l with
    | nil => simp
    | cons k l =>
      simp only [List.cons.injEq, exists_eq_right_right, List.length_cons,
        Nat.add_right_cancel_iff, List.sum_cons]
      omega

/-- `counts` has no repetition. -/
private theorem nodup_counts (n j : ℕ) : (counts n j).Nodup := by
  induction n generalizing j with
  | zero => by_cases h : j = 0 <;> simp [counts, h]
  | succ n ih =>
    rw [counts, List.nodup_flatMap]
    refine ⟨fun k _ => (ih _).map List.cons_injective, ?_⟩
    apply List.nodup_range.imp
    intro a b hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨l, _, rfl⟩ ⟨r, _, hr⟩
    exact hab (List.cons.inj hr).1.symm

/-- The numbers of units behind the points of a word, as a list. -/
private def countList {n : ℕ} (a : Fin n → Fin 5) : List ℕ :=
  List.ofFn fun i => (a i).val

/-- `countList` is injective. -/
private theorem countList_injective (n : ℕ) :
    Function.Injective (@countList n) := by
  intro a b h
  have he := List.ofFn_injective h
  exact funext fun i => Fin.ext (congrFun he i)

/-- The number of all units. -/
private theorem sum_countList {n : ℕ} (a : Fin n → Fin 5) :
    (countList a).sum = ∑ i, (a i).val := List.sum_ofFn

/-- For `j < 5` all lists of `counts n j` come from numbers in `Fin 5`. -/
private theorem mem_counts_iff_countList (n j : ℕ) (hj : j < 5) (l : List ℕ) :
    l ∈ counts n j ↔
      ∃ a : Fin n → Fin 5, (∑ i, (a i).val) = j ∧ countList a = l := by
  rw [mem_counts]
  constructor
  · rintro ⟨hl, hs⟩
    let a (i : Fin n) : Fin 5 :=
      ⟨l.get (i.cast hl.symm), (List.le_sum_of_mem (List.get_mem _ _)).trans_lt (hs ▸ hj)⟩
    have he : countList a = l := by
      unfold countList
      rw [List.ofFn_congr hl.symm]
      simp [a]
    exact ⟨a, by rw [← sum_countList, he, hs], he⟩
  · rintro ⟨a, hs, rfl⟩
    exact ⟨List.length_ofFn, (sum_countList a).trans hs⟩

/-- The lists of `counts n j` whose last number is zero. -/
def closedCounts (n j : ℕ) : List (List ℕ) :=
  (counts n j).filter fun l => decide (l.getLast?.getD 0 = 0)

/-- The last number is zero if there is no unit behind the last photon. -/
private theorem getLast_countList {n : ℕ} (a : Fin n → Fin 5) :
    ((countList a).getLast?.getD 0) = 0 ↔ ∀ i, i.val + 1 = n → a i = 0 := by
  cases n with
  | zero => simp [countList]
  | succ n =>
    rw [countList, List.ofFn_succ', List.concat_eq_append]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    constructor
    · intro h i hi
      have he : i = Fin.last n := Fin.ext (by simp; omega)
      rw [he]
      exact Fin.ext h
    · intro h
      exact congrArg Fin.val (h (Fin.last n) rfl)

/-- The meaning of `closedCounts`. -/
private theorem mem_closedCounts (v : List (Option Photon)) (j : ℕ) (hj : j < 5) (l :
    List ℕ) :
    l ∈ closedCounts v.length j ↔
      ∃ a ∈ Reference.massOrders v v.length j 0, countList a = l := by
  simp only [closedCounts, List.mem_filter,
      mem_counts_iff_countList _ _ hj, decide_eq_true_eq,
    Reference.massOrders, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Fin.isLt, Nat.not_le.mpr, ite_true, ite_false, Finset.sum_const_zero, and_true]
  constructor
  · rintro ⟨⟨a, hs, rfl⟩, hl⟩
    exact ⟨a, ⟨(getLast_countList a).mp hl, hs⟩, rfl⟩
  · rintro ⟨a, ⟨hl, hs⟩, rfl⟩
    exact ⟨⟨a, hs, rfl⟩, (getLast_countList a).mpr hl⟩

/-- The ways to write a set as an ordered list of `n` nonempty disjoint parts. -/
def massLabels : ℕ → Finset Photon → List (List (Finset Photon))
  | 0, X => if X = ∅ then [[]] else []
  | n + 1, X => (nonemptySubsets X).flatMap fun U =>
      (massLabels n (X \ U)).map (U :: ·)

/-- The sum over the ordered parts is the power of the mass series. -/
private theorem sum_massLabels (m : Series) (hm : m ∅ = 0) (n : ℕ) (X : Finset Photon) :
    ((massLabels n X).map fun L => (L.map m).prod).sum = GroupV.Series.pow m n X := by
  classical
  induction n generalizing X with
  | zero => by_cases h : X = ∅ <;> simp [massLabels, GroupV.Series.pow,
      GroupV.Series.one, h]
  | succ n ih =>
    have hsum : ∀ (L : List (Finset Photon)) (g : Finset Photon → List (List (Finset Photon))),
        ((L.flatMap g).map fun K => (K.map m).prod).sum =
          (L.map fun U => ((g U).map fun K => (K.map m).prod).sum).sum := by
      intro L g
      induction L with
      | nil => simp
      | cons U L ihL => simp [ihL]
    simp only [massLabels, hsum, List.map_map, Function.comp_def, List.map_cons,
      List.prod_cons, List.sum_map_mul_left, ih, sum_nonemptySubsets,
          GroupV.Series.pow, GroupV.Series.mul]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : U.Nonempty
    · simp [hU]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hU, hm]

/-- A term of an expansion: the sets of photons of its powers of the mass, and its word. -/
abbrev Term := List (Finset Photon) × (List (Point 4))

/-- The value of a term in the algebra of words. -/
noncomputable def evalTerm (m : Series) (t : Term) : FormalWords :=
  (t.1.map m).prod • FormalWords.single t.2

/-- The value of a sum of terms. -/
noncomputable def eval (m : Series) (ts : List Term) : FormalWords :=
  (ts.map (evalTerm m)).sum

/-- The product of two terms. -/
def concat (x y : Term) : Term :=
  (x.1 ++ y.1, x.2 ++ y.2)

/-- The product of two sums of terms. -/
def mulTerms (xs ys : List Term) : List Term :=
  xs.flatMap fun x => ys.map (concat x)

/-- The value of a sum of two lists. -/
private theorem eval_append (m : Series) (xs ys : List Term) :
    eval m (xs ++ ys) = eval m xs + eval m ys := by
  simp [eval]

/-- The value of a list that is joined from several lists. -/
private theorem eval_flatMap {α : Type*} (m : Series)
    (l : List α) (f : α → List Term) :
    eval m (l.flatMap f) = (l.map fun x => eval m (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [eval_append, ih]

/-- The value of a product of two terms. -/
private theorem evalTerm_concat (m : Series) (x y : Term) :
    evalTerm m (concat x y) =
        evalTerm m x * evalTerm m y := by
  simp only [evalTerm, concat, List.map_append, List.prod_append,
      FormalWords.single,
    FreeMonoid.ofList_append, smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]

/-- The value of a product of two sums. -/
private theorem eval_mulTerms (m : Series) (xs ys : List Term) :
    eval m (mulTerms xs ys) =
        eval m xs * eval m ys := by
  rw [mulTerms, eval_flatMap]
  simp only [eval, List.map_map, Function.comp_def, evalTerm_concat,
    List.sum_map_mul_left, List.sum_map_mul_right]

/-- The value of all terms with the same word. -/
private theorem eval_map_word (m : Series) (L : List (List (Finset Photon))) (v :
    List (Point 4)) :
    eval m (L.map fun l => (l, v)) =
      ((L.map fun l => (l.map m).prod).sum) • FormalWords.single v := by
  induction L with
  | nil => simp [eval]
  | cons l L ih => simp [eval, evalTerm, add_smul] at ih ⊢; rw [ih]

/-- A word of photons with the given numbers of units behind its photons. -/
def wordWithUnits (w : List Photon) (l : List ℕ) : List (Point 4) :=
  (List.zipWith (fun i n => Word.Point.photon i :: List.replicate n .unit) w l).flatten

/-- `List.zipWith` for two lists that are given by functions. -/
private theorem zipWith_ofFn {α β γ : Type*} (g : α → β → γ)
    {n : ℕ} (a : Fin n → α) (b : Fin n → β) :
    List.zipWith g (List.ofFn a) (List.ofFn b) = List.ofFn fun i => g (a i) (b i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

/-- `wordWithUnits` for a word that is given by a function. -/
private theorem wordWithUnits_ofFn {n : ℕ} (f : Fin n → Photon) (a : Fin n → Fin 5) :
    wordWithUnits (List.ofFn f) (countList a) =
      (List.ofFn fun e => Word.Point.photon (f e) :: List.replicate (a e).val .unit).flatten := by
  rw [wordWithUnits, countList, zipWith_ofFn]

/-- `wordWithUnits` is `insertUnits` for a word without external vertex. -/
private theorem wordWithUnits_eq_insertUnits (w : List Photon)
    (a : Fin (markedWord w none).length → Fin 5) :
    wordWithUnits w (countList a) = insertUnits (markedWord w none) a := by
  have hw : w.length = (markedWord w none).length := by simp [markedWord]
  have hf : List.ofFn (fun i : Fin (markedWord w none).length => w.get (i.cast hw.symm)) = w := by
    rw [List.ofFn_congr hw.symm]
    simp
  conv_lhs =>
    arg 1
    rw [← hf]
  rw [wordWithUnits_ofFn]
  unfold insertUnits
  congr 1
  apply congrArg List.ofFn
  funext i
  have hi : i.val < (w.map some).length := by simpa [markedWord] using i.isLt
  change (Word.Point.photon (w[(i.cast hw.symm).val]'(i.cast hw.symm).isLt) :: _) =
    Point.ofMark ((w.map some)[i.val]'hi) :: _
  rw [List.getElem_map]
  rfl

/-- The terms of one word, for given numbers of units and given parts of the mass. -/
def decorate (w : List Photon) (counts : List (List ℕ)) (labels :
    List (List (Finset Photon))) :
    List Term :=
  if labels.isEmpty then [] else
    counts.flatMap fun l => labels.map fun L => (L, wordWithUnits w l)

/-- The value of `decorate`. -/
private theorem eval_decorate (m : Series) (w : List Photon) (counts : List (List ℕ))
    (labels : List (List (Finset Photon))) :
    eval m (decorate w counts labels) =
      ((labels.map fun L => (L.map m).prod).sum) •
        (counts.map fun l => FormalWords.single (wordWithUnits w l)).sum := by
  cases labels with
  | nil => simp [decorate, eval]
  | cons L labels =>
    simp only [decorate, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      eval_flatMap, eval_map_word]
    set c := (List.map (fun l => (List.map m l).prod) (L :: labels)).sum
    induction counts with
    | nil => simp
    | cons l counts ih =>
      simp only [List.map_cons, List.sum_cons, ih, smul_add]

/-- A sum over `0, …, n - 1` as a sum over a list. -/
private theorem sum_map_range {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  simpa using sum_map_eq_sum (Finset.range n) (List.range n) (Function.Embedding.refl _)
    List.nodup_range (by simp) f

/-- The sum over the units of an irreducible word. -/
private theorem sum_closedCounts (w : List Photon) (j : ℕ) (hj : j < 5) :
    ((closedCounts w.length j).map fun l => FormalWords.single
        (wordWithUnits w l)).sum =
      ∑ a ∈ Reference.massOrders (markedWord w none) (markedWord w none).length j 0,
        FormalWords.single (insertUnits (markedWord w none) a) := by
  have hl : w.length = (markedWord w none).length := by simp [markedWord]
  rw [hl]
  simpa only [Function.Embedding.coeFn_mk, wordWithUnits_eq_insertUnits] using
      sum_map_eq_sum
    (Reference.massOrders (markedWord w none) (markedWord w none).length j 0)
    (closedCounts (markedWord w none).length j)
    ⟨countList, countList_injective _⟩ ((nodup_counts _
        _).filter _)
    (fun l => mem_closedCounts (markedWord w none) j hj l) (fun l => FormalWords.single
        (wordWithUnits w l))

/-- The terms of the self-energies on `B`. -/
def selfEnergyTerms (B : Finset Photon) : List Term :=
  (subsets B).flatMap fun U =>
    (irreducibles U).flatMap fun w =>
      (List.range 5).flatMap fun j =>
        decorate w (closedCounts w.length j) (massLabels j (B \
            U))

/-- The value of `selfEnergyTerms`. -/
private theorem eval_selfEnergyTerms (m : Series) (hm : m ∅ = 0) (B : Finset Photon) :
    eval m (selfEnergyTerms B) = FormalWords.proper m B := by
  classical
  simp only [selfEnergyTerms, eval_flatMap, sum_subsets,
      FormalWords.proper]
  apply Finset.sum_congr rfl
  intro U _
  rw [sum_map_eq_sum (irreducibleWords U) (irreducibles U) ⟨List.ofFn,
      List.ofFn_injective⟩
    (nodup_irreducibles U) (mem_irreducibles U)]
  apply Finset.sum_congr rfl
  intro f _
  rw [sum_map_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.Embedding.coeFn_mk]
  rw [eval_decorate, sum_massLabels m hm,
      sum_closedCounts _ _ (Finset.mem_range.mp hj)]

/-- The terms of a string on `B`. -/
def stringTerms : ℕ → Finset Photon → List Term
  | 0, B => if B = ∅ then [([], [])] else []
  | n + 1, B => if B = ∅ then [([], [])] else
      (nonemptySubsets B).flatMap fun U =>
        mulTerms (stringTerms n (B \ U)) (selfEnergyTerms U ++
            [([U], [.unit])])

/-- The empty word is the unit. -/
private theorem wordMonomial_nil : FormalWords.single [] = 1 := rfl

/-- The value of `stringTerms`. -/
private theorem eval_stringTerms (m : Series) (hm : m ∅ = 0) (n : ℕ) (B :
    Finset Photon) :
    eval m (stringTerms n B) = FormalWords.string m n B := by
  classical
  induction n generalizing B with
  | zero =>
    by_cases h : B = ∅ <;> simp [stringTerms, FormalWords.string, h, eval,
        evalTerm, wordMonomial_nil]
  | succ n ih =>
    by_cases h : B = ∅
    · simp [stringTerms, FormalWords.string, h, eval, evalTerm,
        wordMonomial_nil]
    · simp only [stringTerms, FormalWords.string, ite_eq_right h,
        eval_flatMap, eval_mulTerms,
        ih, eval_append, eval_selfEnergyTerms m hm,
            sum_nonemptySubsets]
      apply Finset.sum_congr rfl
      intro U _
      simp [eval, evalTerm]

/-- The terms of a half. -/
def halfTerms (Z B : Finset Photon) : List Term :=
  (subsets B).flatMap fun U =>
    (halves Z U).flatMap fun w =>
      let X := B \ U
      (List.range (X.card + 1)).flatMap fun j =>
        decorate w (counts w.length j) (massLabels j X)

/-- The sum over the units of a half word. -/
private theorem sum_counts {n : ℕ} (f : Fin n → Photon) (j : ℕ) (hj : j < 5) :
    ((counts (List.ofFn f).length j).map
        fun l => FormalWords.single (wordWithUnits (List.ofFn f) l)).sum =
      ∑ a : Fin n → Fin 5 with (∑ i, (a i).val) = j,
        FormalWords.single (List.ofFn (fun e => Word.Point.photon (f e) :: List.replicate (a e).val
            .unit)).flatten := by
  rw [List.length_ofFn]
  simpa only [Function.Embedding.coeFn_mk, wordWithUnits_ofFn] using
      sum_map_eq_sum
    (Finset.univ.filter fun a : Fin n → Fin 5 => (∑ i, (a i).val) = j)
    (counts n j) ⟨countList, countList_injective n⟩
    (nodup_counts n j) (by simpa using mem_counts_iff_countList n j hj)
    (fun l => FormalWords.single (wordWithUnits (List.ofFn f) l))

/-- The terms of one half word. -/
private theorem eval_decorate_counts (m : Series) (hm : m ∅ = 0) (X : Finset Photon)
    {n : ℕ} (f : Fin n → Photon) :
    eval m ((List.range (X.card + 1)).flatMap fun j =>
        decorate (List.ofFn f) (counts (List.ofFn f).length j)
            (massLabels j X)) =
      ∑ a : Fin n → Fin 5,
        if (∑ i, (a i).val) ≤ X.card then GroupV.Series.pow m (∑ i, (a i).val) X •
          FormalWords.single (List.ofFn (fun e => Word.Point.photon (f e) :: List.replicate (a
              e).val .unit)).flatten else 0 := by
  classical
  let g (a : Fin n → Fin 5) := ∑ i, (a i).val
  let v (a : Fin n → Fin 5) :=
    FormalWords.single (List.ofFn (fun e => Word.Point.photon (f e) :: List.replicate (a e).val
        .unit)).flatten
  have hx : X.card ≤ 4 := by simpa using Finset.card_le_univ X
  rw [eval_flatMap, sum_map_range]
  calc
    _ = ∑ j ∈ Finset.range (X.card + 1), ∑ a : Fin n → Fin 5 with g a = j,
        GroupV.Series.pow m j X • v a := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [eval_decorate, sum_massLabels m hm,
          sum_counts _ _ (by omega),
        Finset.smul_sum]
    _ = ∑ j ∈ Finset.range (X.card + 1), ∑ a : Fin n → Fin 5 with g a = j,
        GroupV.Series.pow m (g a) X • v a := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ a ∈ (Finset.univ.filter fun a => g a ∈ Finset.range (X.card + 1)),
        GroupV.Series.pow m (g a) X • v a := Finset.sum_fiberwise_eq_sum_filter _ _ g _
    _ = _ := by simp [Finset.sum_filter, g, v]

/-- The value of `halfTerms`. -/
theorem eval_halfTerms (m : Series) (hm : m ∅ = 0) (Z B : Finset Photon)
    (hd : Disjoint Z B) :
    eval m (halfTerms Z B) = FormalWords.half m Z B := by
  classical
  simp only [halfTerms, eval_flatMap, sum_subsets,
      FormalWords.half]
  apply Finset.sum_congr rfl
  intro U hU
  have hdU := hd.mono_right (Finset.mem_powerset.mp hU)
  rw [sum_map_eq_sum (halfWords Z U) (halves Z U) ⟨List.ofFn,
      List.ofFn_injective⟩
    (nodup_halves Z U) (mem_halves hdU)]
  apply Finset.sum_congr rfl
  intro f _
  simpa only [Function.Embedding.coeFn_mk, eval_flatMap] using
      eval_decorate_counts m hm (B \ U) f

/-- The ways to write a set as an ordered list of `n` disjoint parts, which may be empty. -/
def parts : ℕ → Finset Photon → List (List (Finset Photon))
  | 0, X => if X = ∅ then [[]] else []
  | n + 1, X => (subsets X).flatMap fun U =>
      (parts n (X \ U)).map (U :: ·)

/-- The meaning of `fillings`. -/
private theorem mem_fillings_iff {n : ℕ} {X : Finset Photon} {A : Fin n →
    Finset Photon} :
    A ∈ gapFillings n X ↔
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ x, x ∈ X ↔ ∃ i, x ∈ A i) := by
  simp only [gapFillings, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x => ?_⟩
    rw [← h]
    simp
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    ext x
    simpa using (h x).symm

/-- A filling of `n + 1` gaps: a set for the first gap and a filling of the others. -/
private theorem mem_fillings_succ {n : ℕ} (X : Finset Photon) (A : Fin (n + 1) →
    Finset Photon) :
    A ∈ gapFillings (n + 1) X ↔
      A 0 ⊆ X ∧ (fun i : Fin n => A i.succ) ∈ gapFillings n (X \ A 0) := by
  simp only [mem_fillings_iff, Finset.mem_sdiff, Fin.exists_fin_succ]
  constructor
  · rintro ⟨hd, hX⟩
    refine ⟨fun x hx => (hX x).mpr (Or.inl hx), ?_, ?_⟩
    · exact fun i j hij => hd _ _ (fun he => hij (Fin.succ_inj.mp he))
    · intro x
      constructor
      · rintro ⟨hx, h₀⟩
        exact ((hX x).mp hx).resolve_left h₀
      · rintro ⟨i, hi⟩
        exact ⟨(hX x).mpr (Or.inr ⟨i, hi⟩),
          Finset.disjoint_left.mp (hd i.succ 0 (Fin.succ_ne_zero i)) hi⟩
  · rintro ⟨h₀, hd, hX⟩
    have hdis (i : Fin n) : Disjoint (A i.succ) (A 0) :=
      Finset.disjoint_left.mpr fun x hx => ((hX x).mpr ⟨i, hx⟩).2
    constructor
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact (hij rfl).elim
      · exact (hdis j).symm
      · exact hdis i
      · exact hd _ _ (fun he => hij (congrArg Fin.succ he))
    · intro x
      by_cases hx : x ∈ A 0
      · simp [hx, h₀ hx]
      · simpa [hx] using hX x

/-- `parts` contains exactly the fillings. -/
private theorem mem_parts (n : ℕ) (X : Finset Photon) (l : List (Finset Photon)) :
    l ∈ parts n X ↔ ∃ A ∈ gapFillings n X, List.ofFn A = l := by
  induction n generalizing X l with
  | zero =>
    have he (A : Fin 0 → Finset Photon) : A ∈ gapFillings 0 X ↔ X = ∅ := by
      rw [mem_fillings_iff]
      simp only [IsEmpty.forall_iff, true_and, IsEmpty.exists_iff, iff_false]
      exact Finset.eq_empty_iff_forall_notMem.symm
    by_cases hX : X = ∅
    · subst X
      simp [parts, he]
    · simp [parts, he, hX]
  | succ n ih =>
    simp only [parts, List.mem_flatMap, mem_subsets, List.mem_map, ih]
    constructor
    · rintro ⟨U, hU, t, ⟨A, hA, rfl⟩, rfl⟩
      refine ⟨Fin.cons U A, (mem_fillings_succ X _).mpr ?_, ?_⟩
      · simpa using And.intro hU hA
      · simp [List.ofFn_succ]
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨hU, htail⟩ := (mem_fillings_succ X A).mp hA
      exact ⟨A 0, hU, List.ofFn (fun i : Fin n => A i.succ), ⟨_, htail, rfl⟩,
        (List.ofFn_succ (f := A)).symm⟩

/-- `parts` has no repetition. -/
private theorem nodup_parts (n : ℕ) (X : Finset Photon) :
    (parts n X).Nodup := by
  induction n generalizing X with
  | zero => by_cases h : X = ∅ <;> simp [parts, h]
  | succ n ih =>
    rw [parts, List.nodup_flatMap]
    refine ⟨fun U _ => (ih _).map List.cons_injective, ?_⟩
    apply (nodup_subsets X).imp
    intro U V hUV
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨l, _, rfl⟩ ⟨r, _, hr⟩
    exact hUV (List.cons.inj hr).1.symm

/-- The terms of a skeleton with strings on given sets in its gaps. -/
def fillTerms : List Photon → List (Finset Photon) → List Term
  | x :: w, U :: Us =>
    mulTerms [([], [.photon x])] (mulTerms (stringTerms U.card
        U) (fillTerms w Us))
  | _, _ => [([], [])]

/-- The value of `fillTerms` as a product. -/
private theorem eval_fillTerms (m : Series) (hm : m ∅ = 0) {n : ℕ}
    (f : Fin n → Photon) (A : Fin n → Finset Photon) :
    eval m (fillTerms (List.ofFn f) (List.ofFn A)) =
      (List.ofFn fun i => FormalWords.single [.photon (f i)] * FormalWords.string m (A i).card (A
          i)).prod := by
  induction n with
  | zero => simp [fillTerms, eval, evalTerm,
      wordMonomial_nil]
  | succ n ih =>
    simp only [List.ofFn_succ, fillTerms, eval_mulTerms,
        eval_stringTerms m hm,
      List.prod_cons, ih]
    simp [eval, evalTerm, mul_assoc]

/-- The value of `fillTerms` is the filled word. -/
private theorem eval_fillTerms_eq (m : Series) (hm : m ∅ = 0) {n : ℕ}
    (f : Fin n → Photon) (A : Fin n → Finset Photon) :
    eval m (fillTerms (List.ofFn f) (List.ofFn A)) =
      FormalWords.filled m (List.ofFn f) n A := by
  rw [eval_fillTerms m hm]
  unfold FormalWords.filled
  rw [List.ofFn_congr (List.length_ofFn (f := f))]
  simp

/-- Each proper piece of the word has the external vertex or a photon with exactly one end in it.
-/
def skeletonTest (v : List (Point 4)) : Bool :=
  (List.range v.length).all fun a =>
    (List.range (v.length - a)).all fun b =>
      let p := (v.drop a).take (b + 1)
      (p.length == v.length) || decide (Word.Point.external ∈ p) ||
        (List.finRange 4).any (fun i => p.count (.photon i) == 1)

/-- `skeletonTest` is `IsSkeleton`. -/
theorem skeletonTest_iff (v : List (Point 4)) :
    skeletonTest v = true ↔ IsSkeleton v := by
  simp only [skeletonTest, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · intro test a b p hv hp hpr hz
    have hn : 0 < p.length := List.length_pos_iff.mpr hp
    have hl : v.length = a.length + p.length + b.length := by simp [hv, Nat.add_assoc]
    have hpiece : (v.drop a.length).take (p.length - 1 + 1) = p := by
      rw [hv, List.append_assoc, List.drop_left, show p.length - 1 + 1 = p.length by omega,
          List.take_left]
    have hproper : p.length ≠ v.length := by
      intro h
      have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
      have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
      exact hpr (by simpa [ha, hb] using hv.symm)
    have H := test a.length (by omega) (p.length - 1) (by omega)
    rw [hpiece] at H
    exact H.resolve_left (fun h => h.elim hproper hz)
  · intro h a ha b hb
    let p := (v.drop a).take (b + 1)
    change (p.length = v.length ∨ Word.Point.external ∈ p) ∨ ∃ i, p.count (.photon i) = 1
    by_cases hp : p.length = v.length
    · exact Or.inl (Or.inl hp)
    by_cases hz : Word.Point.external ∈ p
    · exact Or.inl (Or.inr hz)
    have he : v = v.take a ++ p ++ (v.drop a).drop (b + 1) := by
      rw [List.append_assoc]
      simp [p, List.take_append_drop]
    have hne : p ≠ [] := by
      apply List.length_pos_iff.mp
      simp only [p, List.length_take, List.length_drop]
      omega
    exact Or.inr (h _ _ p he hne (fun heq => hp (congrArg List.length heq)) hz)

/-- The half words that are skeletons, as a list. -/
def skeletonHalves (Z U : Finset Photon) : List (List Photon) :=
  (halves Z U).filter fun w => skeletonTest (w.map Word.Point.photon ++
      [.external])

open scoped Classical in
/-- The meaning of `skeletonHalves`. -/
private theorem mem_skeletonHalves {Z U : Finset Photon} (hd : Disjoint Z U) (w :
    List Photon) :
    w ∈ skeletonHalves Z U ↔
      ∃ f ∈ (halfWords Z U).filter (fun f => IsSkeleton ((List.ofFn f).map Word.Point.photon ++
          [.external])),
        List.ofFn f = w := by
  classical
  simp only [skeletonHalves, List.mem_filter, mem_halves hd,
    skeletonTest_iff, Finset.mem_filter]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hs⟩
    exact ⟨f, ⟨hf, hs⟩, rfl⟩
  · rintro ⟨f, ⟨hf, hs⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, hs⟩

/-- The terms of the skeletons of a half with strings in their gaps. -/
def skeletonTerms (Z B : Finset Photon) : List Term :=
  (subsets B).flatMap fun U =>
    (skeletonHalves Z U).flatMap fun w =>
      (parts w.length (B \ U)).flatMap (fillTerms w)

open scoped Classical in
/-- The value of `skeletonTerms`. -/
theorem eval_skeletonTerms (m : Series) (hm : m ∅ = 0) (Z B : Finset Photon)
    (hd : Disjoint Z B) :
    eval m (skeletonTerms Z B) =
      ∑ U ∈ B.powerset,
        ∑ f ∈ halfWords Z U with IsSkeleton ((List.ofFn f).map Word.Point.photon ++ [.external]),
          ∑ A ∈ gapFillings (Z.card + 2 * U.card) (B \ U),
              FormalWords.filled m (List.ofFn f) _ A := by
  classical
  simp only [skeletonTerms, eval_flatMap, sum_subsets]
  apply Finset.sum_congr rfl
  intro U hU
  have hdU := hd.mono_right (Finset.mem_powerset.mp hU)
  rw [sum_map_eq_sum _ (skeletonHalves Z U) ⟨List.ofFn, List.ofFn_injective⟩
    ((nodup_halves Z U).filter _) (mem_skeletonHalves hdU)]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Function.Embedding.coeFn_mk, List.length_ofFn]
  rw [sum_map_eq_sum _ _ ⟨List.ofFn, List.ofFn_injective⟩
    (nodup_parts _ _) (mem_parts _ _)]
  simp only [Function.Embedding.coeFn_mk, eval_fillTerms_eq m hm]

/-- A permutation of the photons, for sets of photons. -/
abbrev mapSet (e : Equiv.Perm Photon) : (Finset Photon) ≃ (Finset Photon) :=
    e.finsetCongr

/-- An expansion is compatible with a map of the indices and of the terms, up to the order. -/
theorem map_flatMap_perm {α β γ δ : Type*}
    {l : List α} {r : List β} {k : α → List γ} {j : β → List δ}
    (f : α → β) (g : γ → δ) (h : (l.map f).Perm r)
    (step : ∀ a ∈ l, ((k a).map g).Perm (j (f a))) :
    ((l.flatMap k).map g).Perm (r.flatMap j) := by
  rw [List.map_flatMap]
  exact (List.Perm.flatMap_left _ step).trans (by
    simpa only [List.flatMap_map, Function.comp_def] using h.flatMap_right j)

/-- A filter is compatible with a map, up to the order. -/
theorem map_filter_perm {α β : Type*}
    {l : List α} {r : List β} (f : α → β) (h : (l.map f).Perm r)
    (p : α → Bool) (q : β → Bool) (test : ∀ a, q (f a) = p a) :
    ((l.filter p).map f).Perm (r.filter q) := by
  simpa only [List.filter_map, Function.comp_def, test] using h.filter q

/-- `photonList` and a permutation of the photons. -/
private theorem photonList_map (e : Equiv.Perm Photon) (X : Finset Photon) :
    ((photonList X).map e).Perm (photonList (mapSet e X)) := by
  apply (List.perm_ext_iff_of_nodup ((nodup_photonList X).map e.injective)
    (nodup_photonList _)).mpr
  intro i
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [List.mem_map_of_injective e.injective, mem_photonList, mem_photonList]
  simp [Equiv.finsetCongr_apply]

/-- `subsets` and a permutation of the photons. -/
private theorem subsets_map (e : Equiv.Perm Photon) (X : Finset Photon) :
    ((subsets X).map (mapSet e)).Perm (subsets
        (mapSet e X)) := by
  apply (List.perm_ext_iff_of_nodup ((nodup_subsets X).map (mapSet
      e).injective)
    (nodup_subsets _)).mpr
  intro U
  obtain ⟨U, rfl⟩ := (mapSet e).surjective U
  rw [List.mem_map_of_injective (mapSet e).injective, mem_subsets,
    mem_subsets]
  exact (Finset.map_subset_map).symm

/-- `nonemptySubsets` and a permutation of the photons. -/
private theorem nonemptySubsets_map (e : Equiv.Perm Photon) (X : Finset Photon) :
    ((nonemptySubsets X).map (mapSet e)).Perm
      (nonemptySubsets (mapSet e X)) := by
  apply map_filter_perm _ (subsets_map e X)
  intro U
  simp [Equiv.finsetCongr_apply]

/-- `ends` and a permutation of the photons. -/
private theorem ends_map (e : Equiv.Perm Photon) (Z U : Finset Photon) :
    ((ends Z U).map e).Perm (ends (mapSet e Z)
        (mapSet e U)) := by
  simpa only [ends, List.map_append] using
    ((photonList_map e Z).append (photonList_map e U)).append
        (photonList_map e U)

/-- `arrange` and a permutation of the photons. -/
private theorem arrange_map (e : Equiv.Perm Photon) (pool q : List Photon)
    (h : (pool.map e).Perm q) :
    ((arrange pool.length pool).map (List.map e)).Perm (arrange q.length q)
        := by
  have inj := List.map_injective_iff.mpr e.injective
  apply (List.perm_ext_iff_of_nodup ((nodup_arrange _ _).map inj)
    (nodup_arrange _ _)).mpr
  intro w
  let v := w.map e.symm
  have hw : v.map e = w := by simp [v, List.map_map, Function.comp_def]
  rw [← hw, List.mem_map_of_injective inj, mem_arrange, mem_arrange,
    ← List.map_perm_map_iff e.injective (l := v) (l' := pool)]
  exact ⟨fun s => s.trans h, fun s => s.trans h.symm⟩

/-- A permutation reaches every photon. -/
private theorem exists_photon_map (e : Equiv.Perm Photon) (p : Photon → Prop) :
    (∃ i, p (e i)) ↔ ∃ i, p i := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, by simpa using hi⟩

/-- `hasOpenPhotons` and a permutation of the photons. -/
private theorem hasOpenPhotons_map (e : Equiv.Perm Photon) (closed : Bool) (w :
    List Photon) :
    hasOpenPhotons closed (w.map e) = hasOpenPhotons closed w := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasOpenPhotons, List.all_eq_true, List.length_map, List.any_eq_true,
    List.mem_finRange, true_and, beq_iff_eq, ← List.map_take]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [← exists_photon_map e (fun i => ((w.take (k + 1)).map e).count i = 1)]
  simp only [List.count_map_of_injective _ _ e.injective]

/-- `halves` and a permutation of the photons. -/
private theorem halves_map (e : Equiv.Perm Photon) (Z U : Finset Photon) :
    ((halves Z U).map (List.map e)).Perm
      (halves (mapSet e Z) (mapSet e U)) :=
  map_filter_perm _ (arrange_map e _ _ (ends_map e Z U)) _ _
    (hasOpenPhotons_map e false)

/-- `irreducibles` and a permutation of the photons. -/
private theorem irreducibles_map (e : Equiv.Perm Photon) (U : Finset Photon) :
    ((irreducibles U).map (List.map e)).Perm (irreducibles
        (mapSet e U)) := by
  by_cases h : U = ∅
  · simp [h, irreducibles, Equiv.finsetCongr_apply]
  have hEmpty : mapSet e (∅ : Finset Photon) = ∅ := rfl
  have h' : mapSet e U ≠ ∅ := fun he => h ((mapSet e).injective (he.trans
      hEmpty.symm))
  simp only [irreducibles, ite_eq_right h, ite_eq_right h']
  rw [← hEmpty]
  exact map_filter_perm _ (arrange_map e _ _ (ends_map e ∅ U))
      _ _
    (hasOpenPhotons_map e true)

/-- A permutation of the photons, for a point. -/
def mapPoint (e : Equiv.Perm Photon) : Point 4 → Point 4
  | .photon i => .photon (e i)
  | .external => .external
  | .unit => .unit
  | .transfer => .transfer

/-- `mapPoint e` is injective. -/
theorem mapPoint_injective (e : Equiv.Perm Photon) :
    Function.Injective (mapPoint e) := by
  have inv : Function.LeftInverse (mapPoint e.symm) (mapPoint e) := by
    intro p
    cases p <;> simp [mapPoint]
  exact inv.injective

/-- A permutation of the photons, for a term. -/
def mapTerm (e : Equiv.Perm Photon) (t : Term) : Term :=
  (t.1.map (mapSet e), t.2.map (mapPoint e))

/-- `wordWithUnits` and a permutation of the photons. -/
private theorem wordWithUnits_map (e : Equiv.Perm Photon) (w : List Photon) (l :
    List ℕ) :
    (wordWithUnits w l).map (mapPoint e) =
        wordWithUnits (w.map e) l := by
  induction w generalizing l with
  | nil => simp [wordWithUnits]
  | cons i w ih =>
    cases l <;> simp_all [wordWithUnits, mapPoint]

/-- Only the empty set has the empty image. -/
private theorem mapSet_eq_empty (e : Equiv.Perm Photon) (X : Finset Photon) :
    mapSet e X = ∅ ↔ X = ∅ := by
  change X.map e.toEmbedding = ∅ ↔ X = ∅
  exact ⟨fun h => Finset.map_injective e.toEmbedding (h.trans (Finset.map_empty _).symm),
    fun h => by subst X; rfl⟩

/-- `massLabels` and a permutation of the photons. -/
private theorem massLabels_map (e : Equiv.Perm Photon) (n : ℕ) (X : Finset Photon) :
    ((massLabels n X).map (List.map (mapSet e))).Perm
      (massLabels n (mapSet e X)) := by
  induction n generalizing X with
  | zero =>
    simp only [massLabels, mapSet_eq_empty]
    split <;> simp
  | succ n ih =>
    simp only [massLabels]
    refine map_flatMap_perm _ _ (nonemptySubsets_map e X) fun U _ => ?_
    simpa only [List.map_map, Function.comp_def, List.map_cons, Equiv.finsetCongr_apply,
      Finset.map_sdiff] using (ih (X \ U)).map (mapSet e U :: ·)

/-- `decorate` and a permutation of the photons. -/
private theorem decorate_map (e : Equiv.Perm Photon) (w : List Photon) (c :
    List (List ℕ))
    (l r : List (List (Finset Photon))) (h : (l.map (List.map (mapSet e))).Perm r) :
    ((decorate w c l).map (mapTerm e)).Perm (decorate (w.map e)
        c r) := by
  have hempty : l.isEmpty = r.isEmpty := by
    simpa only [List.isEmpty_map] using h.isEmpty_eq
  simp only [decorate, ← hempty]
  split
  · simp
  · rw [List.map_flatMap]
    apply List.Perm.flatMap_left
    intro a _
    simpa only [List.map_map, Function.comp_def, mapTerm,
        wordWithUnits_map] using
      h.map (fun L => (L, wordWithUnits (w.map e) a))

/-- `selfEnergyTerms` and a permutation of the photons. -/
private theorem selfEnergyTerms_map (e : Equiv.Perm Photon) (B : Finset Photon) :
    ((selfEnergyTerms B).map (mapTerm e)).Perm
      (selfEnergyTerms (mapSet e B)) := by
  simp only [selfEnergyTerms]
  refine map_flatMap_perm _ _ (subsets_map e B) fun U _ => ?_
  refine map_flatMap_perm _ _ (irreducibles_map e U) fun w _ => ?_
  rw [List.map_flatMap]
  apply List.Perm.flatMap_left
  intro j _
  simp only [List.length_map, Equiv.finsetCongr_apply, ← Finset.map_sdiff]
  exact decorate_map e w _ _ _ (massLabels_map e j (B \ U))

/-- `mulTerms` and a permutation of the photons. -/
private theorem mulTerms_map (e : Equiv.Perm Photon) {xs ys xs' ys' :
    List Term}
    (hx : (xs.map (mapTerm e)).Perm xs') (hy :
        (ys.map (mapTerm e)).Perm ys') :
    ((mulTerms xs ys).map (mapTerm e)).Perm (mulTerms xs' ys')
        := by
  unfold mulTerms
  refine map_flatMap_perm _ _ hx fun x _ => ?_
  simpa only [List.map_map, Function.comp_def, mapTerm, concat,
      List.map_append] using
    hy.map (concat (mapTerm e x))

/-- `stringTerms` and a permutation of the photons. -/
private theorem stringTerms_map (e : Equiv.Perm Photon) (n : ℕ) (B : Finset Photon) :
    ((stringTerms n B).map (mapTerm e)).Perm (stringTerms n
        (mapSet e B)) := by
  induction n generalizing B with
  | zero =>
    simp only [stringTerms, mapSet_eq_empty]
    split <;> simp [mapTerm]
  | succ n ih =>
    simp only [stringTerms, mapSet_eq_empty]
    split
    · simp [mapTerm]
    · refine map_flatMap_perm _ _ (nonemptySubsets_map e B) fun U _ => ?_
      rw [show mapSet e B \ mapSet e U = mapSet e (B \ U) from
        (Finset.map_sdiff (f := e.toEmbedding) B U).symm]
      apply mulTerms_map e (ih (B \ U))
      simpa [mapTerm, mapPoint] using
        (selfEnergyTerms_map e U).append (List.Perm.refl [([mapSet e U],
            [Word.Point.unit])])

/-- `halfTerms` and a permutation of the photons. -/
theorem halfTerms_map (e : Equiv.Perm Photon) (Z B : Finset Photon) :
    ((halfTerms Z B).map (mapTerm e)).Perm
      (halfTerms (mapSet e Z) (mapSet e B)) := by
  simp only [halfTerms]
  refine map_flatMap_perm _ _ (subsets_map e B) fun U _ => ?_
  refine map_flatMap_perm _ _ (halves_map e Z U) fun w _ => ?_
  simp only [List.length_map, Equiv.finsetCongr_apply, ← Finset.map_sdiff, Finset.card_map]
  rw [List.map_flatMap]
  apply List.Perm.flatMap_left
  intro j _
  exact decorate_map e w _ _ _ (massLabels_map e j (B \ U))

/-- `parts` and a permutation of the photons. -/
private theorem parts_map (e : Equiv.Perm Photon) (n : ℕ) (X : Finset Photon) :
    ((parts n X).map (List.map (mapSet e))).Perm (parts n
        (mapSet e X)) := by
  induction n generalizing X with
  | zero =>
    simp only [parts, mapSet_eq_empty]
    split <;> simp
  | succ n ih =>
    simp only [parts]
    refine map_flatMap_perm _ _ (subsets_map e X) fun U _ => ?_
    simpa only [List.map_map, Function.comp_def, List.map_cons, Equiv.finsetCongr_apply,
        Finset.map_sdiff]
      using (ih (X \ U)).map (mapSet e U :: ·)

/-- `fillTerms` and a permutation of the photons. -/
private theorem fillTerms_map (e : Equiv.Perm Photon) (w : List Photon) (l :
    List (Finset Photon)) :
    ((fillTerms w l).map (mapTerm e)).Perm
      (fillTerms (w.map e) (l.map (mapSet e))) := by
  induction w generalizing l with
  | nil => simp [fillTerms, mapTerm]
  | cons i w ih =>
    cases l with
    | nil => simp [fillTerms, mapTerm]
    | cons U l =>
      simp only [List.map_cons, fillTerms, Equiv.finsetCongr_apply, Finset.card_map]
      apply mulTerms_map e (by simp [mapTerm, mapPoint])
      exact mulTerms_map e (stringTerms_map e U.card U) (ih l)

/-- `skeletonTest` and a permutation of the photons. -/
private theorem skeletonTest_map (e : Equiv.Perm Photon) (v : List (Point 4)) :
    skeletonTest (v.map (mapPoint e)) = skeletonTest v := by
  apply Bool.eq_iff_iff.mpr
  simp only [skeletonTest, List.all_eq_true, List.length_map, ← List.map_drop,
    ← List.map_take, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.mem_finRange, true_and]
  refine forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun b => imp_congr_right
      fun _ => ?_
  let p := (v.drop a).take (b + 1)
  have hprobe : Word.Point.external ∈ p.map (mapPoint e) ↔ Word.Point.external ∈ p :=
    List.mem_map_of_injective (mapPoint_injective e) (a := Word.Point.external)
  rw [hprobe, ← exists_photon_map e (fun i => (p.map (mapPoint e)).count
      (.photon i) = 1)]
  have hc (i : Photon) : (p.map (mapPoint e)).count (.photon (e i)) =
      p.count (.photon i) :=
    List.count_map_of_injective _ _ (mapPoint_injective e) (.photon i)
  simp only [hc]
  rfl

/-- `skeletonHalves` and a permutation of the photons. -/
private theorem skeletonHalves_map (e : Equiv.Perm Photon) (Z U : Finset Photon) :
    ((skeletonHalves Z U).map (List.map e)).Perm
      (skeletonHalves (mapSet e Z) (mapSet e U)) := by
  apply map_filter_perm _ (halves_map e Z U)
  intro w
  have h : (w.map Word.Point.photon ++ [Word.Point.external]).map (mapPoint e) =
      (w.map e).map Word.Point.photon ++ [Word.Point.external] := by
    simp [List.map_map, Function.comp_def, mapPoint]
  rw [← h, skeletonTest_map]

/-- `skeletonTerms` and a permutation of the photons. -/
theorem skeletonTerms_map (e : Equiv.Perm Photon) (Z B : Finset Photon) :
    ((skeletonTerms Z B).map (mapTerm e)).Perm
      (skeletonTerms (mapSet e Z) (mapSet e B)) := by
  simp only [skeletonTerms]
  refine map_flatMap_perm _ _ (subsets_map e B) fun U _ => ?_
  refine map_flatMap_perm _ _ (skeletonHalves_map e Z U) fun w _ => ?_
  simp only [List.length_map, Equiv.finsetCongr_apply, ← Finset.map_sdiff]
  exact map_flatMap_perm _ _ (parts_map e w.length (B \ U))
    (fun A _ => fillTerms_map e w A)

/-- If the terms of a half and of its skeletons agree for `Z` and `B`, they agree for the images
under a permutation. -/
theorem perm_map (e : Equiv.Perm Photon) (Z B : Finset Photon)
    (h : (halfTerms Z B).Perm (skeletonTerms Z B)) :
    (halfTerms (mapSet e Z) (mapSet e B)).Perm
      (skeletonTerms (mapSet e Z) (mapSet e B)) :=
  (halfTerms_map e Z B).symm.trans ((h.map _).trans (skeletonTerms_map e Z
      B))

/-- The members of a set of photons as bits. -/
def setBits (X : Finset Photon) : List ℕ :=
  (List.finRange 4).map fun i => if i ∈ X then 1 else 0

/-- The bits are `0` or `1`. -/
private theorem setBits_lt (X : Finset Photon) (n : ℕ) (h :
    n ∈ setBits X) : n < 2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  split <;> decide

/-- A digit for a set of photons, at least `8`. -/
def setDigit (X : Finset Photon) : ℕ :=
  8 + Nat.ofDigits 2 (setBits X)

/-- The digits of the sets are between `8` and `23`. -/
private theorem setDigit_bounds (X : Finset Photon) :
    8 ≤ setDigit X ∧ setDigit X < 24 := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2) (setBits_lt X)
  have hlen : (setBits X).length = 4 := by simp [setBits]
  rw [hlen] at h
  unfold setDigit
  omega

/-- Different sets have different digits. -/
private theorem setDigit_injective : Function.Injective setDigit := by
  intro X Y h
  have hh := Nat.add_left_cancel h
  have hd := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
    (by simp [setBits]) (setBits_lt X) (setBits_lt Y) hh
  ext i
  have hi := List.map_inj_left.mp hd i (List.mem_finRange i)
  by_cases hX : i ∈ X <;> by_cases hY : i ∈ Y <;> simp_all

/-- A digit for a point, at most `7`. -/
def pointDigit : Point 4 → ℕ
  | .photon i => i.val + 1
  | .unit => 5
  | .external => 6
  | .transfer => 7

/-- The digits of the points are between `1` and `7`. -/
private theorem pointDigit_bounds (p : Point 4) :
    0 < pointDigit p ∧ pointDigit p < 8 := by
  cases p with
  | photon i => exact ⟨by simp [pointDigit], by
      have := i.isLt
      simp only [pointDigit]
      omega⟩
  | unit => decide
  | external => decide
  | transfer => decide

/-- Different points have different digits. -/
private theorem pointDigit_injective : Function.Injective pointDigit := by
  intro p q h
  cases p <;> cases q <;> simp_all [pointDigit, Fin.ext_iff] <;> omega

/-- The digits of a term: first its word, then the sets of its masses. -/
def termDigits (t : Term) : List ℕ :=
  t.2.map pointDigit ++ t.1.map setDigit

/-- The digits of a term are between `1` and `31`. -/
private theorem termDigits_bounds (t : Term) (n : ℕ) (h :
    n ∈ termDigits t) :
    0 < n ∧ n < 32 := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    have := pointDigit_bounds p
    omega
  · obtain ⟨X, _, rfl⟩ := List.mem_map.mp h
    have := setDigit_bounds X
    omega

/-- The digits below `8` are those of the word. -/
private theorem filter_termDigits (t : Term) :
    (termDigits t).filter (fun n => Nat.blt n 8) = t.2.map pointDigit := by
  have hp : ∀ p, Nat.blt (pointDigit p) 8 = true :=
    fun p => Nat.blt_eq.mpr (pointDigit_bounds p).2
  have ht : ∀ X, Nat.blt (setDigit X) 8 = false := by
    intro X
    exact Bool.eq_false_iff.mpr fun h => Nat.not_lt.mpr (setDigit_bounds X).1
        (Nat.blt_eq.mp h)
  simp [termDigits, List.filter_map, Function.comp_def, hp, ht]

/-- A term as a number in base `32`. -/
def termCode (t : Term) : ℕ :=
  Nat.ofDigits 32 (termDigits t)

/-- Different terms have different numbers. -/
theorem termCode_injective : Function.Injective termCode := by
  have decode (t : Term) : Nat.digits 32 (termCode t) =
      termDigits t :=
    Nat.digits_ofDigits 32 (by decide) _ (fun n h => (termDigits_bounds t n h).2)
      (fun h => Nat.ne_of_gt (termDigits_bounds t _ (List.getLast_mem h)).1)
  intro t u h
  have hd : termDigits t = termDigits u := by rw [← decode t, ← decode u, h]
  have hw : t.2.map pointDigit = u.2.map pointDigit := by
    rw [← filter_termDigits, ← filter_termDigits, hd]
  have hl : t.1.map setDigit = u.1.map setDigit := by
    simpa only [termDigits, hw, List.append_right_inj] using hd
  exact Prod.ext (List.map_injective_iff.mpr setDigit_injective hl)
    (List.map_injective_iff.mpr pointDigit_injective hw)

end HalfWordSum

end

end QED.FourLoop.GroupV.SoftLimit
