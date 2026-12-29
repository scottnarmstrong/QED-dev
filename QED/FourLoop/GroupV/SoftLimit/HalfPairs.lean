/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# Words with an external vertex as pairs of half words

* `sum_positionedWords`: an irreducible word and a position of the external vertex are the same as
  two half words with the same crossing photons. The second half is read from its outer end.
* `sum_insertUnits_markedHalves`: the unit points of the mass insertions are distributed over the
  two halves independently.
* `isHalfWordOn_halfWithUnits`: a half word with unit points still is a half word.

`CrossingIntegral` uses these three facts to write the reading as a sum over pairs of half words.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg QED.DimReg.DilVal MeasureTheory Set
open QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

namespace HalfPairs

/-! ### The unit points of the two halves -/

/-- The photons of a half word, with `a p` unit points behind the photon `p`. -/
def halfWithUnits (w : List Photon) (a : Fin w.length → Fin 5) : List (Point 4) :=
  (List.ofFn fun p => .photon (w.get p) :: List.replicate (a p).val .unit).flatten

/-- The distributions of `j` unit points over `n` photons. -/
def unitCounts (n j : ℕ) : Finset (Fin n → Fin 5) :=
  Finset.univ.filter fun a => (∑ i, (a i).val) = j

/-- The unit points of the two halves together. There is none behind the last photon. -/
private def joinCounts {m n : ℕ} (a : Fin m → Fin 5) (b : Fin n → Fin 5) :
    Fin (m + n + 1) → Fin 5 :=
  Fin.snoc (Fin.append a b) 0

/-- A distribution of unit points over the word is one for each half, and there is none at the
external vertex or behind the last photon. -/
private theorem sum_massOrders_eq {A : Type} [AddCommMonoid A] {v : List (Option Photon)}
    {m n j k : ℕ} (h : v.length = m + n + 1) (F : (Fin v.length → Fin 5) → A) :
    ∑ c ∈ Reference.massOrders v m j k, F c =
      ∑ a ∈ unitCounts m j, ∑ b ∈ unitCounts n k, F (fun i => joinCounts a b (i.cast h)) := by
  classical
  let left : Fin m → Fin v.length := fun i => ((i.castAdd n).castSucc).cast h.symm
  let right : Fin n → Fin v.length := fun i => ((i.natAdd m).castSucc).cast h.symm
  let last : Fin v.length := (Fin.last (m + n)).cast h.symm
  have split (g : Fin v.length → ℕ) :
      ∑ i, g i = (∑ i, g (left i)) + (∑ i, g (right i)) + g last := by
    rw [← (finCongr h.symm).sum_comp g, Fin.sum_univ_castSucc, Fin.sum_univ_add]
    rfl
  have left_lt (i : Fin m) : (left i).val < m := i.isLt
  have right_le (i : Fin n) : m ≤ (right i).val := by simp [right]
  have last_le : m ≤ last.val := by simp [last]
  have mem (c : Fin v.length → Fin 5) :
      c ∈ Reference.massOrders v m j k ↔
        c last = 0 ∧ (fun i => c (left i)) ∈ unitCounts m j ∧
          (fun i => c (right i)) ∈ unitCounts n k := by
    simp only [Reference.massOrders, unitCounts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [split (fun i => if i.val < m then (c i).val else 0),
      split (fun i => if m ≤ i.val then (c i).val else 0)]
    simp only [left_lt, right_le, last_le, not_lt.mpr, Nat.not_le.mpr, ite_true, ite_false,
      Finset.sum_const_zero, add_zero, zero_add]
    constructor
    · rintro ⟨hz, hl, hr⟩
      have hlast : c last = 0 := hz last (by simpa [last] using h.symm)
      simpa [hlast, hl] using And.intro hlast hr
    · rintro ⟨hz, hl, hr⟩
      refine ⟨fun i hi => ?_, hl, by simp [hr, hz]⟩
      have : i = last := Fin.ext (by dsimp [last]; omega)
      rwa [this]
  have join_left (a : Fin m → Fin 5) (b : Fin n → Fin 5) (i : Fin m) :
      joinCounts a b ((left i).cast h) = a i := by
    simp [left, joinCounts]
  have join_right (a : Fin m → Fin 5) (b : Fin n → Fin 5) (i : Fin n) :
      joinCounts a b ((right i).cast h) = b i := by
    change Fin.snoc (α := fun _ => Fin 5) (Fin.append a b) 0 (Fin.natAdd m i).castSucc = b i
    rw [Fin.snoc_castSucc, Fin.append_right]
  have join_split (c : Fin v.length → Fin 5) (hc : c ∈ Reference.massOrders v m j k)
      (q : Fin (m + n + 1)) :
      joinCounts (fun a => c (left a)) (fun b => c (right b)) q = c (q.cast h.symm) := by
    refine Fin.lastCases ?_ (fun t => ?_) q
    · simp [last, joinCounts, ((mem c).mp hc).1]
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) t
      · simpa [left] using join_left (fun a => c (left a)) (fun b => c (right b)) a
      · simpa [right] using join_right (fun a => c (left a)) (fun b => c (right b)) b
  rw [← Finset.sum_product' (unitCounts m j) (unitCounts n k)
    (fun a b => F (fun i => joinCounts a b (i.cast h)))]
  refine Finset.sum_bij' (fun c _ => (fun i => c (left i), fun i => c (right i)))
    (fun ab _ i => joinCounts ab.1 ab.2 (i.cast h)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_product.mpr ⟨((mem c).mp hc).2.1, ((mem c).mp hc).2.2⟩
  · intro ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    apply (mem _).mpr
    exact ⟨by simp [last, joinCounts], by simpa only [join_left] using ha,
      by simpa only [join_right] using hb⟩
  · intro c hc
    exact funext fun i => by simpa using join_split c hc (i.cast h)
  · intro ab _
    exact Prod.ext (funext (join_left ab.1 ab.2)) (funext (join_right ab.1 ab.2))
  · intro c hc
    congr 1
    exact funext fun i => by simpa using (join_split c hc (i.cast h)).symm

/-- A word of points with unit points behind each of them. -/
private def pointsWithUnits (v : List (Option Photon)) (a : List (Fin 5)) : List (Point 4) :=
  (v.zipWith (fun i k => Point.ofMark i :: List.replicate k.val .unit) a).flatten

/-- `insertUnits` in the notation with a list of numbers. -/
private theorem insertUnits_eq_pointsWithUnits (v : List (Option Photon))
    (a : Fin v.length → Fin 5) :
    insertUnits v a = pointsWithUnits v (List.ofFn a) := by
  induction v with
  | nil => simp [insertUnits, pointsWithUnits]
  | cons x xs ih =>
    simp only [insertUnits, pointsWithUnits, List.length_cons, List.ofFn_succ, List.get_eq_getElem,
      List.getElem_cons_zero, Fin.val_zero, Fin.val_succ, List.getElem_cons_succ,
      List.zipWith_cons_cons,
      List.flatten_cons]
    exact congrArg (fun tail => Point.ofMark x :: List.replicate (a 0).val .unit ++ tail)
      (ih (fun i => a i.succ))

/-- The unit points of two words one behind the other. -/
private theorem pointsWithUnits_append {l r : List (Option Photon)} {a b : List (Fin 5)}
    (h : l.length = a.length) :
    pointsWithUnits (l ++ r) (a ++ b) = pointsWithUnits l a ++ pointsWithUnits r b := by
  simp [pointsWithUnits, List.zipWith_append h]

/-- In a reversed word the unit points are on the other side of the photons. -/
private theorem pointsWithUnits_reverse (q : Option Photon) (r : List (Option Photon))
    (a : List (Fin 5)) (h : r.length = a.length) (k : Fin 5) :
    pointsWithUnits (q :: r.reverse) (a.reverse ++ [k]) =
      Point.ofMark q :: (pointsWithUnits r a).reverse ++ List.replicate k.val .unit := by
  induction r generalizing a k with
  | nil =>
    have : a = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    simp [this, pointsWithUnits]
  | cons x xs ih =>
    cases a with
    | nil => simp at h
    | cons n ns =>
      have hn : xs.length = ns.length := by simpa using h
      simp only [List.reverse_cons, List.cons_append, List.append_assoc, List.nil_append]
      rw [show q :: (xs.reverse ++ [x]) = (q :: xs.reverse) ++ [x] from rfl,
        show ns.reverse ++ [n, k] = (ns.reverse ++ [n]) ++ [k] from by simp,
        pointsWithUnits_append (by simp [hn]), ih ns hn]
      simp [pointsWithUnits, List.reverse_append, List.reverse_replicate, List.append_assoc]

/-- A list of values does not depend on the form of its length. -/
private theorem ofFn_cast {A : Type} {m n : ℕ} (h : m = n) (a : Fin n → A) :
    List.ofFn (fun i : Fin m => a (i.cast h)) = List.ofFn a := by
  subst m
  rfl

/-- The values in the reversed order. -/
private theorem ofFn_rev {A : Type} {n : ℕ} (a : Fin n → A) :
    List.ofFn (fun i => a i.rev) = (List.ofFn a).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Fin.rev]
    congr 1
    apply Fin.ext
    change n - (i + 1) = n - 1 - i
    omega

/-- The word with the first half `l` and the second half `r`, and the external vertex between them.
-/
def markedHalves (l r : List Photon) :
    List (Option Photon) := markedWord (l ++ r.reverse) (some l.length)

/-- The letters of this word. -/
private theorem markedHalves_eq (l r : List Photon) :
    markedHalves l r = l.map some ++ (none :: (r.map some).reverse) := by
  simp [markedHalves, markedWord, List.map_reverse]

/-- The length of this word. -/
private theorem length_markedHalves (l r : List Photon) :
    (markedHalves l r).length = l.length + r.length + 1 := by
  simp [markedHalves_eq, Nat.add_assoc]

/-- The unit points of the two halves as a list. -/
private theorem ofFn_joinCounts {m n : ℕ} (a : Fin m → Fin 5) (b : Fin n → Fin 5) :
    List.ofFn (joinCounts a b) = List.ofFn a ++ List.ofFn b ++ [0] := by
  rw [List.ofFn_succ_last]
  simp [joinCounts, List.ofFn_fin_append]

/-- The word with unit points is a pair of half words with unit points. -/
private theorem insertUnits_markedHalves (l r : List Photon) (a : Fin l.length → Fin 5)
    (b : Fin r.length → Fin 5) :
    insertUnits (markedHalves l r) (fun i =>
      joinCounts a (fun t => b t.rev) (i.cast (length_markedHalves l r))) =
      pointsWithUnits (l.map some) (List.ofFn a) ++ [.external] ++
        (pointsWithUnits (r.map some) (List.ofFn b)).reverse := by
  rw [insertUnits_eq_pointsWithUnits, ofFn_cast, ofFn_joinCounts, ofFn_rev, markedHalves_eq,
    List.append_assoc, pointsWithUnits_append (by simp), pointsWithUnits_reverse none _ _ (by simp)]
  simp [Point.ofMark, List.append_assoc]

/-- The reversed distributions of the unit points are the same set. -/
private theorem sum_unitCounts_rev {A : Type} [AddCommMonoid A] {n j : ℕ}
    (F : (Fin n → Fin 5) → A) :
    ∑ a ∈ unitCounts n j, F a = ∑ a ∈ unitCounts n j, F (fun i => a i.rev) := by
  have mem (a : Fin n → Fin 5) : (fun i => a i.rev) ∈ unitCounts n j ↔ a ∈ unitCounts n j := by
    simp only [unitCounts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (∑ i : Fin n, (a i.rev).val) = ∑ i,
        (a i).val from Equiv.sum_comp Fin.revPerm (fun i : Fin n => (a i).val)]
  exact Finset.sum_bij' (fun a _ i => a i.rev) (fun a _ i => a i.rev)
    (fun _ h => (mem _).2 h) (fun _ h => (mem _).2 h)
    (by intros; simp) (by intros; simp) (by intros; simp)

/-- The first photon of a half word with its unit points. -/
theorem halfWithUnits_cons (x : Photon) (w : List Photon)
    (a : Fin (x :: w).length → Fin 5) :
    halfWithUnits (x :: w) a = .photon x :: (List.replicate (a 0).val .unit ++
      halfWithUnits w (fun i => a i.succ)) := by
  simp [halfWithUnits, List.ofFn_succ]

/-- A half word with unit points in the notation for lists. -/
private theorem halfWithUnits_eq_pointsWithUnits (w : List Photon) (a : Fin w.length → Fin 5) :
    halfWithUnits w a = pointsWithUnits (w.map some) (List.ofFn a) := by
  induction w with
  | nil => simp [halfWithUnits, pointsWithUnits]
  | cons x w ih =>
    rw [halfWithUnits_cons, ih]
    simp [pointsWithUnits, List.ofFn_succ, Point.ofMark]

/-- **The unit points of a word** are distributed over its two halves independently. -/
theorem sum_insertUnits_markedHalves {A : Type} [AddCommMonoid A]
    (l r : List Photon) (j k : ℕ) (F : List (Point 4) → A) :
    ∑ a ∈ Reference.massOrders (markedHalves l r) l.length j k,
        F (insertUnits (markedHalves l r) a) =
      ∑ a ∈ unitCounts l.length j, ∑ b ∈ unitCounts r.length k,
        F (halfWithUnits l a ++ [.external] ++ (halfWithUnits r b).reverse) := by
  rw [sum_massOrders_eq (length_markedHalves l r)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_unitCounts_rev]
  simp only [insertUnits_markedHalves, halfWithUnits_eq_pointsWithUnits]

/-- The photon of a point, if it has one. -/
def photonAt : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- Without the unit points this is the half word again. -/
private theorem filterMap_halfWithUnits (w : List Photon) (a : Fin w.length → Fin 5) :
    (halfWithUnits w a).filterMap photonAt = w := by
  induction w with
  | nil => simp [halfWithUnits]
  | cons x w ih =>
    rw [halfWithUnits_cons]
    simp [photonAt, List.filterMap_replicate, ih]

/-- The number of ends of a photon in a word of points. -/
theorem count_filterMap_photonAt (w : List (Point 4)) (i : Photon) :
    (w.filterMap photonAt).count i = w.count (.photon i) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases p <;> simp [List.count_cons, List.filterMap_cons, photonAt, ih, beq_iff_eq]

/-- A half word has only photons and unit points. -/
private theorem notMem_halfWithUnits {q : Point 4} (hq : ∀ i : Photon, q ≠ .photon i)
    (hu : q ≠ .unit) (w : List Photon) (a : Fin w.length → Fin 5) : q ∉ halfWithUnits w a := by
  induction w with
  | nil => simp [halfWithUnits]
  | cons x w ih => simp [halfWithUnits_cons, hq, hu, ih]

/-- The unit points do not change the photons of a half word. -/
theorem wordPhotons_halfWithUnits (w : List Photon) (a : Fin w.length → Fin 5) :
    wordPhotons (halfWithUnits w a) = w.toFinset := by
  ext i
  simp only [wordPhotons, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  rw [← not_iff_not, ← List.count_eq_zero, ← List.count_eq_zero,
    ← count_filterMap_photonAt, filterMap_halfWithUnits]

/-- The photons in the beginning of a half word with unit points are the beginning of the half word.
-/
private theorem exists_prefix_halfWithUnits (w : List Photon) (a : Fin w.length → Fin 5) (p : ℕ)
    (hp : p < (halfWithUnits w a).length) :
    ∃ n, 0 < n ∧ n ≤ w.length ∧
      ((halfWithUnits w a).take (p + 1)).filterMap photonAt = w.take n := by
  let u := ((halfWithUnits w a).take (p + 1)).filterMap photonAt
  have hu : u <+: w := by
    rw [← filterMap_halfWithUnits w a]
    exact (List.take_prefix (p + 1) (halfWithUnits w a)).filterMap photonAt
  refine ⟨u.length, ?_, hu.length_le, List.prefix_iff_eq_take.mp hu⟩
  cases w with
  | nil => simp [halfWithUnits] at hp
  | cons x w =>
    dsimp [u]
    rw [halfWithUnits_cons]
    simp [List.take_succ_cons, photonAt]

/-! ### The two halves of an irreducible word -/

/-- A photon crosses the external vertex, or it is before it or behind it. -/
private theorem side_cases (a : Side) : a = Side.crossing ∨ a = Side.before ∨ a = Side.after := by
  fin_cases a <;> decide

/-- Photons of different kinds are different. -/
theorem disjoint_photonsOfKind {c : Sides} {T S : Finset Photon} {a b : Side} (hab : a ≠ b) :
    Disjoint (photonsOfKind c T a) (photonsOfKind c S b) := by
  refine Finset.disjoint_left.mpr fun i hi hj => hab ?_
  exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2

/-- The photons of one kind are a part of all photons. -/
theorem photonsOfKind_subset (c : Sides) (T : Finset Photon) (a : Side) : photonsOfKind c T a ⊆ T :=
  Finset.filter_subset _ _

/-- Every photon has one of the three kinds. -/
theorem photonsOfKind_union (c : Sides) (T : Finset Photon) :
    photonsOfKind c T Side.crossing ∪
        (photonsOfKind c T Side.before ∪ photonsOfKind c T Side.after) = T := by
  ext i
  simp only [Finset.mem_union, photonsOfKind, Finset.mem_filter]
  constructor
  · tauto
  · intro hi
    rcases side_cases (c i) with hz | hl | hr
    · exact Or.inl ⟨hi, hz⟩
    · exact Or.inr (Or.inl ⟨hi, hl⟩)
    · exact Or.inr (Or.inr ⟨hi, hr⟩)

/-- The ends of a photon in the two parts of a word. -/
private theorem count_take_add_count_drop (w : List Photon) (p : ℕ) (i : Photon) :
    (w.take p).count i + (w.drop p).count i = w.count i := by
  simpa only [List.count_append] using congrArg (List.count i) (List.take_append_drop p w)

/-- A half word with the crossing photons `Z` and the side photons `B`, without unit points. -/
structure IsHalfOn (Z B : Finset Photon) (w : List Photon) : Prop where
  support : w.toFinset = Z ∪ B
  cross_count : ∀ i ∈ Z, w.count i = 1
  loop_count : ∀ i ∈ B, w.count i = 2
  covered : ∀ n, 0 < n → n ≤ w.length → ∃ i : Photon, (w.take n).count i = 1

/-- The number of ends of each photon in a half word. -/
private theorem IsHalfOn.count_eq {Z B : Finset Photon} {w : List Photon} (h : IsHalfOn Z B w)
    (i : Photon) :
    w.count i = if i ∈ Z then 1 else if i ∈ B then 2 else 0 := by
  by_cases hz : i ∈ Z
  · simpa [hz] using h.cross_count i hz
  · by_cases hb : i ∈ B
    · simp [hz, hb, h.loop_count i hb]
    · have hn : i ∉ w := by
        rw [← List.mem_toFinset, h.support]
        simp [hz, hb]
      simp [hz, hb, List.count_eq_zero.mpr hn]

/-- The numbers of the ends and the open photons are enough for a half word. -/
private theorem isHalfOn_of_count {Z B : Finset Photon} {w : List Photon} (hd : Disjoint Z B)
    (hc : ∀ i : Photon, w.count i = if i ∈ Z then 1 else if i ∈ B then 2 else 0)
    (hg : ∀ n, 0 < n → n ≤ w.length → ∃ i : Photon, (w.take n).count i = 1) :
    IsHalfOn Z B w := by
  refine ⟨?_, fun i hi => by simpa [hi] using hc i, ?_, hg⟩
  · ext i
    rw [List.mem_toFinset, ← List.count_pos_iff, hc]
    by_cases hz : i ∈ Z <;> by_cases hb : i ∈ B <;> simp [hz, hb]
  · intro i hi
    have hne : i ∉ Z := fun he => Finset.disjoint_left.mp hd he hi
    simpa [hne, hi] using hc i

/-- The length of a half word. -/
private theorem IsHalfOn.length_eq {Z B : Finset Photon} {w : List Photon} (h : IsHalfOn Z B w) :
    w.length = Z.card + 2 * B.card := by
  have hd : Disjoint Z B := Finset.disjoint_left.mpr fun i hi hj => by
    have hz := h.cross_count i hi
    have hb := h.loop_count i hj
    omega
  rw [← List.sum_toFinset_count_eq_length w, h.support, Finset.sum_union hd,
    Finset.sum_congr rfl h.cross_count, Finset.sum_congr rfl h.loop_count]
  simp [mul_comm]

/-- A function is in `halfWords Z B` if its values are a half word. -/
theorem mem_halfWords_iff {Z B : Finset Photon}
    {f : Fin (Z.card + 2 * B.card) → Photon} :
    f ∈ halfWords Z B ↔ IsHalfOn Z B (List.ofFn f) := by
  simp only [halfWords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hs, hz, hb, hg⟩
    refine ⟨hs, hz, hb, fun n hn hle => ?_⟩
    obtain ⟨i, _, hi⟩ := hg n hn hle
    exact ⟨i, hi⟩
  · intro h
    refine ⟨h.support, h.cross_count, h.loop_count, fun n hn hle => ?_⟩
    obtain ⟨i, hi⟩ := h.covered n hn hle
    refine ⟨i, ?_, hi⟩
    rw [← h.support, List.mem_toFinset]
    exact List.mem_of_mem_take (List.count_pos_iff.mp (by rw [hi]; decide))

/-- A half word with unit points is a half word: a unit point only repeats a line. -/
theorem isHalfWordOn_halfWithUnits {Z B : Finset Photon} {w : List Photon} (hw : IsHalfOn Z B w)
    (a : Fin w.length → Fin 5) : IsHalfWordOn Z (halfWithUnits w a) := by
  refine ⟨?_, ?_, notMem_halfWithUnits (by simp) (by decide) w a,
    notMem_halfWithUnits (by simp) (by decide) w a, ?_⟩
  · intro i hi
    rw [← count_filterMap_photonAt, filterMap_halfWithUnits]
    exact hw.cross_count i hi
  · intro i hi
    rw [← count_filterMap_photonAt, filterMap_halfWithUnits, hw.count_eq]
    by_cases hb : i ∈ B <;> simp [hi, hb]
  · intro p hp
    obtain ⟨n, hn, hb, hprefix⟩ := exists_prefix_halfWithUnits w a p hp
    obtain ⟨i, hi⟩ := hw.covered n hn hb
    refine ⟨i, ?_⟩
    simpa [photonsOver, ← count_filterMap_photonAt, hprefix] using hi

/-- The side photons of a half word with unit points. -/
theorem sidePhotons_halfWithUnits {Z B : Finset Photon} {w : List Photon} (hw : IsHalfOn Z B w)
    (hd : Disjoint Z B) (a : Fin w.length → Fin 5) : sidePhotons Z (halfWithUnits w a) = B := by
  rw [sidePhotons, wordPhotons_halfWithUnits, hw.support]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hi, hz⟩ => hi.resolve_left hz, fun hb =>
    ⟨Or.inr hb, fun hz => Finset.disjoint_left.mp hd hz hb⟩⟩

/-- The length of an irreducible word. -/
private theorem length_of_isIrreducibleWord {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) :
    w.length = 2 * U.card := by
  rw [← List.sum_toFinset_count_eq_length w, hw.2.1, Finset.sum_congr rfl hw.2.2.1]
  simp [mul_comm]

/-- Each photon has two ends in an irreducible word. -/
private theorem count_of_isIrreducibleWord {U : Finset Photon} {w : List Photon}
    (hw : IsIrreducibleWord U w) (i : Photon) :
    w.count i = if i ∈ U then 2 else 0 := by
  by_cases hi : i ∈ U
  · simp [hi, hw.2.2.1 i hi]
  · have hn : i ∉ w := by rwa [← List.mem_toFinset, hw.2.1]
    simp [hi, List.count_eq_zero.mpr hn]

/-- The irreducible words with a position of the external vertex that gives the kinds `c` to the
photons. -/
def positionedWords (c : Sides) (U : Finset Photon) : Finset ((Fin (2 * U.card) → Photon) × ℕ) :=
  ((irreducibleWords U).product (Finset.Ico 1 (2 * U.card))).filter fun fp =>
    ∀ i ∈ U, c i = sidesAt (List.ofFn fp.1) fp.2 i

/-- The three conditions on such a word and a position in it. -/
theorem mem_positionedWords {c : Sides} {U : Finset Photon} {f : Fin (2 * U.card) → Photon}
    {p : ℕ} :
    (f, p) ∈ positionedWords c U ↔
      IsIrreducibleWord U (List.ofFn f) ∧ (0 < p ∧ p < (List.ofFn f).length) ∧
        ∀ i ∈ U, c i = sidesAt (List.ofFn f) p i := by
  simp [positionedWords, irreducibleWords, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- The kind of a photon gives the number of its ends on each side of the external vertex. -/
private theorem count_take_drop {c : Sides} {U : Finset Photon} {w : List Photon} {p : ℕ}
    (hw : IsIrreducibleWord U w) (hp : ∀ i ∈ U, c i = sidesAt w p i) (i : Photon) :
    (w.take p).count i =
      (if i ∈ photonsOfKind c U Side.crossing then 1 else if i ∈ photonsOfKind c U
        Side.before then 2 else 0) ∧
    (w.drop p).count i =
      (if i ∈ photonsOfKind c U Side.crossing then 1 else if i ∈ photonsOfKind c U
        Side.after then 2 else 0) := by
  have hs := count_take_add_count_drop w p i
  rw [count_of_isIrreducibleWord hw] at hs
  by_cases hi : i ∈ U
  · simp only [hi, ite_true] at hs
    have hb : (w.take p).count i ≤ 2 := by omega
    have hc := hp i hi
    unfold sidesAt at hc
    interval_cases hn : (w.take p).count i
    · have hc' : c i = Side.after := by simpa [hn] using hc
      have hd : (w.drop p).count i = 2 := by omega
      simp [photonsOfKind, hi, hc', hd, Side.crossing, Side.before, Side.after]
    · have hc' : c i = Side.crossing := by simpa [hn] using hc
      have hd : (w.drop p).count i = 1 := by omega
      simp [photonsOfKind, hi, hc', hd]
    · have hc' : c i = Side.before := by simpa [hn] using hc
      have hd : (w.drop p).count i = 0 := by omega
      simp [photonsOfKind, hi, hc', hd, Side.crossing, Side.before, Side.after]
  · simp [photonsOfKind, hi]
    simp only [hi, ite_false] at hs
    omega

/-- The two parts of an irreducible word are half words, both read from the outer end. -/
theorem isHalfOn_take_drop {c : Sides} {U : Finset Photon} {w : List Photon} {p : ℕ}
    (hw : IsIrreducibleWord U w) (hp₀ : 0 < p) (hp₁ : p < w.length)
    (hp : ∀ i ∈ U, c i = sidesAt w p i) :
    IsHalfOn (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.before) (w.take p) ∧
      IsHalfOn (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.after)
      (w.drop p).reverse := by
  constructor
  · refine isHalfOn_of_count (disjoint_photonsOfKind (by decide))
        (fun i => (count_take_drop hw hp i).1) ?_
    intro n hn hle
    have hn' : n ≤ p := hle.trans (by simp)
    obtain ⟨i, _, hc⟩ := hw.2.2.2 n hn (by omega)
    exact ⟨i, by simpa [List.take_take, Nat.min_eq_left hn'] using hc⟩
  · refine isHalfOn_of_count (disjoint_photonsOfKind (by decide)) (fun i => ?_) ?_
    · simpa using (count_take_drop hw hp i).2
    · intro n hn hle
      simp only [List.length_reverse, List.length_drop] at hle
      have hcut : 0 < w.length - n := by omega
      obtain ⟨i, hi, hc⟩ := hw.2.2.2 (w.length - n) hcut (by omega)
      have hs := count_take_add_count_drop w (w.length - n) i
      rw [hw.2.2.1 i hi, hc] at hs
      refine ⟨i, ?_⟩
      rw [List.take_reverse, List.count_reverse, List.length_drop, List.drop_drop,
        show p + (w.length - p - n) = w.length - n by omega]
      omega

/-- Two half words with the same crossing photons give an irreducible word, and the photons have the
given kinds. -/
private theorem isIrreducibleWord_append_reverse {c : Sides} {U : Finset Photon} {l r : List Photon}
    (hz : (photonsOfKind c U Side.crossing).Nonempty)
    (hl : IsHalfOn (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.before) l)
    (hr : IsHalfOn (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.after) r) :
    IsIrreducibleWord U (l ++ r.reverse) ∧
      (0 < l.length ∧ l.length < (l ++ r.reverse).length) ∧
      ∀ i ∈ U, c i = sidesAt (l ++ r.reverse) l.length i := by
  let w := l ++ r.reverse
  obtain ⟨z, hz⟩ := hz
  have hzl : 0 < l.length := by
    have hm : z ∈ l := List.count_pos_iff.mp (by rw [hl.cross_count z hz]; decide)
    exact List.length_pos_of_mem hm
  have hzr : 0 < r.length := by
    have hm : z ∈ r := List.count_pos_iff.mp (by rw [hr.cross_count z hz]; decide)
    exact List.length_pos_of_mem hm
  have hc (i : Photon) : w.count i = if i ∈ U then 2 else 0 := by
    rw [show w.count i = l.count i + r.count i by simp [w], hl.count_eq, hr.count_eq]
    by_cases hi : i ∈ U
    · rcases side_cases (c i) with h | h | h <;>
        simp [hi, photonsOfKind, h, Side.crossing, Side.before, Side.after]
    · simp [hi, photonsOfKind]
  have hs : w.toFinset = U := by
    ext i
    rw [List.mem_toFinset, ← List.count_pos_iff, hc]
    by_cases hi : i ∈ U <;> simp [hi]
  have hlen : w.length = l.length + r.length := by simp [w]
  change IsIrreducibleWord U w ∧ (0 < l.length ∧ l.length < w.length) ∧ _
  refine ⟨⟨⟨z, photonsOfKind_subset c U Side.crossing hz⟩, hs,
      fun i hi => by rw [hc, ite_eq_left hi], ?_⟩, ⟨hzl, by omega⟩, ?_⟩
  · intro n hn hlt
    by_cases hle : n ≤ l.length
    · obtain ⟨i, hi⟩ := hl.covered n hn hle
      have ht : (w.take n).count i = 1 := by
        simpa [w, List.take_append_of_le_length hle] using hi
      exact ⟨i, hs ▸ List.mem_toFinset.mpr
        (List.mem_of_mem_take (List.count_pos_iff.mp (by rw [ht]; decide))), ht⟩
    · have hp : 0 < w.length - n := by omega
      have hq : w.length - n ≤ r.length := by omega
      obtain ⟨i, hi⟩ := hr.covered (w.length - n) hp hq
      have ht : (w.reverse.take (w.length - n)).count i = 1 := by
        rw [show w.reverse = r ++ l.reverse by simp [w, List.reverse_append],
          List.take_append_of_le_length hq]
        exact hi
      rw [List.take_reverse, List.count_reverse, Nat.sub_sub_self (Nat.le_of_lt hlt)] at ht
      have hin : i ∈ U := hs ▸ List.mem_toFinset.mpr
        (List.mem_of_mem_drop (List.count_pos_iff.mp (by rw [ht]; decide)))
      have hsum := count_take_add_count_drop w n i
      rw [ht, hc i, ite_eq_left hin] at hsum
      exact ⟨i, hin, by omega⟩
  · intro i hi
    rw [sidesAt, List.take_left, hl.count_eq]
    rcases side_cases (c i) with h | h | h <;>
      simp [hi, photonsOfKind, h, Side.crossing, Side.before, Side.after]

/-- A list of given length as a function. -/
private def lettersOf {n : ℕ} (w : List Photon) (h : w.length = n) : Fin n → Photon :=
  fun i => w.get (i.cast h.symm)

/-- The list of the values of this function. -/
private theorem ofFn_lettersOf {n : ℕ} (w : List Photon) (h : w.length = n) :
    List.ofFn (lettersOf w h) = w := by
  cases h
  exact List.ofFn_get w

/-- **The sum over the irreducible words and the positions of the external vertex** is a sum over
pairs of half words. -/
theorem sum_positionedWords {M : Type} [AddCommMonoid M] {c : Sides} {U : Finset Photon}
    (hz : (photonsOfKind c U Side.crossing).Nonempty) (F : List Photon → List Photon → M) :
    (∑ x ∈ positionedWords c U, F ((List.ofFn x.1).take x.2) ((List.ofFn x.1).drop x.2).reverse) =
      ∑ f ∈ halfWords (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.before),
          ∑ g ∈ halfWords (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.after),
        F (List.ofFn f) (List.ofFn g) := by
  let s := positionedWords c U
  let L := halfWords (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.before)
  let R := halfWords (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.after)
  rw [← Finset.sum_product']
  change (∑ x ∈ s, _) = ∑ y ∈ L ×ˢ R, _
  have hs (x : (Fin (2 * U.card) → Photon) × ℕ) (hx : x ∈ s) :
      IsHalfOn (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.before)
          ((List.ofFn x.1).take x.2) ∧
      IsHalfOn (photonsOfKind c U Side.crossing) (photonsOfKind c U Side.after)
          ((List.ofFn x.1).drop x.2).reverse := by
    obtain ⟨hw, ⟨hp₀, hp₁⟩, hpaint⟩ := mem_positionedWords.mp hx
    exact isHalfOn_take_drop hw hp₀ hp₁ hpaint
  let split (x : (Fin (2 * U.card) → Photon) × ℕ) (hx : x ∈ s) :=
    (lettersOf _ (hs x hx).1.length_eq,
      lettersOf _ (hs x hx).2.length_eq)
  have split_left (x : (Fin (2 * U.card) → Photon) × ℕ) (hx : x ∈ s) :
      List.ofFn (split x hx).1 = (List.ofFn x.1).take x.2 :=
    ofFn_lettersOf _ (hs x hx).1.length_eq
  have split_right (x : (Fin (2 * U.card) → Photon) × ℕ) (hx : x ∈ s) :
      List.ofFn (split x hx).2 = ((List.ofFn x.1).drop x.2).reverse :=
    ofFn_lettersOf _ (hs x hx).2.length_eq
  have hj (y : (Fin ((photonsOfKind c U Side.crossing).card +
      2 * (photonsOfKind c U Side.before).card) → Photon) ×
        (Fin ((photonsOfKind c U Side.crossing).card + 2 * (photonsOfKind c U Side.after).card) →
          Photon)) (hy : y ∈ L ×ˢ R) :
      IsIrreducibleWord U (List.ofFn y.1 ++ (List.ofFn y.2).reverse) ∧
      (0 < (List.ofFn y.1).length ∧
        (List.ofFn y.1).length < (List.ofFn y.1 ++ (List.ofFn y.2).reverse).length) ∧
      ∀ i ∈ U, c i = sidesAt (List.ofFn y.1 ++ (List.ofFn y.2).reverse) (List.ofFn y.1).length
        i := by
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hy
    exact isIrreducibleWord_append_reverse hz (mem_halfWords_iff.mp hl) (mem_halfWords_iff.mp hr)
  let join (y) (hy : y ∈ L ×ˢ R) :=
    (lettersOf _ (length_of_isIrreducibleWord (hj y hy).1), (List.ofFn y.1).length)
  have join_list (y) (hy : y ∈ L ×ˢ R) :
      List.ofFn (join y hy).1 = List.ofFn y.1 ++ (List.ofFn y.2).reverse :=
    ofFn_lettersOf _ (length_of_isIrreducibleWord (hj y hy).1)
  have join_probe (y) (hy : y ∈ L ×ˢ R) : (join y hy).2 = (List.ofFn y.1).length := rfl
  have hlr (x) (hx : x ∈ s) : split x hx ∈ L ×ˢ R := by
    refine Finset.mem_product.mpr ⟨mem_halfWords_iff.mpr ?_, mem_halfWords_iff.mpr ?_⟩
    · rw [split_left x hx]
      exact (hs x hx).1
    · rw [split_right x hx]
      exact (hs x hx).2
  have huv (y) (hy : y ∈ L ×ˢ R) : join y hy ∈ s := by
    apply mem_positionedWords.mpr
    rw [join_list y hy]
    exact hj y hy
  refine Finset.sum_bij' split join hlr huv ?_ ?_ ?_
  · intro x hx
    apply Prod.ext
    · apply List.ofFn_injective
      rw [join_list _ (hlr x hx), split_left x hx, split_right x hx, List.reverse_reverse,
          List.take_append_drop]
    · rw [join_probe _ (hlr x hx), split_left x hx, List.length_take,
        Nat.min_eq_left (mem_positionedWords.mp hx).2.1.2.le]
  · intro y hy
    apply Prod.ext
    · apply List.ofFn_injective
      rw [split_left _ (huv y hy), join_list y hy, join_probe y hy, List.take_left]
    · apply List.ofFn_injective
      rw [split_right _ (huv y hy), join_list y hy, join_probe y hy, List.drop_left,
          List.reverse_reverse]
  · intro x hx
    rw [split_left x hx, split_right x hx]

end HalfPairs

end

end QED.FourLoop.GroupV.SoftLimit

end
