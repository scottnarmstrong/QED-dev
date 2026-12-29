/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.Definitions
public import QED.FourLoop.GroupV.HardLimit.WordLemmas

/-!
# Pairings that split at a hard block

A word `P ++ B ++ Q` has the lines of the block `B` and the other lines (`lineSplitEquiv`,
`innerLine`, `outerLine`). In the limit, a pairing contributes only if it pairs all lines of the
block among themselves.

* `joinPairings`: the pairing that consists of one of the lines of the block and one of the others.
* `exists_eq_join_of_ne_zero`: a term with the maximal number of leading covariances, none of which
  is zero, comes from a pairing of this form.
* `lineFactors`, `lineFactors_split`: the factors of a word, with the lines between the points, and
  the same list around one of its points.
* `wordTrace_renameIndex`: the trace does not depend on the names of the indices of the pairs.
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set Matrix
open QED.DimReg.DilVal QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

namespace BlockPoint

/-! ### The word around a block -/

/-- No hard photon has exactly one end in this part of the word. -/
def IsClosedPrefix (S : Finset Photon) (w : PhotonWord) : Prop :=
  ∀ i ∈ S, w.count (.photon i) ≠ 1

/-- The first point is an end of a hard photon. -/
def StartsHard (S : Finset Photon) (w : PhotonWord) : Prop :=
  ∃ a u, w = a :: u ∧ IsHardPoint S a

/-- No hard photon crosses the ends of a block, and a block with more than one point starts with an
end of a hard photon. -/
theorem blocksFrom_boundaries (S : Finset Photon) (rest pre cur : PhotonWord)
    (hpre : IsClosedPrefix S pre) (hend : IsClosedPrefix S (pre ++ cur ++ rest))
    (hcur : cur = [] ∨ StartsHard S cur) :
    ∀ bp B bq, blocksFrom S (pre ++ cur) cur rest = bp ++ B :: bq →
      IsClosedPrefix S (pre ++ bp.flatten) ∧ IsClosedPrefix S (pre ++ bp.flatten ++ B) ∧
        (B.length = 1 ∨ StartsHard S B) := by
  induction rest generalizing pre cur with
  | nil =>
    intro bp B bq heq
    rcases hcur with rfl | hcur
    · simp [blocksFrom] at heq
    · have hc : cur ≠ [] := by obtain ⟨a, u, rfl, _⟩ := hcur; simp
      cases bp with
      | nil =>
        simp [blocksFrom, hc] at heq
        rcases heq with ⟨rfl, rfl⟩
        simpa using And.intro hpre (And.intro (by simpa using hend : IsClosedPrefix S (pre ++ cur))
          (Or.inr hcur : cur.length = 1 ∨ StartsHard S cur))
      | cons D bp => simp [blocksFrom, hc] at heq
  | cons x xs ih =>
    intro bp B bq heq
    rw [blocksFrom] at heq
    split at heq
    · rename_i hopen
      have hfirst : StartsHard S (cur ++ [x]) := by
        rcases hcur with rfl | ⟨a, u, rfl, ha⟩
        · obtain ⟨i, hi, hn⟩ := hopen
          have hx : x = .photon i := by
            by_contra h
            apply hpre i hi
            simpa [List.count_append, h, Ne.symm h] using hn
          exact ⟨x, [], rfl, i, hi, hx⟩
        · exact ⟨a, u ++ [x], rfl, ha⟩
      exact ih pre (cur ++ [x]) hpre (by simpa [List.append_assoc] using hend)
        (Or.inr hfirst) bp B bq (by simpa [List.append_assoc] using heq)
    · rename_i hshut
      have hnext : IsClosedPrefix S (pre ++ (cur ++ [x])) := by
        simpa [IsClosedPrefix, List.append_assoc] using hshut
      cases bp with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, _⟩ := heq
        refine ⟨by simpa using hpre, by simpa using hnext, ?_⟩
        rcases hcur with rfl | ⟨a, u, rfl, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, u ++ [x], rfl, ha⟩
      | cons D bp =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, heq⟩ := heq
        have h := ih (pre ++ (cur ++ [x])) [] hnext
          (by simpa [List.append_assoc] using hend) (Or.inl rfl) bp B bq
          (by simpa [List.append_assoc] using heq)
        simpa [List.append_assoc] using h

/-- A block with one point that belongs to no hard photon consists of this point and the parts
before and after it. -/
theorem exists_split_of_loosePoints {S : Finset Photon} {B : PhotonWord} {x : Point 4}
    (h : loosePoints S B = [x]) :
    ∃ L R : PhotonWord, B = L ++ x :: R ∧ ¬ IsHardPoint S x ∧
      (∀ z ∈ L ++ R, IsHardPoint S z) := by
  induction B with
  | nil => simp [loosePoints] at h
  | cons z B ih =>
    by_cases hz : IsHardPoint S z
    · have hB : loosePoints S B = [x] := by simpa [loosePoints, hz] using h
      obtain ⟨L, R, rfl, hx, hLR⟩ := ih hB
      exact ⟨z :: L, R, rfl, hx, by simpa [hz] using hLR⟩
    · have heq : z = x ∧ loosePoints S B = [] := by simpa [loosePoints, hz] using h
      obtain ⟨rfl, hB⟩ := heq
      refine ⟨[], B, rfl, hz, ?_⟩
      simpa [loosePoints, List.filter_eq_nil_iff] using hB

/-- The hard points of such a block, the position of the other point, and the block with a unit
point in its place. -/
theorem hardCore_split {S : Finset Photon} {L R : PhotonWord} {x : Point 4}
    (hx : ¬ IsHardPoint S x) (hLR : ∀ z ∈ L ++ R, IsHardPoint S z) (hL : L ≠ []) :
    hardCore S (L ++ x :: R) = L ++ R ∧
    loosePosition S (L ++ x :: R) + 1 = L.length ∧
    unitBlock S (L ++ x :: R) = L ++ .unit :: R := by
  have hl : ∀ z ∈ L, IsHardPoint S z := fun z hz => hLR z (List.mem_append_left R hz)
  have hr : ∀ z ∈ R, IsHardPoint S z := fun z hz => hLR z (List.mem_append_right L hz)
  have takeAll (W : PhotonWord) (hW : ∀ z ∈ W, IsHardPoint S z) :
      W.takeWhile (fun z => decide (IsHardPoint S z)) = W := by
    induction W with
    | nil => rfl
    | cons z zs ih =>
      rw [List.takeWhile_cons_of_pos (by simp [hW z (by simp)]),
        ih (fun w hw => hW w (List.mem_cons_of_mem _ hw))]
  have ht := takeAll L hl
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL
  refine ⟨?_, ?_, ?_⟩
  · have hfL : L.filter (fun z => decide (IsHardPoint S z)) = L :=
      List.filter_eq_self.mpr (fun z hz => by simp [hl z hz])
    have hfR : R.filter (fun z => decide (IsHardPoint S z)) = R :=
      List.filter_eq_self.mpr (fun z hz => by simp [hr z hz])
    simp [hardCore, List.filter_append, hx, hfL, hfR]
  · simp only [loosePosition, List.takeWhile_append, ht]
    simp [List.takeWhile_cons_of_neg, hx, Nat.sub_add_cancel hpos]
  · have mapHard (W : PhotonWord) (hW : ∀ z ∈ W, IsHardPoint S z) :
        W.map (fun z => if IsHardPoint S z then z else Point.unit) = W := by
      simpa only [List.map_id] using
        (List.map_congr_left (f := fun z => if IsHardPoint S z then z else Point.unit)
          (g := id) (fun z hz => ite_eq_left (hW z hz)))
    simp [unitBlock, List.map_append, hx, mapHard L hl, mapHard R hr]

/-- A hard photon has both ends in a block or none. -/
theorem count_hardPhoton_block {S : Finset Photon} {P B Q : PhotonWord}
    (h : IsClosedCovered (P ++ B ++ Q)) (hP : IsClosedPrefix S P) (hPB : IsClosedPrefix S (P ++ B))
    {i : Photon} (hi : i ∈ S) : B.count (.photon i) = 0 ∨ B.count (.photon i) = 2 := by
  have htot := h.2.1 i
  have h0 := hP i hi
  have h1 := hPB i hi
  simp only [List.count_append] at htot h1
  omega

/-- Such a block has twice as many lines as hard photons. -/
theorem lineCount_of_one_loose {S : Finset Photon} {P L R Q : PhotonWord} {x : Point 4}
    (hx : ¬ IsHardPoint S x) (hh : ∀ z ∈ L ++ R, IsHardPoint S z)
    (h : IsClosedCovered (P ++ (L ++ x :: R) ++ Q))
    (hP : IsClosedPrefix S P) (hPB : IsClosedPrefix S (P ++ (L ++ x :: R))) :
    (∀ i : Photon, (L ++ R).count (.photon i) = 0 ∨ (L ++ R).count (.photon i) = 2) ∧
      lineCount (L ++ x :: R) = 2 * (photonsOf (L ++ R)).card := by
  have hc (i : Photon) : (L ++ R).count (.photon i) = 0 ∨ (L ++ R).count (.photon i) = 2 := by
    by_cases hm : Point.photon i ∈ L ++ R
    · obtain ⟨j, hj, he⟩ := hh (.photon i) hm
      have hi : i ∈ S := by simpa using (Point.photon.inj he ▸ hj)
      have hne : x ≠ .photon i := fun he => hx ⟨i, hi, he⟩
      simpa [List.count_append, List.count_cons, hne, Ne.symm hne] using
        (count_hardPhoton_block h hP hPB hi)
    · exact Or.inl (List.count_eq_zero.mpr hm)
  refine ⟨hc, ?_⟩
  have hlen : lineCount (L ++ x :: R) = (L ++ R).length := by
    simp only [lineCount, List.length_append, List.length_cons]
    omega
  rw [hlen, length_eq_sum_count _ (fun z hz => by obtain ⟨i, _, he⟩ := hh z hz; exact ⟨i, he⟩)]
  unfold photonsOf
  rw [Nat.mul_comm 2, ← Nat.nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hc i with hc | hc
  · simp [hc, List.count_eq_zero.mp hc]
  · have hm : Point.photon i ∈ L ++ R := List.count_pos_iff.mp (by omega)
    simp [hc, hm]

/-! ### The lines of a block and the other lines -/

section Pairings

variable {k m n : ℕ}

/-- The lines of a word: `k` lines of a block from position `p` on, and the other `m` lines. -/
def lineSplitEquiv (p : ℕ) (hp : p ≤ m) (hn : n = k + m) : Fin k ⊕ Fin m ≃ Fin n where
  toFun
    | .inl e => ⟨p + e, by have := e.isLt; omega⟩
    | .inr f => ⟨lineAfterInsert p k f, by
        have := f.isLt
        unfold lineAfterInsert
        split <;> omega⟩
  invFun e :=
    if h : p ≤ e.val ∧ e.val < p + k then .inl ⟨e.val - p, by omega⟩
    else .inr ⟨if e.val < p then e.val else e.val - k, by
      have := e.isLt
      split <;> omega⟩
  left_inv := by
    intro e
    cases e with
    | inl e =>
      have he := e.isLt
      dsimp only
      rw [dite_eq_left (show p ≤ p + e.val ∧ p + e.val < p + k by omega)]
      exact congrArg Sum.inl (Fin.ext (by simp))
    | inr e =>
      have he := e.isLt
      unfold lineAfterInsert
      by_cases h : e.val < p
      · simp [h, show ¬ (p ≤ e.val ∧ e.val < p + k) by omega]
      · have h' : ¬ (e.val + k < p) := by omega
        simp [h, h']
  right_inv := by
    intro e
    have he := e.isLt
    apply Fin.ext
    dsimp only
    by_cases h : p ≤ e.val ∧ e.val < p + k
    · rw [dite_eq_left h]
      change p + (e.val - p) = e.val
      omega
    · rw [dite_eq_right h]
      change lineAfterInsert p k (if e.val < p then e.val else e.val - k) = e.val
      unfold lineAfterInsert
      by_cases hlt : e.val < p
      · simp [hlt]
      · rw [ite_eq_right hlt, ite_eq_right (show ¬ (e.val - k < p) by omega)]
        omega

/-- The lines of the block, as lines of the word. -/
def innerLine (E : Fin k ⊕ Fin m ≃ Fin n) : Fin k ↪ Fin n :=
  Function.Embedding.inl.trans E.toEmbedding

/-- The other lines, as lines of the word. -/
def outerLine (E : Fin k ⊕ Fin m ≃ Fin n) : Fin m ↪ Fin n :=
  Function.Embedding.inr.trans E.toEmbedding

/-- The number of a line of the block in the word. -/
@[local simp] theorem innerLine_val (p : ℕ) (hp : p ≤ m) (hn : n = k + m) (e : Fin k) :
    (innerLine (lineSplitEquiv p hp hn) e).val = p + e.val := rfl

/-- The number of another line in the word. -/
@[local simp] theorem outerLine_val (p : ℕ) (hp : p ≤ m) (hn : n = k + m) (f : Fin m) :
    (outerLine (lineSplitEquiv p hp hn) f).val = lineAfterInsert p k f.val := rfl

/-- The new numbers of the other lines are in the old order. -/
theorem lineAfterInsert_strictMono (p k : ℕ) : StrictMono (lineAfterInsert p k) := by
  intro a b h
  dsimp [lineAfterInsert]
  split <;> split <;> omega

/-- The lines of the block keep their order. -/
theorem innerLine_strictMono (p : ℕ) (hp : p ≤ m) (hn : n = k + m) :
    StrictMono (innerLine (lineSplitEquiv p hp hn)) := by
  intro a b hab
  exact Nat.add_lt_add_left hab p

/-- The other lines keep their order. -/
theorem outerLine_strictMono (p : ℕ) (hp : p ≤ m) (hn : n = k + m) :
    StrictMono (outerLine (lineSplitEquiv p hp hn)) := by
  intro a b hab
  exact lineAfterInsert_strictMono p k hab

/-- No line is both in the block and outside. -/
@[local simp] theorem innerLine_ne_outerLine (E : Fin k ⊕ Fin m ≃ Fin n) (e : Fin k) (f : Fin m) :
    innerLine E e ≠ outerLine E f := by
  intro h
  have he : Sum.inl e = Sum.inr f := E.injective h
  cases he

/-- No line is both outside and in the block. -/
@[local simp] theorem outerLine_ne_innerLine (E : Fin k ⊕ Fin m ≃ Fin n) (f : Fin m) (e : Fin k) :
    outerLine E f ≠ innerLine E e := (innerLine_ne_outerLine E e f).symm

/-- A line of the block is in no set of other lines. -/
@[local simp] theorem innerLine_not_mem_map (E : Fin k ⊕ Fin m ≃ Fin n)
    (e : Fin k) (U : Finset (Fin m)) : innerLine E e ∉ U.map (outerLine E) := by
  simp [Finset.mem_map]

/-- Each line is in the block or outside. -/
theorem eq_innerLine_or_outerLine (E : Fin k ⊕ Fin m ≃ Fin n) (e : Fin n) :
    (∃ f, e = innerLine E f) ∨ (∃ f, e = outerLine E f) := by
  obtain ⟨f, rfl⟩ := E.surjective e
  cases f with
  | inl f => exact Or.inl ⟨f, rfl⟩
  | inr f => exact Or.inr ⟨f, rfl⟩

/-- A set of lines of the block and a set of other lines are disjoint. -/
theorem disjoint_innerLine_outerLine (E : Fin k ⊕ Fin m ≃ Fin n) (U : Finset (Fin k))
    (V : Finset (Fin m)) : Disjoint (U.map (innerLine E)) (V.map (outerLine E)) := by
  rw [Finset.disjoint_left]
  intro x hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx
  exact innerLine_not_mem_map E e V

/-- The lines that are the first of a pair. -/
def firstLines (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun e => e < σ e

/-- A line is the first of its pair if its number is smaller than that of its partner. -/
@[local simp] theorem mem_firstLines (σ : Equiv.Perm (Fin n)) (e : Fin n) :
    e ∈ firstLines σ ↔ e < σ e := by simp [firstLines]

/-- A pairing is a permutation that is its own inverse. -/
theorem mem_pairings_iff (σ : Equiv.Perm (Fin n)) :
    σ ∈ pairings n ↔ Function.Involutive σ := by simp [pairings, Function.Involutive]

/-- A pairing of all lines is a pairing without a fixed line. -/
theorem mem_pairingsOff_empty_iff (σ : Equiv.Perm (Fin n)) :
    σ ∈ pairingsOff n ∅ ↔ Function.Involutive σ ∧ ∀ e, σ e ≠ e := by
  simp [pairingsOff, mem_pairings_iff]

/-- A pairing moves twice as many lines as it has pairs. -/
theorem card_moved_eq {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ) :
    (Finset.univ.filter fun e => σ e ≠ e).card = 2 * (firstLines σ).card := by
  have hd : Disjoint (firstLines σ) ((firstLines σ).map σ.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro e he hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hm
    rw [mem_firstLines] at hf
    rw [mem_firstLines] at he
    change σ f < σ (σ f) at he
    rw [hσ f] at he
    exact (not_lt_of_gt hf) he
  have heq :
      (Finset.univ.filter fun e => σ e ≠ e) = firstLines σ ∪ (firstLines σ).map σ.toEmbedding := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_firstLines,
      Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro he
      rcases lt_or_gt_of_ne he with hr | hr
      · exact Or.inr ⟨σ e, (by rwa [hσ e]), hσ e⟩
      · exact Or.inl hr
    · rintro (he | ⟨f, hf, rfl⟩)
      · exact he.ne'
      · rw [hσ f]
        exact hf.ne
  rw [heq, Finset.card_union_of_disjoint hd, Finset.card_map, two_mul]

/-- There are at most half as many pairs as lines. -/
theorem two_mul_card_firstLines_le {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ) :
    2 * (firstLines σ).card ≤ n := by
  rw [← card_moved_eq hσ]
  simpa using Finset.card_le_card (Finset.filter_subset (fun e => σ e ≠ e) Finset.univ)

/-- There are half as many pairs as lines if and only if all lines are paired. -/
theorem two_mul_card_firstLines_eq_iff {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ) :
    2 * (firstLines σ).card = n ↔ ∀ e, σ e ≠ e := by
  rw [← card_moved_eq hσ]
  have hs := Finset.filter_subset (fun e => σ e ≠ e) Finset.univ
  constructor
  · intro h e
    have heq := Finset.eq_of_subset_of_card_le hs (by simpa using h.ge)
    have he : e ∈ Finset.univ.filter (fun e => σ e ≠ e) := by rw [heq]; exact Finset.mem_univ e
    exact (Finset.mem_filter.mp he).2
  · intro h
    simp [h]

/-- The restriction of a pairing to some of the lines. A line is not paired if its partner is not
among them. -/
def restrictFun {a : ℕ} (f : Fin a ↪ Fin n) (σ : Equiv.Perm (Fin n)) (e : Fin a) :
    Fin a :=
  if h : ∃ g, f g = σ (f e) then Classical.choose h else e

/-- The restriction, if the partner is in the range. -/
theorem restrictFun_of_eq {a : ℕ} {f : Fin a ↪ Fin n} {σ : Equiv.Perm (Fin n)}
    {e g : Fin a} (hg : f g = σ (f e)) : restrictFun f σ e = g := by
  unfold restrictFun
  rw [dite_eq_left ⟨g, hg⟩]
  exact f.injective ((Classical.choose_spec (⟨g, hg⟩ : ∃ g, f g = σ (f e))).trans hg.symm)

/-- The restriction of a pairing is its own inverse. -/
theorem restrictFun_involutive {a : ℕ} (f : Fin a ↪ Fin n) {σ : Equiv.Perm (Fin n)}
    (hσ : Function.Involutive σ) : Function.Involutive (restrictFun f σ) := by
  intro e
  by_cases he : ∃ g, f g = σ (f e)
  · obtain ⟨g, hg⟩ := he
    rw [restrictFun_of_eq hg, restrictFun_of_eq (e := g) (g := e) (by rw [hg, hσ])]
  · have heq : restrictFun f σ e = e := dite_eq_right he
    rw [heq, heq]

/-- The restriction of a pairing to some of the lines, as a permutation. -/
def restrictPairing {a : ℕ} (f : Fin a ↪ Fin n) {σ : Equiv.Perm (Fin n)}
    (hσ : Function.Involutive σ) : Equiv.Perm (Fin a) :=
  Function.Involutive.toPerm (restrictFun f σ) (restrictFun_involutive f hσ)

/-- The restricted pairing, if the partner is in the range. -/
theorem restrictPairing_of_eq {a : ℕ} {f : Fin a ↪ Fin n}
    {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ)
    {e g : Fin a} (hg : f g = σ (f e)) : restrictPairing f hσ e = g :=
  restrictFun_of_eq hg

/-- The partner in the restricted pairing is the partner in the word. -/
theorem apply_restrictPairing {a : ℕ} {f : Fin a ↪ Fin n}
    {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ)
    {e : Fin a} (he : ∃ g, f g = σ (f e)) : f (restrictPairing f hσ e) = σ (f e) := by
  obtain ⟨g, hg⟩ := he
  rwa [restrictPairing_of_eq hσ hg]

/-- The pairing that consists of a pairing of the lines of the block and one of the other lines. -/
def joinPairings (E : Fin k ⊕ Fin m ≃ Fin n) (τ : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  E.permCongr (τ.sumCongr σ)

/-- The joined pairing on the lines of the block. -/
@[local simp] theorem joinPairings_innerLine (E : Fin k ⊕ Fin m ≃ Fin n)
    (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m)) (e : Fin k) :
    joinPairings E τ σ (innerLine E e) = innerLine E (τ e) := by
  change E (Sum.map τ σ (E.symm (E (.inl e)))) = E (.inl (τ e))
  simp

/-- The joined pairing on the other lines. -/
@[local simp] theorem joinPairings_outerLine (E : Fin k ⊕ Fin m ≃ Fin n)
    (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m)) (e : Fin m) :
    joinPairings E τ σ (outerLine E e) = outerLine E (σ e) := by
  change E (Sum.map τ σ (E.symm (E (.inr e)))) = E (.inr (σ e))
  simp

/-- The joined permutation of two pairings is a pairing. -/
theorem joinPairings_involutive {E : Fin k ⊕ Fin m ≃ Fin n}
    {τ : Equiv.Perm (Fin k)} {σ : Equiv.Perm (Fin m)}
    (hτ : Function.Involutive τ) (hσ : Function.Involutive σ) :
    Function.Involutive (joinPairings E τ σ) := by
  intro e
  rcases eq_innerLine_or_outerLine E e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · simp only [joinPairings_innerLine, hτ f]
  · simp only [joinPairings_outerLine, hσ f]

/-- The two pairings are determined by the joined one. -/
theorem joinPairings_injective {E : Fin k ⊕ Fin m ≃ Fin n}
    {τ₁ τ₂ : Equiv.Perm (Fin k)} {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (h : joinPairings E τ₁ σ₁ = joinPairings E τ₂ σ₂) : τ₁ = τ₂ ∧ σ₁ = σ₂ := by
  constructor
  · apply Equiv.ext
    intro e
    have he := congrArg (fun π : Equiv.Perm (Fin n) => π (innerLine E e)) h
    exact (innerLine E).injective (by simpa only [joinPairings_innerLine] using he)
  · apply Equiv.ext
    intro e
    have he := congrArg (fun π : Equiv.Perm (Fin n) => π (outerLine E e)) h
    exact (outerLine E).injective (by simpa only [joinPairings_outerLine] using he)

/-- The lines whose images under an embedding are in a given set. -/
def preimageLines {a : ℕ} (f : Fin a ↪ Fin n) (J : Finset (Fin n)) : Finset (Fin a) :=
  Finset.univ.filter fun e => f e ∈ J

/-- The lines whose images are in a given set. -/
@[local simp] theorem mem_preimageLines {a : ℕ} (f : Fin a ↪ Fin n) (J : Finset (Fin n))
    (e : Fin a) : e ∈ preimageLines f J ↔ f e ∈ J := by simp [preimageLines]

/-- The first lines of the pairs stay first lines after the restriction. -/
theorem preimageLines_subset {a : ℕ} {f : Fin a ↪ Fin n} (hf : StrictMono f)
    {J : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ)
    (hJ : J ⊆ firstLines σ) (hmatch : ∀ e ∈ preimageLines f J, ∃ g, f g = σ (f e)) :
    preimageLines f J ⊆ firstLines (restrictPairing f hσ) := by
  intro e he
  have h := (mem_firstLines _ _).mp (hJ ((mem_preimageLines _ _ _).mp he))
  rw [mem_firstLines, ← hf.lt_iff_lt, apply_restrictPairing hσ (hmatch e he)]
  exact h

/-- A set of lines consists of its part in the block and its part outside. -/
theorem map_preimageLines (E : Fin k ⊕ Fin m ≃ Fin n) (J : Finset (Fin n)) :
    (preimageLines (innerLine E) J).map (innerLine E) ∪ (preimageLines (outerLine E) J).map
        (outerLine E) = J := by
  ext e
  rcases eq_innerLine_or_outerLine E e with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;>
    simp [Finset.mem_map']

/-- All pairs of the block and a set of pairs of the other lines. -/
def joinFirstLines (E : Fin k ⊕ Fin m ≃ Fin n) (τ : Equiv.Perm (Fin k)) (J : Finset (Fin m)) :
    Finset (Fin n) :=
  (firstLines τ).map (innerLine E) ∪ J.map (outerLine E)

/-- The first lines of the joined pairing. -/
theorem firstLines_joinPairings (E : Fin k ⊕ Fin m ≃ Fin n)
    (hB : StrictMono (innerLine E)) (hO : StrictMono (outerLine E))
    (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m)) :
    firstLines (joinPairings E τ σ) = joinFirstLines E τ (firstLines σ) := by
  ext e
  rcases eq_innerLine_or_outerLine E e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · simp [joinFirstLines, Finset.mem_map', hB.lt_iff_lt]
  · simp [joinFirstLines, Finset.mem_map', hO.lt_iff_lt]

/-- The remaining pairs are pairs of the other lines. -/
theorem firstLines_sdiff_joinFirstLines (E : Fin k ⊕ Fin m ≃ Fin n) (hB : StrictMono (innerLine E))
    (hO : StrictMono (outerLine E)) (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m))
    (J : Finset (Fin m)) :
    firstLines (joinPairings E τ σ) \ joinFirstLines E τ J =
      (firstLines σ \ J).map (outerLine E) := by
  rw [firstLines_joinPairings E hB hO]
  ext e
  rcases eq_innerLine_or_outerLine E e with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;>
    simp [joinFirstLines, Finset.mem_map']

/-- The sets of pairs with a given number of elements; each pair is given by its first line. -/
def pairSubsets (a b : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  (firstLines σ).powerset.filter fun J => J.card + a = b

/-- The sets of `b - a` pairs of a pairing. -/
@[local simp] theorem mem_pairSubsets {a b : ℕ} {σ : Equiv.Perm (Fin n)} {J : Finset (Fin n)} :
    J ∈ pairSubsets a b σ ↔ J ⊆ firstLines σ ∧ J.card + a = b := by simp [pairSubsets]

/-- The numbers of pairs add up for the joined pairing. -/
theorem joinFirstLines_mem {E : Fin k ⊕ Fin m ≃ Fin n}
    (hB : StrictMono (innerLine E)) (hO : StrictMono (outerLine E))
    {a b a' b' c : ℕ} (hk : k = 2 * c) (ha : a = c + a') (hb : b = k + b')
    {τ : Equiv.Perm (Fin k)} {σ : Equiv.Perm (Fin m)} (hτ : τ ∈ pairingsOff k ∅)
    {J : Finset (Fin m)} (hJ : J ∈ pairSubsets a' b' σ) :
    joinFirstLines E τ J ∈ pairSubsets a b (joinPairings E τ σ) := by
  have hτ' := (mem_pairingsOff_empty_iff τ).mp hτ
  have hcount := (two_mul_card_firstLines_eq_iff hτ'.1).mpr hτ'.2
  obtain ⟨hs, hc⟩ := mem_pairSubsets.mp hJ
  rw [mem_pairSubsets, firstLines_joinPairings E hB hO]
  refine ⟨Finset.union_subset_union (fun _ h => h) (Finset.map_subset_map.mpr hs), ?_⟩
  rw [joinFirstLines, Finset.card_union_of_disjoint (disjoint_innerLine_outerLine E _ _),
    Finset.card_map, Finset.card_map]
  omega

/-- **A nonzero term with the maximal number of leading covariances** comes from a pairing of all
lines of the block and a pairing of the other lines. -/
theorem exists_eq_join_of_ne_zero {E : Fin k ⊕ Fin m ≃ Fin n}
    (hB : StrictMono (innerLine E)) (hO : StrictMono (outerLine E))
    {a b a' b' c : ℕ} (hk : k = 2 * c) (ha : a = c + a') (hb : b = k + b')
    (I₁ : Fin n → Fin n → ℝ) (I₂ : Fin m → Fin m → ℝ)
    (hcross : ∀ e f, I₁ (innerLine E e) (outerLine E f) = 0 ∧
      I₁ (outerLine E f) (innerLine E e) = 0)
    (hcov : ∀ e f, I₁ (outerLine E e) (outerLine E f) = I₂ e f)
    (hbound : ∀ σ' ∈ pairings m, ∀ J' ⊆ firstLines σ',
      (∀ f ∈ J', I₂ f (σ' f) ≠ 0) → J'.card + a' ≤ b')
    {σ : Equiv.Perm (Fin n)} (hσ : Function.Involutive σ)
    {J : Finset (Fin n)} (hJ : J ∈ pairSubsets a b σ) (hNZ : ∀ e ∈ J, I₁ e (σ e) ≠ 0) :
    ∃ τ ∈ pairingsOff k ∅, ∃ σ' ∈ pairings m, ∃ J' ∈ pairSubsets a' b' σ',
      σ = joinPairings E τ σ' ∧ J = joinFirstLines E τ J' := by
  obtain ⟨hJs, hJc⟩ := mem_pairSubsets.mp hJ
  let i := innerLine E
  let o := outerLine E
  let U := preimageLines i J
  let V := preimageLines o J
  let τ := restrictPairing i hσ
  let σ' := restrictPairing o hσ
  have hτ : Function.Involutive τ := restrictFun_involutive i hσ
  have hσ' : Function.Involutive σ' := restrictFun_involutive o hσ
  have hBi : ∀ e ∈ U, ∃ f, i f = σ (i e) := by
    intro e he
    rcases eq_innerLine_or_outerLine E (σ (i e)) with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact ⟨f, hf.symm⟩
    · exact (hNZ _ ((mem_preimageLines _ _ _).mp he) (by rw [hf]; exact (hcross e f).1)).elim
  have hOi : ∀ e ∈ V, ∃ f, o f = σ (o e) := by
    intro e he
    rcases eq_innerLine_or_outerLine E (σ (o e)) with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact (hNZ _ ((mem_preimageLines _ _ _).mp he) (by rw [hf]; exact (hcross f e).2)).elim
    · exact ⟨f, hf.symm⟩
  have hUs : U ⊆ firstLines τ := preimageLines_subset hB hσ hJs hBi
  have hVs : V ⊆ firstLines σ' := preimageLines_subset hO hσ hJs hOi
  have hVc : V.card + a' ≤ b' := hbound σ' ((mem_pairings_iff _).mpr hσ') V hVs (by
    intro f hf hzero
    apply hNZ _ ((mem_preimageLines _ _ _).mp hf)
    rwa [← apply_restrictPairing hσ (hOi f hf), hcov])
  have hUc := Finset.card_le_card hUs
  have hTc := two_mul_card_firstLines_le hτ
  have hsum : U.card + V.card = J.card := calc
    _ = (U.map i ∪ V.map o).card := by
      rw [Finset.card_union_of_disjoint (disjoint_innerLine_outerLine E U V), Finset.card_map,
          Finset.card_map]
    _ = J.card := congrArg Finset.card (map_preimageLines E J)
  have hU : U = firstLines τ := Finset.eq_of_subset_of_card_le hUs (by omega)
  have hfull : 2 * (firstLines τ).card = k := by omega
  have hperfect := (two_mul_card_firstLines_eq_iff hτ).mp hfull
  have hBmatch (e : Fin k) : i (τ e) = σ (i e) := by
    apply apply_restrictPairing hσ
    by_contra h
    exact hperfect e (dite_eq_right h)
  have hOmatch (e : Fin m) : o (σ' e) = σ (o e) := by
    apply apply_restrictPairing hσ
    rcases eq_innerLine_or_outerLine E (σ (o e)) with ⟨f, hf⟩ | ⟨f, hf⟩
    · have h := hBmatch f
      rw [← hf, hσ] at h
      exact (innerLine_ne_outerLine E _ _ h).elim
    · exact ⟨f, hf.symm⟩
  refine ⟨τ, (mem_pairingsOff_empty_iff _).mpr ⟨hτ, hperfect⟩, σ', (mem_pairings_iff _).mpr hσ',
    V, mem_pairSubsets.mpr ⟨hVs, by omega⟩, ?_, ?_⟩
  · apply Equiv.ext
    intro e
    rcases eq_innerLine_or_outerLine E e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · simpa only [joinPairings_innerLine] using (hBmatch f).symm
    · simpa only [joinPairings_outerLine] using (hOmatch f).symm
  · calc
      J = U.map i ∪ V.map o := (map_preimageLines E J).symm
      _ = joinFirstLines E τ V := by rw [hU]; rfl

end Pairings

attribute [local simp] innerLine_val
attribute [local simp] outerLine_val
attribute [local simp] innerLine_ne_outerLine
attribute [local simp] outerLine_ne_innerLine
attribute [local simp] innerLine_not_mem_map
attribute [local simp] mem_firstLines
attribute [local simp] joinPairings_innerLine
attribute [local simp] joinPairings_outerLine
attribute [local simp] mem_preimageLines
attribute [local simp] mem_pairSubsets

/-! ### The factors of a word between its lines -/

section Traces

/-- The factors of the points in reverse order; the factors may depend on the number of the point.
-/
def pointsReversed (g : ℕ → Point 4 → List (Factor ℝ)) (p : ℕ) : PhotonWord → List (Factor ℝ)
  | [] => []
  | x :: xs => pointsReversed g (p + 1) xs ++ g p x

/-- The factors of a concatenation, the second part first. -/
theorem pointsReversed_append (g : ℕ → Point 4 → List (Factor ℝ)) (p : ℕ) (L R : PhotonWord) :
    pointsReversed g p (L ++ R) = pointsReversed g (p + L.length) R ++ pointsReversed g p L := by
  induction L generalizing p with
  | nil => simp [pointsReversed]
  | cons x L ih =>
    simp only [List.cons_append, pointsReversed, ih, List.length_cons, List.append_assoc]
    rw [Nat.add_right_comm p 1, Nat.add_assoc]

/-- The list depends only on the factors at the points of the word. -/
theorem pointsReversed_congr {g h : ℕ → Point 4 → List (Factor ℝ)} {p q : ℕ} {W : PhotonWord}
    (hh : ∀ j < W.length, ∀ x ∈ W, g (p + j) x = h (q + j) x) :
    pointsReversed g p W = pointsReversed h q W := by
  induction W generalizing p q with
  | nil => rfl
  | cons x W ih =>
    rw [pointsReversed, pointsReversed, ih, show g p x =
        h q x from by simpa using hh 0 (by simp) x (by simp)]
    intro j hj z hz
    have ha := hh (j + 1) (by simpa using hj) z (List.mem_cons_of_mem x hz)
    simpa only [Nat.add_right_comm p 1 j, Nat.add_assoc, Nat.add_comm 1 j] using ha

/-- The same list as a list over the numbers of the points. -/
theorem pointsReversed_eq_ofFn (g : ℕ → Point 4 → List (Factor ℝ)) (p : ℕ) (W : PhotonWord) :
    pointsReversed g p W = (List.ofFn fun e : Fin W.length =>
        g (p + e.val) (W.get e)).reverse.flatten := by
  induction W generalizing p with
  | nil => simp [pointsReversed]
  | cons x W ih =>
    simp only [pointsReversed, List.length_cons, List.ofFn_succ, List.reverse_cons,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [ih]
    congr 1
    congr 2
    apply congrArg List.ofFn
    funext e
    simp [List.get_eq_getElem, Nat.add_assoc, Nat.add_comm 1 e.val]

/-- The factor of a line: its mean, or the index of its pair, which is named after the first line of
the pair. -/
def lineFactor {n : ℕ} (name : ℕ → ℕ) (M : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) (e : ℕ) :
    Factor ℝ :=
  if h : e < n then
    if σ ⟨e, h⟩ = ⟨e, h⟩ then .prop (M e) else .site (.idx (name (min ⟨e, h⟩ (σ ⟨e, h⟩)).val))
  else .prop 0

/-- The factors of a word with a factor for each line between two points. -/
def lineFactors (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) (p : ℕ) :
    PhotonWord → List (Factor ℝ)
  | [] => []
  | x :: xs => lineFactors a f (p + 1) xs ++ (if xs = [] then [] else [f p]) ++ a x

/-- Each point brings the factor of the line after it, if there is one. -/
theorem lineFactors_eq_pointsReversed (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) (p : ℕ)
    (W : PhotonWord) :
    lineFactors a f p W = pointsReversed (fun e x => (if e < p + lineCount W then [f e] else []) ++
        a x) p W := by
  induction W generalizing p with
  | nil => rfl
  | cons x W ih =>
    cases W with
    | nil => simp [lineFactors, pointsReversed, lineCount]
    | cons y W =>
      have he : p + lineCount (x :: y :: W) = (p + 1) + lineCount (y :: W) := by
        simp only [lineCount, List.length_cons]
        omega
      have hl : p < p + lineCount (x :: y :: W) := by simp [lineCount]
      rw [lineFactors, pointsReversed, ite_eq_right (List.cons_ne_nil _ _), ite_eq_left hl,
        List.append_assoc, ih, he]

/-- The factors of a word as a list over the numbers of the points. -/
theorem lineFactors_eq_ofFn (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) (W : PhotonWord) :
    lineFactors a f 0 W =
      (List.ofFn fun e : Fin W.length => (if e.val < lineCount W then [f e.val] else []) ++
          a (W.get e)).reverse.flatten := by
  rw [lineFactors_eq_pointsReversed, pointsReversed_eq_ofFn]
  simp only [Nat.zero_add]

/-- The factors of a word with given means are of this form. -/
theorem wordFactorsWithMeans_eq_lineFactors (W : PhotonWord) (pr ki : Letter ℝ) (M : ℕ → ℝ)
    (σ : Equiv.Perm (Fin (lineCount W))) :
    wordFactorsWithMeans W pr ki M σ = lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + e)
        M σ) 0 W := by
  rw [lineFactors_eq_ofFn, wordFactorsWithMeans]
  congr 2
  apply congrArg List.ofFn
  funext e
  by_cases h : e.val < lineCount W <;> simp [h, lineFactor]

/-- The factors of the points before a given point, each with the line after it. -/
abbrev factorsBefore (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) :=
  pointsReversed (fun e x => f e :: a x)

/-- The factors of the points after a given point, each with the line before it. -/
abbrev factorsAfter (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) :=
  pointsReversed (fun e x => a x ++ [f e])

/-- The factors of a word around one of its points. -/
theorem lineFactors_split (a : Point 4 → List (Factor ℝ)) (f : ℕ → Factor ℝ) (p : ℕ)
    (L R : PhotonWord) (x : Point 4) :
    lineFactors a f p (L ++ x :: R) = factorsAfter a f (p + L.length) R ++ a x ++ factorsBefore a f
        p L := by
  have hR (R : PhotonWord) (p : ℕ) :
      lineFactors a f (p + 1) R ++ (if R = [] then [] else [f p]) =
        factorsAfter a f p R := by
    induction R generalizing p with
    | nil => rfl
    | cons y R ih =>
      simpa only [lineFactors, pointsReversed, List.cons_ne_nil, ite_false, List.append_assoc] using
        congrArg (fun T : List (Factor ℝ) => T ++ (a y ++ [f p])) (ih (p + 1))
  induction L generalizing p with
  | nil =>
      simpa [lineFactors, pointsReversed, List.append_assoc] using
          congrArg (fun l : List (Factor ℝ) => l ++ a x) (hR R p)
  | cons y L ih =>
    simp only [List.cons_append, lineFactors, ih, List.length_cons, pointsReversed]
    rw [Nat.add_right_comm p 1, Nat.add_assoc]
    simp [List.append_assoc]

/-- The factor of a line does not change under an embedding that preserves the order. -/
theorem lineFactor_of_strictMono {m n : ℕ} (ι : Fin m ↪ Fin n) (hi : StrictMono ι)
    (name name' : ℕ → ℕ) (M M' : ℕ → ℝ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (hσ : ∀ e, σ (ι e) = ι (τ e)) (hm : ∀ e, τ e = e → M (ι e) = M' e)
    (hn : ∀ e : Fin m, name (ι e) = name' e) (e : Fin m) :
    lineFactor name M σ (ι e) = lineFactor name' M' τ e := by
  simp only [lineFactor, dite_eq_left (ι e).isLt, dite_eq_left e.isLt]
  change (if σ (ι e) = ι e then Factor.prop (M (ι e))
      else Factor.site (.idx (name (min (ι e) (σ (ι e))).val))) =
    (if τ e = e then Factor.prop (M' e) else Factor.site (.idx (name' (min e (τ e)).val)))
  simp only [hσ, ι.injective.eq_iff, ← hi.monotone.map_min]
  by_cases he : τ e = e
  · simp [he, hm e he]
  · simp [he, hn]

/-- A renaming of the indices of the pairs. The first six indices do not change. -/
def renameIndex (g : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q < 6 then q else 6 + g (q - 6)

/-- The renaming of the indices is injective. -/
theorem renameIndex_injective {g : ℕ → ℕ} (hg : Function.Injective g) :
    Function.Injective (renameIndex g) := by
  intro a b hab
  unfold renameIndex at hab
  split at hab <;> split at hab
  · exact hab
  · omega
  · omega
  · have hh : g (a - 6) = g (b - 6) := by omega
    have := hg hh
    omega

/-- An index occurs if and only if it is the letter of one of the factors. -/
theorem countF_pos_iff_mem {q : ℕ} {W : List (Factor ℝ)} :
    0 < countF q W ↔ Factor.site (.idx q) ∈ W := by
  induction W with
  | nil => simp
  | cons a W ih =>
    rcases a with (a | r) | v
    · simpa using ih
    · rw [countF_idx, List.mem_cons]
      by_cases hr : r = q
      · subst r; simp
      · simpa [hr, Ne.symm hr] using ih
    · simpa using ih

/-- The renaming does not change the letters that are not indices of pairs. -/
theorem sub_renameIndex (g : ℕ → ℕ) (a : Letter ℝ)
    (ha : ∀ q ≥ 6, a ≠ .idx q) : a.sub (rename (renameIndex g)) = a := by
  cases a with
  | vec a => rfl
  | idx q =>
    have hq : q < 6 := by by_contra h; exact ha q (by omega) rfl
    simp [Letter.sub, rename, renameIndex, hq]

/-- The trace does not depend on the names of the indices of the pairs. -/
theorem wordTrace_renameIndex {n : ℕ} (d : ℝ) (g : ℕ → ℕ) (hg : g.Injective) (F : List (Factor ℝ))
    (W : PhotonWord) (pr ki : Letter ℝ) (M : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (hF : ∀ q ≥ 6, countF q F = 0 ∧ pr ≠ .idx q ∧ ki ≠ .idx q) :
    wordTrace d traceForm 1 (F ++ lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + g e) M
        σ) 0 W) =
      wordTrace d traceForm 1 (F ++ lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + e) M
          σ) 0 W) := by
  let sub := Factor.sub (rename (renameIndex g)) (V := ℝ)
  have hfix (a : Letter ℝ) (ha : ∀ q ≥ 6, a ≠ .idx q) :
      sub (.site a) = .site a := congrArg Factor.site (sub_renameIndex g a ha)
  have hFmap : F.map sub = F := by
    have he : ∀ a ∈ F, sub a = id a := by
      intro a ha
      cases a with
      | prop v => rfl
      | site a =>
        apply hfix
        intro q hq he
        subst a
        have := countF_pos_iff_mem.mpr ha
        rw [(hF q hq).1] at this
        omega
    simpa only [List.map_id] using List.map_congr_left he
  have hsite (x : Point 4) : (pointFactors pr ki x).map sub = pointFactors pr ki x := by
    cases x with
    | unit => rfl
    | transfer => simp [pointFactors, hfix ki (fun q hq => (hF q hq).2.2)]
    | external => simp [pointFactors, hfix pr (fun q hq => (hF q hq).2.1)]
    | photon i =>
      simp only [pointFactors, List.map_cons, List.map_nil]
      rw [hfix]
      intro q hq he
      have he' := Letter.idx.inj he
      have hi := i.isLt
      change i.val < 4 at hi
      omega
  have hline (e : ℕ) :
      sub (lineFactor (fun j => 6 + j) M σ e) = lineFactor (fun j => 6 + g j) M σ e := by
    unfold lineFactor
    split
    · split
      · rfl
      · simp [sub, Factor.sub, Letter.sub, rename, renameIndex]
    · rfl
  have hw (W : PhotonWord) (p : ℕ) :
      (lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + e) M σ) p W).map sub =
        lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + g e) M σ) p W := by
    induction W generalizing p with
    | nil => rfl
    | cons x xs ih =>
      simp only [lineFactors, List.map_append, ih, hsite]
      split <;> simp [hline]
  have he := wordTrace_rename d 1 traceForm (renameIndex_injective hg)
    (F ++ lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + e) M σ) 0 W)
  rw [List.map_append] at he
  change wordTrace d traceForm 1 (F.map sub ++
    (lineFactors (pointFactors pr ki) (lineFactor (fun e => 6 + e) M σ) 0 W).map sub) = _ at he
  rwa [hFmap, hw] at he

end Traces

end BlockPoint

end

end QED.FourLoop.GroupV.Word

end
