/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.HardLimit.GaussianLimit
import QED.FourLoop.GroupV.WordMomenta
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Gaussian data of a word with one hard block

`gaussian_of_block` compares a word `v` with the word `v'` in which one hard block `B` is replaced
by its only loose point, or by a unit point if there is none. The Gaussian data of `v` are those of
`v'` and those of the block itself, with its loose points replaced by unit points (`unitBlock`):

* lines, photons and the other blocks are the same, and `v'` is again closed and covered;
* the determinant is a product, and the exponent is that of `v'`;
* the pairings inside the block are those of `unitBlock`, those outside are the pairings of `v'`,
  and `innerPairing` between the two parts is zero;
* if there is no loose point, the means and the outer pairings of a line in the block are a number
  times those of a line next to the new point.

The first part of the file reads the blocks from the word (`BlockCuts`), the second part compares
the lines (`Contraction`), the third part splits the matrix (`MatrixSplit`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Filter Topology Set
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace (Letter Factor wordTrace countF PairedF)
open QED.FourLoop.ProperTime (dimBand pairings)
open scoped Classical
open scoped BigOperators

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- A hard photon is open at the end of a prefix exactly when one end has been read. -/
private abbrev OpenHard (S : Finset Photon) (a : PhotonWord) : Prop :=
  ∃ i ∈ S, a.count (.photon i) = 1

/-- One step of the scanner with the prefix and current block stored separately. -/
private theorem blocksFrom_cons (S : Finset Photon) (a cur : PhotonWord) (x : Point 4)
    (xs : PhotonWord) :
    blocksFrom S (a ++ cur) cur (x :: xs) =
      if OpenHard S (a ++ (cur ++ [x])) then blocksFrom S (a ++ (cur ++ [x])) (cur ++ [x]) xs
      else (cur ++ [x]) :: blocksFrom S (a ++ (cur ++ [x])) [] xs := by
  by_cases h : OpenHard S (a ++ (cur ++ [x]))
  · simp only [blocksFrom, List.append_assoc, ite_eq_left h]
  · simp only [blocksFrom, List.append_assoc, ite_eq_right h]

/-- The blocks are nonempty, with an open hard photon at every interior cut and none at their right
boundaries. The index is the prefix before the blocks. -/
private inductive BlockCuts (S : Finset Photon) : PhotonWord → List PhotonWord → Prop
  | nil (a : PhotonWord) : BlockCuts S a []
  | cons {a B : PhotonWord} {bs : List PhotonWord} :
      B ≠ [] →
      (∀ n, 0 < n → n < B.length → OpenHard S (a ++ B.take n)) →
      ¬ OpenHard S (a ++ B) →
      BlockCuts S (a ++ B) bs →
      BlockCuts S a (B :: bs)

/-- Reading a word ending with no open hard photon yields valid cuts and preserves the word. -/
private theorem blocksFrom_spec (S : Finset Photon) (a cur rest : PhotonWord)
    (hcur : ∀ n, 0 < n → n ≤ cur.length → OpenHard S (a ++ cur.take n))
    (hend : ¬ OpenHard S (a ++ cur ++ rest)) :
    let bs := blocksFrom S (a ++ cur) cur rest
    bs.flatten = cur ++ rest ∧ BlockCuts S a bs := by
  induction rest generalizing a cur with
  | nil =>
      have hnil : cur = [] := by
        by_contra h
        have hn : 0 < cur.length := List.length_pos_iff.mpr h
        exact hend (by simpa using hcur cur.length hn le_rfl)
      simp [hnil, blocksFrom, BlockCuts.nil]
  | cons x xs ih =>
      have hp : ∀ n, 0 < n → n < (cur ++ [x]).length →
          OpenHard S (a ++ (cur ++ [x]).take n) := by
        intro n hn hn'
        have hle : n ≤ cur.length := by simpa using hn'
        simpa only [List.take_append_of_le_length hle] using hcur n hn hle
      have hEnd' : ¬ OpenHard S (a ++ (cur ++ [x]) ++ xs) := by
        simpa [List.append_assoc] using hend
      change (blocksFrom S (a ++ cur) cur (x :: xs)).flatten = cur ++ x :: xs ∧
        BlockCuts S a (blocksFrom S (a ++ cur) cur (x :: xs))
      rw [blocksFrom_cons]
      by_cases hx : OpenHard S (a ++ (cur ++ [x]))
      · have hc : ∀ n, 0 < n → n ≤ (cur ++ [x]).length →
            OpenHard S (a ++ (cur ++ [x]).take n) := by
          intro n hn hle
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact hp n hn hlt
          · rwa [List.take_length]
        simpa only [ite_eq_left hx, List.append_assoc, List.singleton_append] using
          ih a (cur ++ [x]) hc hEnd'
      · have he : ¬ OpenHard S ((a ++ (cur ++ [x])) ++ [] ++ xs) := by
          simpa using hEnd'
        obtain ⟨hf, hs⟩ := ih (a ++ (cur ++ [x])) [] (by intro n hn hle; simp at hle; omega) he
        simp only [List.append_nil, List.nil_append] at hf hs
        have hh : cur ++ [x] ≠ [] := by simp
        constructor
        · simp only [ite_eq_right hx, List.flatten_cons, hf, List.append_assoc,
              List.singleton_append]
        · simpa only [ite_eq_right hx] using BlockCuts.cons hh hp hx hs

/-- An entire covered word ends with each hard photon closed. -/
private theorem hardBlocks_spec {S : Finset Photon} {v : PhotonWord} (hv : IsClosedCovered v) :
    (hardBlocks S v).flatten = v ∧ BlockCuts S [] (hardBlocks S v) := by
  have hc : ¬ OpenHard S v := by
    rintro ⟨i, _, hi⟩
    rcases hv.2.1 i with h | h <;> omega
  simpa [hardBlocks] using
    blocksFrom_spec S [] [] v (by intro n hn hle; simp at hle; omega) (by simpa using hc)

/-- Reading the next block of a valid cut list produces that block and restarts the scan. -/
private theorem blocksFrom_first (S : Finset Photon) (a cur B tail : PhotonWord) (hB : B ≠ [])
    (hinside : ∀ n, 0 < n → n < B.length → OpenHard S (a ++ cur ++ B.take n))
    (hend : ¬ OpenHard S (a ++ cur ++ B)) :
    blocksFrom S (a ++ cur) cur (B ++ tail) =
      (cur ++ B) :: blocksFrom S (a ++ cur ++ B) [] tail := by
  induction B generalizing cur with
  | nil => exact (hB rfl).elim
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [List.cons_append, List.nil_append, blocksFrom_cons,
              List.append_assoc] at hend ⊢
          rw [ite_eq_right hend]
      | cons z zs =>
          have hx : OpenHard S (a ++ cur ++ [x]) := by
            simpa using hinside 1 (by decide) (by simp)
          have hh : ∀ n, 0 < n → n < (z :: zs).length →
              OpenHard S (a ++ (cur ++ [x]) ++ (z :: zs).take n) := by
            intro n hn hn'
            simpa [List.take_succ_cons, List.append_assoc] using
              hinside (n + 1) (by omega) (by simpa using hn')
          have he : ¬ OpenHard S (a ++ (cur ++ [x]) ++ z :: zs) := by
            simpa [List.append_assoc] using hend
          rw [List.cons_append, blocksFrom_cons, ite_eq_left
              (by simpa only [List.append_assoc] using hx)]
          simpa only [List.append_assoc, List.singleton_append, List.cons_append,
              List.nil_append] using
            (ih (cur ++ [x]) (by simp) hh he)

/-- The boundary conditions determine the output of the scanner. -/
private theorem BlockCuts.scan {S : Finset Photon} {a : PhotonWord} {bs : List PhotonWord}
    (h : BlockCuts S a bs) : blocksFrom S a [] bs.flatten = bs := by
  induction h with
  | nil a => simp [blocksFrom]
  | @cons a B bs hB hi he hs ih =>
      simp only [List.flatten_cons]
      have hfirst := blocksFrom_first S a [] B bs.flatten hB (by simpa using hi) (by simpa using he)
      simpa [ih] using hfirst

/-- A cut list can be split at any boundary, with the prefix advanced by the first part. -/
private theorem blockCuts_append {S : Finset Photon} {a : PhotonWord} {l r : List PhotonWord} :
    BlockCuts S a (l ++ r) ↔ BlockCuts S a l ∧ BlockCuts S (a ++ l.flatten) r := by
  induction l generalizing a with
  | nil => simp [BlockCuts.nil]
  | cons B bs ih =>
      constructor
      · intro h
        cases h with
        | cons hB hi he hs =>
            obtain ⟨hl, hr⟩ := ih.mp hs
            exact ⟨.cons hB hi he hl, by simpa [List.append_assoc] using hr⟩
      · rintro ⟨h, hr⟩
        cases h with
        | cons hB hi he hs =>
            exact .cons hB hi he (ih.mpr ⟨hs, by simpa [List.append_assoc] using hr⟩)

/-- The last boundary of a list of cuts is closed. -/
private theorem BlockCuts.closed {S : Finset Photon} {a : PhotonWord} {l : List PhotonWord}
    (h : BlockCuts S a l) (ha : ¬ OpenHard S a) : ¬ OpenHard S (a ++ l.flatten) := by
  induction h with
  | nil => simpa using ha
  | cons _ _ he _ ih => simpa [List.append_assoc] using ih he

/-- Keeping the open-photon predicate on every prefix keeps all cuts. -/
private theorem BlockCuts.congr {S T : Finset Photon} {a a' : PhotonWord} {l : List PhotonWord}
    (h : BlockCuts S a l)
    (he : ∀ w : PhotonWord, w <+: l.flatten → (OpenHard S (a ++ w) ↔ OpenHard T (a' ++ w))) :
    BlockCuts T a' l := by
  induction h generalizing a' with
  | nil => exact .nil _
  | @cons a B bs hB hi hc hs ih =>
      refine .cons hB (fun n hn hlt => (he _ ((List.take_prefix n B).trans
        (List.prefix_append B bs.flatten))).mp (hi n hn hlt)) ?_ (ih ?_)
      · exact fun h' => hc ((he _ (List.prefix_append B bs.flatten)).mpr h')
      · intro w hw
        simpa [List.append_assoc] using he (B ++ w) ((List.prefix_append_right_inj B).mpr hw)

/-- Membership in the photon set is equivalent to a positive end count. -/
private theorem mem_photonsOf {v : PhotonWord} {i : Photon} :
    i ∈ photonsOf v ↔ 0 < v.count (.photon i) := by
  simp [photonsOf, List.count_pos_iff]

/-- Being hard for an endpoint depends only on its photon name. -/
private theorem isHardPoint_photon (S : Finset Photon) (i : Photon) :
    IsHardPoint S (.photon i) ↔ i ∈ S := by
  simp [IsHardPoint]

/-- Photon endpoints surviving the loose-point filter have the original count. -/
private theorem count_loosePoints (S : Finset Photon) (v : PhotonWord) {i : Photon} (hi : i ∉ S) :
    (loosePoints S v).count (.photon i) = v.count (.photon i) := by
  simpa [loosePoints, isHardPoint_photon] using
    (List.count_filter (l := v) (p := fun x => decide (¬ IsHardPoint S x))
      (a := Point.photon i) (by simpa [isHardPoint_photon] using hi))

/-- Replacing points by units preserves the counts of hard photons and removes all others. -/
private theorem count_unitBlock (S : Finset Photon) (v : PhotonWord) (i : Photon) :
    (unitBlock S v).count (.photon i) = if i ∈ S then v.count (.photon i) else 0 := by
  induction v with
  | nil => simp [unitBlock]
  | cons x xs ih =>
      by_cases hi : i ∈ S
      · have hx : (if IsHardPoint S x then x else Point.unit) = .photon i ↔ x = .photon i := by
          by_cases h : IsHardPoint S x
          · simp [h]
          · have hne : x ≠ .photon i := fun he => h (he ▸ (isHardPoint_photon S i).mpr hi)
            simp [h, hne]
        simp only [unitBlock, List.map_cons, List.count_cons, beq_iff_eq] at ih ⊢
        rw [ih, ite_eq_left hi, ite_eq_left hi]
        simp [hx]
      · have hx : (if IsHardPoint S x then x else Point.unit) ≠ .photon i := by
          by_cases h : IsHardPoint S x
          · intro he
            have hx : x = .photon i := by simpa [h] using he
            exact hi ((isHardPoint_photon S i).mp (hx ▸ h))
          · simp [h]
        simp only [unitBlock, List.map_cons, List.count_cons, beq_iff_eq] at ih ⊢
        simp [hi, hx, ih]

/-- The hard photon set of the selected block carries all its endpoints in the block. -/
private theorem block_counts {S : Finset Photon} {P B Q : PhotonWord}
    (hv : IsClosedCovered (P ++ B ++ Q)) (hP : ¬ OpenHard S P) (hB : ¬ OpenHard S (P ++ B))
    {i : Photon} (hi : i ∈ S ∩ photonsOf B) :
    P.count (.photon i) = 0 ∧ B.count (.photon i) = 2 ∧ Q.count (.photon i) = 0 := by
  obtain ⟨hiS, hiB⟩ := Finset.mem_inter.mp hi
  have hpos := mem_photonsOf.mp hiB
  have h1 : P.count (.photon i) ≠ 1 := fun h => hP ⟨i, hiS, h⟩
  have h2 : P.count (.photon i) + B.count (.photon i) ≠ 1 :=
    fun h => hB ⟨i, hiS, by simpa [List.count_append] using h⟩
  rcases hv.2.1 i with h | h <;> simp only [List.count_append] at h <;> omega

/-- The replacement point is slow and preserves every photon count outside the hard block. -/
private theorem replacement_counts {S : Finset Photon} {B : PhotonWord} {y : Point 4}
    (hy : loosePoints S B = [y] ∨ (loosePoints S B = [] ∧ y = .unit)) :
    ¬ IsHardPoint S y ∧ ∀ i ∉ S ∩ photonsOf B, B.count (.photon i) =
        ([y] : PhotonWord).count (.photon i) := by
  have hsoft : ¬ IsHardPoint S y := by
    rcases hy with h | ⟨_, rfl⟩
    · have hm : y ∈ loosePoints S B := by simp [h]
      exact (List.mem_filter.mp hm).2 |> of_decide_eq_true
    · simp [IsHardPoint]
  refine ⟨hsoft, fun i hi => ?_⟩
  by_cases hiS : i ∈ S
  · have hn : i ∉ photonsOf B := fun h => hi (Finset.mem_inter.mpr ⟨hiS, h⟩)
    have hne : y ≠ .photon i := fun h => hsoft (h.symm ▸ (isHardPoint_photon S i).mpr hiS)
    have hz : B.count (.photon i) = 0 := Nat.eq_zero_of_not_pos (fun h => hn (mem_photonsOf.mpr h))
    simp [hz, List.count_cons_of_ne hne]
  · rw [← count_loosePoints S B hiS]
    rcases hy with h | ⟨h, rfl⟩ <;> simp [h]

/-- The unit block and the hard core have exactly the selected hard photon set. -/
private theorem photonsOf_unitBlock_hardCore (S : Finset Photon) (B : PhotonWord) :
    photonsOf (unitBlock S B) = S ∩ photonsOf B ∧ photonsOf (hardCore S B) = S ∩ photonsOf B := by
  constructor
  · ext i
    by_cases hi : i ∈ S <;> simp [mem_photonsOf, count_unitBlock, hi]
  · ext i
    simp [photonsOf, hardCore, isHardPoint_photon, and_comm]

/-- Information about one block and its replacement, before introducing lengths and times. -/
private structure Contraction (S : Finset Photon) (P B Q : PhotonWord) (y : Point 4) : Prop where
  good : IsClosedCovered (P ++ B ++ Q)
  long : 1 < B.length
  before : ¬ OpenHard S P
  after : ¬ OpenHard S (P ++ B)
  inside : ∀ n, 0 < n → n < B.length → OpenHard S (P ++ B.take n)
  soft : ¬ IsHardPoint S y
  replace : ∀ i ∉ S ∩ photonsOf B, B.count (.photon i) = ([y] : PhotonWord).count (.photon i)

/-- A block from the scan satisfies the contraction conditions. -/
private theorem contraction_of_cuts {S : Finset Photon} {bp bq : List PhotonWord} {B : PhotonWord}
    {y : Point 4} (hc : BlockCuts S [] (bp ++ B :: bq))
    (hv : IsClosedCovered (bp.flatten ++ B ++ bq.flatten)) (hB : B.length ≠ 1)
    (hy : loosePoints S B = [y] ∨ (loosePoints S B = [] ∧ y = .unit)) :
    Contraction S bp.flatten B bq.flatten y ∧
      BlockCuts S [] bp ∧ BlockCuts S (bp.flatten ++ B) bq := by
  obtain ⟨hl, hb⟩ := blockCuts_append.mp hc
  simp only [List.nil_append] at hb
  cases hb with
  | cons hn hi he hr =>
      have hlen := List.length_pos_iff.mpr hn
      have hb : ¬ OpenHard S bp.flatten := by
        simpa only [List.nil_append] using hl.closed (by simp [OpenHard])
      obtain ⟨hy, hcount⟩ := replacement_counts hy
      exact ⟨⟨hv, by omega, hb, he, hi, hy, hcount⟩, hl, hr⟩

/-- Photon end counts are monotone on prefixes. -/
private theorem prefix_count_le {a v : PhotonWord} (h : a <+: v) (i : Photon) :
    a.count (.photon i) ≤ v.count (.photon i) := by
  obtain ⟨tail, rfl⟩ := h
  simp

section Geometry

variable {S : Finset Photon} {P B Q : PhotonWord} {y : Point 4}

local notation "H" => (S ∩ photonsOf B)
local notation "S₁" => (S \ photonsOf B)
local notation "v₀" => (P ++ B ++ Q)
local notation "v₁" => (P ++ [y] ++ Q)
local notation "p₀" => P.length
local notation "k₀" => lineCount B

/-- The length of the contracted word is that of its two exterior parts. -/
private theorem lineCount_short : lineCount v₁ = p₀ + Q.length := by
  simp only [lineCount, List.length_append, List.length_singleton]
  omega

/-- Contraction removes exactly the interior lines. -/
private theorem Contraction.lineCount_eq (D : Contraction S P B Q y) :
    lineCount v₀ = k₀ + lineCount v₁ := by
  have hB := D.long
  rw [lineCount_short]
  simp only [lineCount, List.length_append]
  omega

/-- The lifted index of an exterior line is an original line. -/
private theorem Contraction.lineAfterInsert_lt (D : Contraction S P B Q y) {f : ℕ}
    (hf : f < lineCount v₁) :
    lineAfterInsert p₀ k₀ f < lineCount v₀ := by
  rw [D.lineCount_eq]
  unfold lineAfterInsert
  split <;> omega

/-- The prefix at an interior line includes the left part and a prefix of the block. -/
private theorem take_inside {e : ℕ} (he : e < k₀) :
    (v₀).take (p₀ + e + 1) = P ++ B.take (e + 1) := by
  have hB : e + 1 ≤ B.length := by unfold lineCount at he; omega
  rw [List.append_assoc, Nat.add_assoc, List.take_length_add_append,
    List.take_append_of_le_length hB]

/-- The interior lines are all hard. -/
private theorem Contraction.hard_inside (D : Contraction S P B Q y) {e : ℕ} (he : e < k₀) :
    IsHardLine S v₀ (p₀ + e) := by
  have hB : e + 1 < B.length := by unfold lineCount at he; omega
  obtain ⟨i, hi, hc⟩ := D.inside (e + 1) (by omega) hB
  exact ⟨i, by simp only [Finset.mem_inter, photonsOver, Finset.mem_filter, Finset.mem_univ,
    take_inside he, hc, hi, and_self]⟩

/-- Before the contracted block, the prefixes of the two words coincide. -/
private theorem take_exterior_left {f : ℕ} (hf : f < p₀) :
    (v₀).take (lineAfterInsert p₀ k₀ f + 1) = P.take (f + 1) ∧
    (v₁).take (f + 1) = P.take (f + 1) := by
  have hle : f + 1 ≤ p₀ := by omega
  simp only [lineAfterInsert, ite_eq_left hf, List.append_assoc, List.take_append_of_le_length hle,
      and_self]

/-- After the contracted block, both prefixes contain the same initial part of the suffix. -/
private theorem take_exterior_right {f : ℕ} (hf : p₀ ≤ f) (hB : 0 < B.length) :
    (v₀).take (lineAfterInsert p₀ k₀ f + 1) = P ++ B ++ Q.take (f - p₀) ∧
    (v₁).take (f + 1) = P ++ [y] ++ Q.take (f - p₀) := by
  have hl : lineAfterInsert p₀ k₀ f + 1 = (P ++ B).length + (f - p₀) := by
    simp only [lineAfterInsert, ite_eq_right (Nat.not_lt_of_ge hf), lineCount, List.length_append]
    omega
  have hr : f + 1 = (P ++ [y]).length + (f - p₀) := by
    simp only [List.length_append, List.length_singleton]
    omega
  constructor
  · rw [hl, List.take_length_add_append]
  · rw [hr, List.take_length_add_append]

/-- No photon of the hard block remains in the shorter word. -/
private theorem Contraction.short_count_zero (D : Contraction S P B Q y) {i : Photon}
    (hi : i ∈ H) : (v₁).count (.photon i) = 0 := by
  obtain ⟨hp, _, hq⟩ := block_counts D.good D.before D.after hi
  have hne : y ≠ Point.photon i := fun h =>
    D.soft (h.symm ▸ (isHardPoint_photon S i).mpr (Finset.mem_inter.mp hi).1)
  simp [hp, hq, List.count_cons_of_ne hne]

/-- The two words have the same total counts outside the removed hard photons. -/
private theorem Contraction.count_short (D : Contraction S P B Q y) {i : Photon} (hi : i ∉ H) :
    (v₀).count (.photon i) = (v₁).count (.photon i) := by
  simp only [List.count_append]
  rw [D.replace i hi]

/-- A photon of the removed block is never open at an exterior line of the original word. -/
private theorem Contraction.photonsOver_exterior_hard (D : Contraction S P B Q y) (f : ℕ)
    {i : Photon} (hi : i ∈ H) : i ∉ photonsOver v₀ (lineAfterInsert p₀ k₀ f) := by
  obtain ⟨hp, hB, _⟩ := block_counts D.good D.before D.after hi
  simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hf : f < p₀
  · rw [(take_exterior_left (y := y) hf).1]
    have hle := prefix_count_le (List.take_prefix (f + 1) P) i
    omega
  · rw [(take_exterior_right (y := y) (Nat.le_of_not_gt hf)
      (lt_trans Nat.zero_lt_one D.long)).1]
    simp only [List.count_append, hp, hB, Nat.zero_add]
    omega

/-- Every exterior line has the same covering photon set after contraction. -/
private theorem Contraction.photonsOver_exterior (D : Contraction S P B Q y) (f : ℕ) :
    photonsOver v₀ (lineAfterInsert p₀ k₀ f) = photonsOver v₁ f := by
  ext i
  by_cases hi : i ∈ H
  · have hz := D.short_count_zero hi
    have hle := prefix_count_le (List.take_prefix (f + 1) v₁) i
    have hr : i ∉ photonsOver v₁ f := by
      simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact iff_of_false (D.photonsOver_exterior_hard f hi) hr
  · have he : ((v₀).take (lineAfterInsert p₀ k₀ f + 1)).count (.photon i) =
        ((v₁).take (f + 1)).count (.photon i) := by
      by_cases hf : f < p₀
      · obtain ⟨hl, hr⟩ := take_exterior_left (B := B) (Q := Q) (y := y) hf
        rw [hl, hr]
      · obtain ⟨hl, hr⟩ := take_exterior_right (Q := Q) (y := y) (Nat.le_of_not_gt hf)
          (B := B) (lt_trans Nat.zero_lt_one D.long)
        rw [hl, hr]
        simp only [List.count_append, D.replace i hi]
    simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, he]

/-- At an exterior line, the hard-line test survives contraction. -/
private theorem Contraction.hard_exterior (D : Contraction S P B Q y) (f : ℕ) :
    IsHardLine S v₀ (lineAfterInsert p₀ k₀ f) ↔ IsHardLine S₁ v₁ f := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hiC, hiS⟩ := Finset.mem_inter.mp hi
    have hn : i ∉ photonsOf B := fun h => D.photonsOver_exterior_hard f (Finset.mem_inter.mpr ⟨hiS,
        h⟩) hiC
    exact ⟨i, Finset.mem_inter.mpr ⟨D.photonsOver_exterior f ▸ hiC, Finset.mem_sdiff.mpr ⟨hiS, hn⟩⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hiC, hiS⟩ := Finset.mem_inter.mp hi
    exact ⟨i, Finset.mem_inter.mpr ⟨(D.photonsOver_exterior f).symm ▸ hiC,
        (Finset.mem_sdiff.mp hiS).1⟩⟩

/-- The new word is nonempty, still has paired photon ends, and all its lines are covered. -/
private theorem Contraction.closedCovered_short (D : Contraction S P B Q y) :
    IsClosedCovered v₁ := by
  refine ⟨by simp, ?_, fun f hf => ?_⟩
  · intro i
    by_cases hi : i ∈ H
    · exact Or.inl (D.short_count_zero hi)
    · rw [← D.count_short hi]
      exact D.good.2.1 i
  · rw [← D.photonsOver_exterior f]
    exact D.good.2.2 _ (D.lineAfterInsert_lt hf)

/-- Removing the hard photons does not change the open-photon test on the left. -/
private theorem Contraction.open_left (D : Contraction S P B Q y) {w : PhotonWord} (hw : w <+: P) :
    OpenHard S w ↔ OpenHard S₁ w := by
  constructor
  · rintro ⟨i, hi, hc⟩
    have hn : i ∉ photonsOf B := by
      intro h
      have hp := (block_counts D.good D.before D.after (Finset.mem_inter.mpr ⟨hi, h⟩)).1
      have hle := prefix_count_le hw i
      omega
    exact ⟨i, Finset.mem_sdiff.mpr ⟨hi, hn⟩, hc⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, (Finset.mem_sdiff.mp hi).1, hc⟩

/-- On the right, the removed photons were already closed and the other hard counts agree. -/
private theorem Contraction.open_right (D : Contraction S P B Q y) (w : PhotonWord) :
    OpenHard S (P ++ B ++ w) ↔ OpenHard S₁ (P ++ [y] ++ w) := by
  have hr : ∀ i ∈ S₁, (P ++ B ++ w).count (.photon i) = (P ++ [y] ++ w).count (.photon i) := by
    intro i hi
    have hn : i ∉ H := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h).2
    simp only [List.count_append, D.replace i hn]
  constructor
  · rintro ⟨i, hi, hc⟩
    have hn : i ∉ photonsOf B := by
      intro h
      obtain ⟨hp, hb, _⟩ := block_counts D.good D.before D.after (Finset.mem_inter.mpr ⟨hi, h⟩)
      simp only [List.count_append, hp, hb, Nat.zero_add] at hc
      omega
    have hi' := Finset.mem_sdiff.mpr ⟨hi, hn⟩
    exact ⟨i, hi', (hr i hi').symm.trans hc⟩
  · rintro ⟨i, hi, hc⟩
    exact ⟨i, (Finset.mem_sdiff.mp hi).1, (hr i hi).trans hc⟩

/-- The scan retains every other block and puts the replacement point in a singleton block. -/
private theorem Contraction.blocks_short {bp bq : List PhotonWord}
    (D : Contraction S bp.flatten B bq.flatten y) (hl : BlockCuts S [] bp)
    (hr : BlockCuts S (bp.flatten ++ B) bq) :
    hardBlocks S₁ (bp.flatten ++ [y] ++ bq.flatten) = bp ++ [y] :: bq := by
  have hl' : BlockCuts S₁ [] bp :=
    hl.congr (fun _ hw => by simpa only [List.nil_append] using D.open_left hw)
  have hr' : BlockCuts S₁ (bp.flatten ++ [y]) bq := hr.congr (fun w _ => D.open_right w)
  have hc : ¬ OpenHard S₁ (bp.flatten ++ [y]) := by
    have he := D.open_right []
    simp only [List.append_nil] at he
    exact fun h => D.after (he.mpr h)
  have hs : BlockCuts S₁ bp.flatten ([y] :: bq) :=
    .cons (by simp) (by intro n hn hlt; simp at hlt; omega) hc hr'
  have hf : BlockCuts S₁ [] (bp ++ [y] :: bq) :=
    blockCuts_append.mpr ⟨hl', by simpa only [List.nil_append] using hs⟩
  simpa only [hardBlocks, List.flatten_append, List.flatten_cons, List.append_assoc] using hf.scan

/-- The photon sets of the unit block and the contracted word partition the original set. -/
private theorem Contraction.photonsOf_partition (D : Contraction S P B Q y) :
    photonsOf v₀ = H ∪ photonsOf v₁ ∧ Disjoint H (photonsOf v₁) := by
  constructor
  · ext i
    by_cases hi : i ∈ H
    · have hb : 0 < B.count (.photon i) := mem_photonsOf.mp (Finset.mem_inter.mp hi).2
      have hv : i ∈ photonsOf v₀ := mem_photonsOf.mpr (by simp only [List.count_append]; omega)
      simp only [Finset.mem_union, hi, hv, true_or]
    · simp only [Finset.mem_union, hi, false_or, mem_photonsOf, D.count_short hi]
  · exact Finset.disjoint_left.mpr (fun i hi hv => by
      have hz := D.short_count_zero hi
      have hp := mem_photonsOf.mp hv
      omega)

/-- The hard photon count and the time product split over that partition. -/
private theorem Contraction.photon_factors (D : Contraction S P B Q y) (t : Times) :
    hardPhotonCount S v₀ = (photonsOf (hardCore S B)).card + hardPhotonCount S₁ v₁ ∧
      (∏ i ∈ photonsOf v₀, t i) = timeProduct t (hardCore S B) * ∏ i ∈ photonsOf v₁, t i := by
  obtain ⟨hp, hd⟩ := D.photonsOf_partition
  refine ⟨?_, by rw [timeProduct, (photonsOf_unitBlock_hardCore S B).2, hp, Finset.prod_union hd]⟩
  simp only [hardPhotonCount, (photonsOf_unitBlock_hardCore S B).2, hp]
  have he : S ∩ (H ∪ photonsOf v₁) = H ∪ (S₁ ∩ photonsOf v₁) := by
    ext i
    by_cases hs : i ∈ S <;> by_cases hb : i ∈ photonsOf B <;> simp [hs, hb]
  rw [he, Finset.card_union_of_disjoint (hd.mono_right Finset.inter_subset_right)]

/-- The row of the unit block is the hard part of the corresponding interior row. -/
private theorem Contraction.hardPart_inside (D : Contraction S P B Q y) {e : ℕ} (he : e < k₀) :
    hardPart S v₀ (p₀ + e) = lineVector (unitBlock S B) e := by
  funext i
  have ht : (unitBlock S B).take (e + 1) = unitBlock S (B.take (e + 1)) := by
    simp only [unitBlock, List.map_take]
  by_cases hi : i ∈ S
  · have hc : (P ++ B.take (e + 1)).count (.photon i) = 1 ↔
        (B.take (e + 1)).count (.photon i) = 1 := by
      by_cases hb : i ∈ photonsOf B
      · have hp := (block_counts D.good D.before D.after (Finset.mem_inter.mpr ⟨hi, hb⟩)).1
        simp only [List.count_append, hp, Nat.zero_add]
      · have hz := Nat.eq_zero_of_not_pos (fun h => hb (mem_photonsOf.mpr h))
        have hle := prefix_count_le (List.take_prefix (e + 1) B) i
        have hn : P.count (.photon i) ≠ 1 := fun h => D.before ⟨i, hi, h⟩
        have ht0 : (B.take (e + 1)).count (.photon i) = 0 := by omega
        simp [List.count_append, ht0, hn]
    simp only [hardPart, hi, ite_true, lineVector, photonsOver, Finset.mem_filter, Finset.mem_univ,
        true_and,
      take_inside he, ht, count_unitBlock, hc]
  · simp [hardPart, hi, lineVector, photonsOver, ht, count_unitBlock]

/-- The removed hard coordinates vanish on every row of the contracted word. -/
private theorem Contraction.lineVector_short_zero (D : Contraction S P B Q y) (f : ℕ)
    {i : Photon} (hi : i ∈ H) : lineVector v₁ f i = 0 := by
  simp only [lineVector, ← D.photonsOver_exterior f,
      ite_eq_right (D.photonsOver_exterior_hard f hi)]

/-- At an exterior line, the full row and its two projections are preserved. -/
private theorem Contraction.lineVectors_exterior (D : Contraction S P B Q y) (f : ℕ) :
    lineVector v₀ (lineAfterInsert p₀ k₀ f) = lineVector v₁ f ∧
      hardPart S v₀ (lineAfterInsert p₀ k₀ f) = hardPart S₁ v₁ f ∧
          slowPart S v₀ (lineAfterInsert p₀ k₀ f) = slowPart S₁ v₁ f := by
  have hrow : lineVector v₀ (lineAfterInsert p₀ k₀ f) = lineVector v₁ f := by
    funext i
    simp only [lineVector, D.photonsOver_exterior f]
  refine ⟨hrow, ?_, ?_⟩
  · funext i
    by_cases hi : i ∈ H
    · simp only [hardPart, hrow, D.lineVector_short_zero f hi, ite_self]
    · have he : i ∈ S ↔ i ∈ S₁ := by
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hi ⊢
        tauto
      simp only [hardPart, hrow, he]
  · funext i
    by_cases hi : i ∈ H
    · simp only [slowPart, hrow, D.lineVector_short_zero f hi, ite_self]
    · have he : i ∈ S ↔ i ∈ S₁ := by
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hi ⊢
        tauto
      simp only [slowPart, hrow, he]

/-- The prefix at the line immediately after the replacement point ends at that point. -/
private theorem take_after_point (P Q : PhotonWord) (y : Point 4) :
    (P ++ [y] ++ Q).take (P.length + 1) = P ++ [y] := by
  have h : P.length + 1 = (P ++ [y]).length := by simp
  rw [h, List.take_append_length]

/-- With no loose point, every interior slow row equals the exterior row after the replacement. -/
private theorem Contraction.slowPart_closed (D : Contraction S P B Q y) (hl : loosePoints S B = [])
    (hy : y = .unit) {e : ℕ} (he : e < k₀) :
    slowPart S v₀ (p₀ + e) = lineVector v₁ p₀ := by
  subst y
  funext i
  have hshort : ((P ++ [Point.unit] ++ Q).take (p₀ + 1)).count (Point.photon i) =
      P.count (.photon i) := by
    rw [take_after_point]
    simp [List.count_cons_of_ne (by simp : Point.unit ≠ Point.photon i)]
  by_cases hi : i ∈ S
  · have hn : P.count (.photon i) ≠ 1 := fun h => D.before ⟨i, hi, h⟩
    simp only [slowPart, hi, ite_true, lineVector, photonsOver, Finset.mem_filter, Finset.mem_univ,
        true_and,
      hshort, ite_eq_right hn]
  · have hz : B.count (.photon i) = 0 := by
      rw [← count_loosePoints S B hi, hl, List.count_nil]
    have hle := prefix_count_le (List.take_prefix (e + 1) B) i
    have ht : (B.take (e + 1)).count (.photon i) = 0 := by omega
    simp only [slowPart, ite_eq_right hi, lineVector, photonsOver, Finset.mem_filter,
        Finset.mem_univ, true_and,
      take_inside he, List.count_append, ht, Nat.add_zero, hshort]

/-- A replacement unit leaves the two adjacent rows equal. -/
private theorem lineVector_at_unit (P Q : PhotonWord) (hp : 0 < P.length) :
    lineVector (P ++ [Point.unit] ++ Q) (P.length - 1) =
        lineVector (P ++ [Point.unit] ++ Q) P.length := by
  have hl : (P ++ [Point.unit] ++ Q).take (P.length - 1 + 1) = P := by
    rw [show P.length - 1 + 1 = P.length by omega, List.append_assoc, List.take_append_length]
  funext i
  simp only [lineVector, photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, hl,
      take_after_point,
    List.count_append, List.count_cons_of_ne (by simp : Point.unit ≠ Point.photon i),
        List.count_nil,
    Nat.add_zero]

/-- In a nontrivial covered word the replacement unit cannot lie at either end. -/
private theorem Contraction.unit_bounds (D : Contraction S P B Q y)
    (hy : y = .unit) (hg : lineCount v₁ ≠ 0) : 0 < p₀ ∧ p₀ < lineCount v₁ := by
  subst y
  have hv := D.closedCovered_short
  have hsum : lineCount (P ++ [Point.unit] ++ Q) = P.length + Q.length := lineCount_short
  have hp : 0 < P.length := by
    by_contra h
    have hP : P = [] := List.length_eq_zero_iff.mp (by omega)
    have hlt : P.length < lineCount (P ++ [Point.unit] ++ Q) := by omega
    obtain ⟨i, hi⟩ := hv.2.2 _ hlt
    simp only [photonsOver, Finset.mem_filter, Finset.mem_univ, true_and, take_after_point] at hi
    simp only [hP,
      List.nil_append, List.count_cons_of_ne (by simp : Point.unit ≠ Point.photon i),
          List.count_nil,
      Nat.zero_ne_one] at hi
  refine ⟨hp, ?_⟩
  by_contra h
  have hQ : Q = [] := List.length_eq_zero_iff.mp (by omega)
  have hlt : P.length - 1 < lineCount (P ++ [Point.unit] ++ Q) := by omega
  obtain ⟨i, hi⟩ := hv.2.2 _ hlt
  have htake : (P ++ [Point.unit] ++ Q).take (P.length - 1 + 1) = P := by
    rw [show P.length - 1 + 1 = P.length by omega, List.append_assoc, List.take_append_length]
  have hcount : P.count (.photon i) = 1 := by
    simpa only [photonsOver, Finset.mem_filter, Finset.mem_univ,
    true_and, htake] using hi
  have ho := hv.2.1 i
  simp only [hQ, List.append_nil, List.count_append,
    List.count_cons_of_ne (by simp : Point.unit ≠ Point.photon i), List.count_nil, Nat.add_zero,
    hcount] at ho
  omega

end Geometry

/-- A sum over the original lines splits into the block sum and the lifted exterior sum. -/
private theorem sum_lines {α : Type*} [AddCommMonoid α] {p k m n : ℕ}
    (hm : m = k + n) (hp : p ≤ n) (F : ℕ → α) :
    (∑ e : Fin m, F e) =
      (∑ e ∈ Finset.range k, F (p + e)) + ∑ f : Fin n, F (lineAfterInsert p k f) := by
  rw [Fin.sum_univ_eq_sum_range F, Fin.sum_univ_eq_sum_range (fun f => F (lineAfterInsert p k f))]
  have hpre : (∑ f ∈ Finset.range p, F (lineAfterInsert p k f)) = ∑ f ∈ Finset.range p, F f := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [lineAfterInsert, ite_eq_left (Finset.mem_range.mp hf)]
  have hpost : (∑ f ∈ Finset.range (n - p), F (lineAfterInsert p k (p + f))) =
      ∑ f ∈ Finset.range (n - p), F (p + k + f) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [lineAfterInsert, ite_eq_right (show ¬ p + f < p by omega)]
    congr 1
    omega
  conv_lhs => rw [show m = (p + k) + (n - p) by omega, Finset.sum_range_add,
    Finset.sum_range_add F p k]
  conv_rhs => rw [show n = p + (n - p) by omega, Finset.sum_range_add, hpre, hpost]
  ac_rfl

/-- All interior lines are hard and precisely the exterior hard lines survive contraction. -/
private theorem Contraction.line_count {S : Finset Photon} {P B Q : PhotonWord} {y : Point 4}
    (D : Contraction S P B Q y) :
    hardLineCount S (P ++ B ++ Q) = lineCount B +
        hardLineCount (S \ photonsOf B) (P ++ [y] ++ Q) := by
  unfold hardLineCount
  have h₀ := (Finset.sum_boole (R := ℕ) (fun e : Fin (lineCount (P ++ B ++ Q)) =>
    IsHardLine S (P ++ B ++ Q) e) Finset.univ).symm
  have h₁ := (Finset.sum_boole (R := ℕ) (fun f : Fin (lineCount (P ++ [y] ++ Q)) =>
    IsHardLine (S \ photonsOf B) (P ++ [y] ++ Q) f) Finset.univ).symm
  simp only [Nat.cast_id] at h₀ h₁
  rw [h₀, h₁, sum_lines (p := P.length) D.lineCount_eq (by rw [lineCount_short]; omega)
    (fun e => if IsHardLine S (P ++ B ++ Q) e then (1 : ℕ) else 0)]
  congr 1
  · calc
      _ = ∑ _ ∈ Finset.range (lineCount B), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [ite_eq_left (D.hard_inside (Finset.mem_range.mp he))]
      _ = _ := by simp
  · exact Finset.sum_congr rfl (fun f _ => by rw [D.hard_exterior f])

/-- A vector supported in a photon set vanishes at every other coordinate. -/
private def Supported (H : Finset Photon) (v : Times) : Prop :=
  ∀ i ∉ H, v i = 0

/-- A matrix with one active coordinate set agrees with the identity in every other row and column.
-/
private def IdentityOff (H : Finset Photon) (M : Matrix Photon Photon ℝ) : Prop :=
  ∀ i j, i ∉ H ∨ j ∉ H → M i j = (1 : Matrix Photon Photon ℝ) i j

/-- The inverse-matrix pairing underlying both `leadingPairing` and `gramInv`. -/
private abbrev invPair (M : Matrix Photon Photon ℝ) (u v : Times) : ℝ :=
  dotProduct u (M⁻¹.mulVec v)

/-- A matrix-vector product only uses columns in the vector's support. -/
private theorem mulVec_agree {J : Finset Photon} {M N : Matrix Photon Photon ℝ} {v : Times}
    (he : ∀ i j, j ∈ J → M i j = N i j) (hv : Supported J v) :
    M.mulVec v = N.mulVec v := by
  funext i
  change (∑ j, M i j * v j) = ∑ j, N i j * v j
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ J
  · rw [he i j hj]
  · rw [hv j hj, mul_zero, mul_zero]

/-- Inverting a nonsingular matrix that is the identity off a coordinate set preserves that support.
-/
private theorem inverse_supported {J : Finset Photon} {M : Matrix Photon Photon ℝ}
    (hM : IsUnit M.det) (hI : IdentityOff J M) {v : Times} (hv : Supported J v) :
    Supported J (M⁻¹.mulVec v) := by
  intro i hi
  have hrow : (M.mulVec (M⁻¹.mulVec v)) i = ((1 : Matrix Photon Photon ℝ).mulVec (M⁻¹.mulVec v))
      i := by
    change (∑ j, M i j * (M⁻¹.mulVec v) j) = ∑ j,
        (1 : Matrix Photon Photon ℝ) i j * (M⁻¹.mulVec v) j
    exact Finset.sum_congr rfl (fun j _ => by rw [hI i j (Or.inl hi)])
  rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv hM, Matrix.one_mulVec, Matrix.one_mulVec] at hrow
  exact hrow.symm.trans (hv i hi)

/-- Two nonsingular matrices with the same columns on a supported component have the same inverse
action on that component, when the second matrix is the identity on its complement. -/
private theorem inverse_agree {J : Finset Photon} {M N : Matrix Photon Photon ℝ}
    (hM : IsUnit M.det) (hN : IsUnit N.det) (hI : IdentityOff J N)
    (he : ∀ i j, j ∈ J → M i j = N i j) {v : Times} (hv : Supported J v) :
    M⁻¹.mulVec v = N⁻¹.mulVec v := by
  have hm : M.mulVec (N⁻¹.mulVec v) = v := by
    rw [mulVec_agree he (inverse_supported hN hI hv), Matrix.mulVec_mulVec,
      N.mul_nonsing_inv hN, Matrix.one_mulVec]
  calc
    M⁻¹.mulVec v = M⁻¹.mulVec (M.mulVec (N⁻¹.mulVec v)) := congrArg _ hm.symm
    _ = N⁻¹.mulVec v := by rw [Matrix.mulVec_mulVec, M.nonsing_inv_mul hM, Matrix.one_mulVec]

/-- Vectors supported on complementary coordinate sets have zero dot product. -/
private theorem dot_complement {J : Finset Photon} {u v : Times}
    (hu : Supported J u) (hv : Supported Jᶜ v) : dotProduct u v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ J
  · rw [hv i (by simpa using hi), mul_zero]
  · rw [hu i hi, zero_mul]

/-- Multiplying matrices on complementary coordinate sets adds their deviations from the identity.
-/
private theorem matrix_mul_complement {J : Finset Photon} {gram L : Matrix Photon Photon ℝ}
    (hA : IdentityOff J gram) (hL : IdentityOff Jᶜ L) :
    gram * L = gram + L - 1 := by
  have hz : (gram - 1) * (L - 1) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ J
    · simp only [Matrix.sub_apply, hL x j (Or.inl (by simpa using hx)), sub_self, mul_zero]
    · simp only [Matrix.sub_apply, hA i x (Or.inr hx), sub_self, zero_mul]
  have he : gram * L - L = gram - 1 := by
    apply sub_eq_zero.mp
    simpa only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul] using hz
  calc
    gram * L = L + (gram * L - L) := by abel
    _ = gram + L - 1 := by rw [he]; abel

/-- A matrix decomposition into two coordinate sets, with invertible component matrices. -/
private structure MatrixSplit (J : Finset Photon) (M gram L : Matrix Photon Photon ℝ) : Prop where
  hard : IdentityOff J gram
  rest : IdentityOff Jᶜ L
  eq_add : M = gram + L - 1
  unit_hard : IsUnit gram.det
  unit_rest : IsUnit L.det

/-- The determinant of the full form factors over the two coordinate sets. -/
private theorem MatrixSplit.det_split {J : Finset Photon} {M gram L : Matrix Photon Photon ℝ}
    (D : MatrixSplit J M gram L) : M.det = gram.det * L.det := by
  rw [D.eq_add, ← matrix_mul_complement D.hard D.rest, Matrix.det_mul]

/-- The original form is nonsingular. -/
private theorem MatrixSplit.unit {J : Finset Photon} {M gram L : Matrix Photon Photon ℝ}
    (D : MatrixSplit J M gram L) : IsUnit M.det := by
  rw [D.det_split]
  exact D.unit_hard.mul D.unit_rest

/-- On the hard coordinates, inversion uses the matrix of the unit block. -/
private theorem MatrixSplit.inv_hard {J : Finset Photon} {M gram L : Matrix Photon Photon ℝ}
    (D : MatrixSplit J M gram L) {v : Times} (hv : Supported J v) :
    M⁻¹.mulVec v = gram⁻¹.mulVec v := by
  refine inverse_agree D.unit D.unit_hard D.hard (fun i j hj => ?_) hv
  simp only [D.eq_add, Matrix.sub_apply, Matrix.add_apply,
    D.rest i j (Or.inr (by simpa using hj)), add_sub_cancel_right]

/-- On the exterior coordinates, inversion uses the matrix of the contracted word. -/
private theorem MatrixSplit.inv_rest {J : Finset Photon} {M gram L : Matrix Photon Photon ℝ}
    (D : MatrixSplit J M gram L) {v : Times} (hv : Supported Jᶜ v) :
    M⁻¹.mulVec v = L⁻¹.mulVec v := by
  refine inverse_agree D.unit D.unit_rest D.rest (fun i j hj => ?_) hv
  simp only [D.eq_add, Matrix.sub_apply, Matrix.add_apply,
    D.hard i j (Or.inr (Finset.mem_compl.mp hj)), add_comm ((1 : Matrix Photon Photon ℝ) i j),
    add_sub_cancel_right]

/-- The inverse pairing between the two coordinate sets vanishes in both orders. -/
private theorem MatrixSplit.pair_cross {J : Finset Photon} {M gram L : Matrix Photon Photon ℝ}
    (D : MatrixSplit J M gram L) {u v : Times} (hu : Supported J u) (hv : Supported Jᶜ v) :
    invPair M u v = 0 ∧ invPair M v u = 0 := by
  constructor
  · change dotProduct u (M⁻¹.mulVec v) = 0
    rw [D.inv_rest hv]
    exact dot_complement hu (inverse_supported D.unit_rest D.rest hv)
  · change dotProduct v (M⁻¹.mulVec u) = 0
    rw [D.inv_hard hu, dotProduct_comm]
    exact dot_complement (inverse_supported D.unit_hard D.hard hu) hv

/-- A diagonal form plus a sum of weighted row outer products. -/
private def weightedGram {E : Type*} [Fintype E] (d : Times) (s : E → ℝ) (u : E → Times) :
    Matrix Photon Photon ℝ :=
  Matrix.diagonal d + ∑ e, s e • Matrix.vecMulVec (u e) (u e)

/-- Positive diagonal entries and nonnegative line lengths give a nonsingular form. -/
private theorem isUnit_det_weightedGram {E : Type*} [Fintype E] {d : Times} {s : E → ℝ}
    (u : E → Times) (hd : ∀ i, 0 < d i) (hs : ∀ e, 0 ≤ s e) : IsUnit (weightedGram d s u).det := by
  apply (Matrix.isUnit_iff_isUnit_det (weightedGram d s u)).mp
  have hpos : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  apply (hpos.add_posSemidef ?_).isUnit
  apply Matrix.posSemidef_sum Finset.univ
  intro e _
  have h : (Matrix.vecMulVec (u e) (u e)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (u e)
  exact h.smul (hs e)

/-- Inactive coordinates of a form have unit diagonal and zero couplings. -/
private theorem weightedGram_identityOff {E : Type*} [Fintype E] {J : Finset Photon} {d : Times}
    {s : E → ℝ} {u : E → Times} (hd : ∀ i ∉ J, d i = 1) (hu : ∀ e, Supported J (u e)) :
    IdentityOff J (weightedGram d s u) := by
  intro i j hij
  have hsum : (∑ e, s e • Matrix.vecMulVec (u e) (u e)) i j = 0 := by
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro e _
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply]
    rcases hij with hi | hj
    · simp only [hu e i hi, zero_mul, smul_zero]
    · simp only [hu e j hj, mul_zero, smul_zero]
  simp only [weightedGram, Matrix.add_apply, hsum, add_zero]
  obtain rfl | hne := eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hd i (hij.elim id id)]
  · rw [Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne]

/-- The leading form is a Gram sum using the leading rows. -/
private theorem leadingGram_eq_weightedGram (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    leadingGram S v t s = weightedGram (photonTime v t) s (fun e => leadingVector S v e) := by
  unfold leadingGram weightedGram
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : IsHardLine S v e
  · simp only [leadingVector, ite_eq_left he]
  · simp only [leadingVector, ite_eq_right he]

/-- The word time is determined by membership in its photon set. -/
private theorem photonTime_eq (v : PhotonWord) (t : Times) (i : Photon) :
    photonTime v t i = if i ∈ photonsOf v then t i else 1 := by
  simp [photonTime, photonsOf]

section GaussianForm

variable {S : Finset Photon} {P B Q : PhotonWord} {y : Point 4}

local notation "H" => (S ∩ photonsOf B)
local notation "S₁" => (S \ photonsOf B)
local notation "v₀" => (P ++ B ++ Q)
local notation "v₁" => (P ++ [y] ++ Q)
local notation "p₀" => P.length
local notation "k₀" => lineCount B
local notation "b₀" => unitBlock S B

/-- The unit block has the same length as the original block. -/
private theorem lineCount_unitBlock (S : Finset Photon) (B : PhotonWord) :
    lineCount (unitBlock S B) = lineCount B := by
  simp [lineCount, unitBlock]

/-- The original diagonal is the sum of the component diagonals minus the identity. -/
private theorem Contraction.diagonal_split (D : Contraction S P B Q y) (t : Times) :
    Matrix.diagonal (photonTime v₀ t) =
      Matrix.diagonal (photonTime b₀ t) + Matrix.diagonal (photonTime v₁ t) - 1 := by
  obtain ⟨hp, hd⟩ := D.photonsOf_partition
  have h : photonTime v₀ t = photonTime b₀ t + photonTime v₁ t - 1 := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, photonTime_eq,
        (photonsOf_unitBlock_hardCore S B).1,
      hp, Finset.mem_union]
    by_cases hi : i ∈ H
    · have hn := Finset.disjoint_left.mp hd hi
      simp only [hi, hn, true_or, ite_true, ite_false, add_sub_cancel_right]
    · simp only [hi, false_or, ite_false]
      split <;> ring
  rw [h, ← Matrix.diagonal_one', Matrix.diagonal_add, Matrix.diagonal_sub]
  rfl

/-- The length of an exterior line is inherited from its lifted index. -/
private theorem removeLines_apply (p k : ℕ) (s : ℕ → ℝ) (f : ℕ) :
    removeLines p k s f = s (lineAfterInsert p k f) := by
  by_cases hf : f < p <;> simp [lineAfterInsert, removeLines, hf]

/-- The two types of lines contribute precisely the outer products of the two forms. -/
private theorem Contraction.leadingGram_split (D : Contraction S P B Q y) (t : Times) (s : ℕ → ℝ) :
    leadingGram S v₀ t (fun e => s e) =
      gram b₀ t (fun e => s (p₀ + e)) +
        leadingGram S₁ v₁ t (fun f => removeLines p₀ k₀ s f) - 1 := by
  let F (e : ℕ) := s e • Matrix.vecMulVec (leadingVector S v₀ e) (leadingVector S v₀ e)
  have hp : p₀ ≤ lineCount v₁ := by rw [lineCount_short]; omega
  have hsum := sum_lines D.lineCount_eq hp F
  have hblock : (∑ e ∈ Finset.range k₀, F (p₀ + e)) =
      ∑ e : Fin (lineCount b₀), s (p₀ + e) • Matrix.vecMulVec (lineVector b₀ e)
          (lineVector b₀ e) := by
    rw [Fin.sum_univ_eq_sum_range (fun e => s (p₀ + e) •
        Matrix.vecMulVec (lineVector b₀ e) (lineVector b₀ e)),
      lineCount_unitBlock]
    apply Finset.sum_congr rfl
    intro e he
    have h := Finset.mem_range.mp he
    simp only [F, leadingVector, ite_eq_left (D.hard_inside h), D.hardPart_inside h]
  have slowPart : (∑ f : Fin (lineCount v₁), F (lineAfterInsert p₀ k₀ f)) =
      ∑ f : Fin (lineCount v₁), removeLines p₀ k₀ s f •
          Matrix.vecMulVec (leadingVector S₁ v₁ f) (leadingVector S₁ v₁ f) := by
    apply Finset.sum_congr rfl
    intro f _
    obtain ⟨hr, hi, _⟩ := D.lineVectors_exterior f
    simp only [F, removeLines_apply, leadingVector, D.hard_exterior f, hr, hi]
  rw [leadingGram_eq_weightedGram, leadingGram_eq_weightedGram]
  change Matrix.diagonal (photonTime v₀ t) + (∑ e : Fin (lineCount v₀), F e) = _
  rw [hsum, hblock, slowPart, D.diagonal_split]
  unfold gram weightedGram
  abel

/-- The leading form splits into the forms of the unit block and of the contracted word on
complementary photon sets. -/
private theorem Contraction.matrix_split (D : Contraction S P B Q y)
    {t : Times} (ht : t ∈ orth Photon) {s : ℕ → ℝ} (hs : ∀ e, 0 ≤ s e) :
    MatrixSplit H (leadingGram S v₀ t (fun e => s e))
      (gram b₀ t (fun e => s (p₀ + e))) (leadingGram S₁ v₁ t (fun f => removeLines p₀ k₀ s f)) := by
  have hb : ∀ i ∉ H, i ∉ photonsOf b₀ := by
    rw [(photonsOf_unitBlock_hardCore S B).1]
    exact fun _ hi => hi
  have hv : ∀ i ∉ Hᶜ, i ∉ photonsOf v₁ := by
    intro i hi hp
    have hh : i ∈ H := by simpa using hi
    have hz := D.short_count_zero hh
    exact (Nat.ne_of_gt (mem_photonsOf.mp hp)) hz
  refine ⟨?_, ?_, D.leadingGram_split t s, ?_, ?_⟩
  · apply weightedGram_identityOff (fun i hi => by rw [photonTime_eq, ite_eq_right (hb i hi)])
    exact fun e i hi => lineVector_eq_zero_of_absent _ e (by simpa [photonsOf] using hb i hi)
  · rw [leadingGram_eq_weightedGram]
    apply weightedGram_identityOff (fun i hi => by rw [photonTime_eq, ite_eq_right (hv i hi)])
    intro e i hi
    have hr := lineVector_eq_zero_of_absent v₁ e (by simpa [photonsOf] using hv i hi)
    simp only [leadingVector]
    split
    · simp only [hardPart, hr, ite_self]
    · exact hr
  · exact isUnit_det_weightedGram _ (photonTime_pos _ ht) (fun e => hs (p₀ + e))
  · rw [leadingGram_eq_weightedGram]
    exact isUnit_det_weightedGram _ (photonTime_pos _ ht)
        (fun f => by rw [removeLines_apply]; exact hs _)

end GaussianForm

/-- A line with no hard photon has its uncorrected row and the corresponding affine mean. -/
private theorem slow_line_data {S : Finset Photon} {v : PhotonWord} {t : Times}
    {s : Fin (lineCount v) → ℝ} {e : ℕ} (he : ¬ OpenHard S (v.take (e + 1))) :
    slowLine S v t s e = lineVector v e ∧ leadingMean S v t s e =
        1 - leadingPairing S v t s (lineVector v e) (leadingSource S v s) := by
  have hh : hardPart S v e = 0 := by
    funext i
    by_cases hi : i ∈ S
    · have hn : (v.take (e + 1)).count (.photon i) ≠ 1 := fun h => he ⟨i, hi, h⟩
      simp [hardPart, lineVector, photonsOver, hi, hn]
    · simp [hardPart, hi]
  have hw : slowPart S v e = lineVector v e := by
    funext i
    by_cases hi : i ∈ S
    · have hn : (v.take (e + 1)).count (.photon i) ≠ 1 := fun h => he ⟨i, hi, h⟩
      simp [slowPart, lineVector, photonsOver, hi, hn]
    · simp [slowPart, hi]
  have hin0 : ∀ f, innerPairing S v t s e f = 0 := by
    intro f
    simp [innerPairing, leadingPairing, hh]
  have hhat : slowLine S v t s e = lineVector v e := by simp [slowLine, hin0, hw]
  exact ⟨hhat, by simp [leadingMean, hin0, hhat]⟩

/-- The leading pairing is homogeneous in its first argument. -/
private theorem leadingPairing_smul_left (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (a : ℝ) (u w : Times) :
    leadingPairing S v t s (a • u) w = a * leadingPairing S v t s u w := by
  rw [leadingPairing, smul_dotProduct, smul_eq_mul, leadingPairing]

/-- The leading pairing is homogeneous in its second argument. -/
private theorem leadingPairing_smul_right (S : Finset Photon) (v : PhotonWord) (t : Times)
    (s : Fin (lineCount v) → ℝ) (a : ℝ) (u w : Times) :
    leadingPairing S v t s u (a • w) = a * leadingPairing S v t s u w := by
  rw [leadingPairing, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, leadingPairing]

section GaussianData

variable {S : Finset Photon} {P B Q : PhotonWord} {y : Point 4} {t : Times} {s : ℕ → ℝ}

local notation "H" => (S ∩ photonsOf B)
local notation "S₁" => (S \ photonsOf B)
local notation "v₀" => (P ++ B ++ Q)
local notation "v₁" => (P ++ [y] ++ Q)
local notation "p₀" => P.length
local notation "k₀" => lineCount B
local notation "b₀" => unitBlock S B
local notation "s₀" => (fun e : Fin (lineCount v₀) => s e)
local notation "s₁" => (fun f : Fin (lineCount v₁) => removeLines p₀ k₀ s f)
local notation "sᵦ" => (fun e : Fin (lineCount b₀) => s (p₀ + e))
local notation "M₀" => leadingGram S v₀ t s₀
local notation "M₁" => leadingGram S₁ v₁ t s₁
local notation "Mᵦ" => gram b₀ t sᵦ
local notation "in₀" => innerPairing S v₀ t s₀
local notation "in₁" => innerPairing S₁ v₁ t s₁
local notation "inᵦ" => (fun e f : ℕ => gramInv b₀ t sᵦ (lineVector b₀ e) (lineVector b₀ f))
local notation "hat₀" => slowLine S v₀ t s₀
local notation "hat₁" => slowLine S₁ v₁ t s₁
local notation "src₁" => leadingSource S₁ v₁ s₁
local notation "c₀" => (fun e : ℕ => 1 - ∑ g ∈ Finset.range k₀, s (p₀ + g) * inᵦ e g)

/-- The rows of the unit block are supported on the hard photon set. -/
private theorem unitBlock_lineVector_supported (S : Finset Photon) (B : PhotonWord) (e : ℕ) :
    Supported (S ∩ photonsOf B) (lineVector (unitBlock S B) e) := fun _ hi =>
  lineVector_eq_zero_of_absent _ e fun h => hi
    ((photonsOf_unitBlock_hardCore S B).1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- The shorter word's rows are supported on the exterior photon set. -/
private theorem Contraction.short_lineVector_supported (D : Contraction S P B Q y) (f : ℕ) :
    Supported Hᶜ (lineVector v₁ f) :=
  fun i hi => D.lineVector_short_zero f (by simpa using hi)

/-- The shorter word's hard projections have exterior support as well. -/
private theorem Contraction.short_hardPart_supported (D : Contraction S P B Q y) (f : ℕ) :
    Supported Hᶜ (hardPart S₁ v₁ f) := by
  intro i hi
  simp only [hardPart, D.short_lineVector_supported f i hi, ite_self]

/-- The corrected exterior rows of the shorter word also vanish on removed coordinates. -/
private theorem Contraction.short_slowLine_supported (D : Contraction S P B Q y) (f : ℕ) :
    Supported Hᶜ (hat₁ f) := by
  intro i hi
  have hh : ∀ g : ℕ, slowPart S₁ v₁ g i = 0 := by
    intro g
    simp only [slowPart, D.short_lineVector_supported g i hi, ite_self]
  simp only [slowLine, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hh, smul_zero,
    Finset.sum_const_zero, sub_zero]

/-- Interior hard pairings use the form of the unit block. -/
private theorem Contraction.innerPairing_inside (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) {e f : ℕ} (he : e < k₀) (hf : f < k₀) :
    in₀ (p₀ + e) (p₀ + f) = inᵦ e f := by
  change invPair M₀ (hardPart S v₀ (p₀ + e)) (hardPart S v₀ (p₀ + f)) = _
  rw [D.hardPart_inside he, D.hardPart_inside hf]
  exact congrArg (dotProduct _) (C.inv_hard (unitBlock_lineVector_supported S B f))

/-- The hard pairing vanishes across the cut in both orders. -/
private theorem Contraction.innerPairing_cross (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) {e : ℕ} (he : e < k₀) (f : ℕ) :
    in₀ (p₀ + e) (lineAfterInsert p₀ k₀ f) = 0 ∧ in₀ (lineAfterInsert p₀ k₀ f) (p₀ + e) = 0 := by
  simp only [innerPairing, leadingPairing, D.hardPart_inside he, (D.lineVectors_exterior f).2.1]
  exact C.pair_cross (unitBlock_lineVector_supported S B e) (D.short_hardPart_supported f)

/-- Exterior hard pairings use the contracted form. -/
private theorem Contraction.innerPairing_exterior (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) (f g : ℕ) :
    in₀ (lineAfterInsert p₀ k₀ f) (lineAfterInsert p₀ k₀ g) = in₁ f g := by
  simp only [innerPairing, leadingPairing, (D.lineVectors_exterior f).2.1,
      (D.lineVectors_exterior g).2.1]
  rw [C.inv_rest (D.short_hardPart_supported g)]

/-- In the source of the leading form, the interior lines contribute zero. -/
private theorem Contraction.leadingSource_eq (D : Contraction S P B Q y) (s : ℕ → ℝ) :
    leadingSource S v₀ (fun e => s e) = leadingSource S₁ v₁ (fun f => removeLines p₀ k₀ s f) := by
  let F (e : ℕ) : Times := if IsHardLine S v₀ e then 0 else s e • lineVector v₀ e
  unfold leadingSource
  change (∑ e : Fin (lineCount v₀), F e) = _
  have hp : p₀ ≤ lineCount v₁ := by rw [lineCount_short]; omega
  have hb : (∑ e ∈ Finset.range k₀, F (p₀ + e)) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp only [F, ite_eq_left (D.hard_inside (Finset.mem_range.mp he))]
  rw [sum_lines D.lineCount_eq hp F, hb, zero_add]
  exact Finset.sum_congr rfl (fun f _ => by
    simp only [F, D.hard_exterior f, (D.lineVectors_exterior f).1, removeLines_apply])

/-- The source of the shorter word is supported on its photon coordinates. -/
private theorem Contraction.short_source_supported (D : Contraction S P B Q y) (s : ℕ → ℝ) :
    Supported Hᶜ (leadingSource S₁ v₁ (fun f => removeLines p₀ k₀ s f)) := by
  intro i hi
  unfold leadingSource
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hf : IsHardLine S₁ v₁ f
  · simp only [ite_eq_left hf, Pi.zero_apply]
  · simp only [ite_eq_right hf, Pi.smul_apply, D.short_lineVector_supported f i hi, smul_zero]

/-- Pairings whose second argument is supported on the exterior use the shorter form. -/
private theorem leadingPairing_exterior (C : MatrixSplit H M₀ Mᵦ M₁) (u : Times) {w : Times}
    (hw : Supported Hᶜ w) :
    leadingPairing S v₀ t s₀ u w = leadingPairing S₁ v₁ t s₁ u w := by
  simp only [leadingPairing, C.inv_rest hw]

/-- The Gaussian exponent is inherited from the shorter word. -/
private theorem Contraction.leadingExponent_eq (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) :
    leadingExponent S v₀ t s₀ = leadingExponent S₁ v₁ t s₁ := by
  simp only [leadingExponent, D.leadingSource_eq s]
  exact leadingPairing_exterior C _ (D.short_source_supported s)

/-- With an exterior first line, only exterior lines contribute to an inner-pairing sum. -/
private theorem Contraction.innerPairing_sum_exterior {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Contraction S P B Q y) (C : MatrixSplit H M₀ Mᵦ M₁) (f : ℕ) (F₀ F₁ : ℕ → E)
    (hF : ∀ g < lineCount v₁, F₀ (lineAfterInsert p₀ k₀ g) = F₁ g) :
    (∑ g : Fin (lineCount v₀), (s g * in₀ (lineAfterInsert p₀ k₀ f) g) • F₀ g) =
      ∑ g : Fin (lineCount v₁), (removeLines p₀ k₀ s g * in₁ f g) • F₁ g := by
  let F (g : ℕ) := (s g * in₀ (lineAfterInsert p₀ k₀ f) g) • F₀ g
  have hp : p₀ ≤ lineCount v₁ := by rw [lineCount_short]; omega
  have hb : (∑ g ∈ Finset.range k₀, F (p₀ + g)) = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    simp only [F, (D.innerPairing_cross C (Finset.mem_range.mp hg) f).2, mul_zero, zero_smul]
  change (∑ g : Fin (lineCount v₀), F g) = _
  rw [sum_lines D.lineCount_eq hp F, hb, zero_add]
  exact Finset.sum_congr rfl (fun g _ => by
    simp only [F, D.innerPairing_exterior C f g, hF g g.isLt, removeLines_apply])

/-- With an interior first line, the inner-pairing sum is computed entirely in the unit block. -/
private theorem Contraction.innerPairing_sum_inside {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Contraction S P B Q y) (C : MatrixSplit H M₀ Mᵦ M₁) {e : ℕ} (he : e < k₀) (F₀ : ℕ → E) :
    (∑ g : Fin (lineCount v₀), (s g * in₀ (p₀ + e) g) • F₀ g) =
      ∑ g ∈ Finset.range k₀, (s (p₀ + g) * inᵦ e g) • F₀ (p₀ + g) := by
  let F (g : ℕ) := (s g * in₀ (p₀ + e) g) • F₀ g
  have hp : p₀ ≤ lineCount v₁ := by rw [lineCount_short]; omega
  have hv : (∑ g : Fin (lineCount v₁), F (lineAfterInsert p₀ k₀ g)) = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    simp only [F, (D.innerPairing_cross C he g).1, mul_zero, zero_smul]
  change (∑ g : Fin (lineCount v₀), F g) = _
  rw [sum_lines D.lineCount_eq hp F, hv, add_zero]
  exact Finset.sum_congr rfl (fun g hg => by
    simp only [F, D.innerPairing_inside C he (Finset.mem_range.mp hg)])

/-- The correction of an exterior row is inherited from the shorter word. -/
private theorem Contraction.slowLine_exterior (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) (f : ℕ) : hat₀ (lineAfterInsert p₀ k₀ f) = hat₁ f := by
  unfold slowLine
  rw [(D.lineVectors_exterior f).2.2, D.innerPairing_sum_exterior C f (slowPart S v₀)
      (slowPart S₁ v₁)
    (fun g _ => (D.lineVectors_exterior g).2.2)]

/-- The corrected exterior pairings are inherited from the shorter word. -/
private theorem Contraction.outerPairing_exterior (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) (f g : ℕ) :
    outerPairing S v₀ t s₀ (lineAfterInsert p₀ k₀ f) (lineAfterInsert p₀ k₀ g) =
        outerPairing S₁ v₁ t s₁ f g := by
  simpa only [outerPairing, D.slowLine_exterior C] using leadingPairing_exterior C (hat₁ f)
      (D.short_slowLine_supported g)

/-- The mean at an exterior line is inherited from the shorter word. -/
private theorem Contraction.mean_exterior (D : Contraction S P B Q y) (C : MatrixSplit H M₀ Mᵦ M₁)
    (f : ℕ) : leadingMean S v₀ t s₀ (lineAfterInsert p₀ k₀ f) = leadingMean S₁ v₁ t s₁ f := by
  have hsum := D.innerPairing_sum_exterior C f (fun _ => (1 : ℝ)) (fun _ => 1) (fun _ _ => rfl)
  simp only [smul_eq_mul, mul_one] at hsum
  rw [leadingMean, leadingMean, hsum, D.slowLine_exterior C, D.leadingSource_eq s,
      leadingPairing_exterior C _ (D.short_source_supported s)]

/-- For a block without loose points, the interior corrected row is a scalar multiple of the
adjacent exterior row. -/
private theorem Contraction.slowLine_inside_closed (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) (hl : loosePoints S B = []) (hy : y = .unit) {e : ℕ}
    (he : e < k₀) :
    hat₀ (p₀ + e) = c₀ e • lineVector v₁ p₀ := by
  unfold slowLine
  rw [D.slowPart_closed hl hy he, D.innerPairing_sum_inside C he (slowPart S v₀), sub_smul,
      one_smul]
  congr 1
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl (fun g hg => by
    rw [D.slowPart_closed hl hy (Finset.mem_range.mp hg)])

/-- A shorter word with no lines has zero source, so the interior mean is just its scalar factor. -/
private theorem Contraction.mean_inside_only (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) {e : ℕ} (he : e < k₀) (hg : lineCount v₁ = 0) :
    leadingMean S v₀ t s₀ (p₀ + e) = c₀ e := by
  have hsum := D.innerPairing_sum_inside C he (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hsum
  have hz : src₁ = 0 := by
    unfold leadingSource
    apply Finset.sum_eq_zero
    intro g _
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt g.isLt) hg).elim
  rw [leadingMean, hsum, D.leadingSource_eq s, hz]
  simp [leadingPairing]

/-- The prefixes immediately before and after a replacement unit have no open hard photons. -/
private theorem Contraction.closed_neighbors (D : Contraction S P B Q y) (hy : y = .unit)
    (hp : 0 < p₀) :
    ¬ OpenHard S₁ ((v₁).take (p₀ - 1 + 1)) ∧ ¬ OpenHard S₁ ((v₁).take (p₀ + 1)) := by
  subst y
  have hc : ¬ OpenHard S₁ P := fun h => D.before ((D.open_left (List.prefix_refl P)).mpr h)
  constructor
  · rwa [show p₀ - 1 + 1 = p₀ by omega, List.append_assoc, List.take_append_length]
  · rw [take_after_point]
    rintro ⟨i, hi, hn⟩
    exact hc ⟨i, hi, by simpa only [List.count_append,
      List.count_cons_of_ne (by simp : Point.unit ≠ Point.photon i), List.count_nil,
          Nat.add_zero] using hn⟩

/-- The corrected rows next to a replacement unit are its common adjacent row, and the means agree.
-/
private theorem Contraction.neighbor_data (D : Contraction S P B Q y) (hy : y = .unit)
    (hp : 0 < p₀) :
    hat₁ p₀ = lineVector v₁ p₀ ∧ leadingMean S₁ v₁ t s₁ (p₀ - 1) = leadingMean S₁ v₁ t s₁ p₀ ∧
      leadingMean S₁ v₁ t s₁ p₀ = 1 - leadingPairing S₁ v₁ t s₁ (lineVector v₁ p₀) src₁ := by
  obtain ⟨hl, hr⟩ := D.closed_neighbors hy hp
  obtain ⟨hh, hm⟩ := slow_line_data (t := t) (s := s₁) hr
  have he : lineVector v₁ (p₀ - 1) = lineVector v₁ p₀ := by subst y; exact lineVector_at_unit P Q hp
  exact ⟨hh, by rw [(slow_line_data hl).2, hm, he], hm⟩

/-- For an interior line without loose points, the scalar factor multiplies the adjoining mean. -/
private theorem Contraction.mean_inside_factor (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) (hl : loosePoints S B = []) (hy : y = .unit) (hp : 0 < p₀)
    {e : ℕ} (he : e < k₀) :
    leadingMean S v₀ t s₀ (p₀ + e) = c₀ e * leadingMean S₁ v₁ t s₁ p₀ := by
  have hsum := D.innerPairing_sum_inside C he (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hsum
  rw [leadingMean, hsum, D.slowLine_inside_closed C hl hy he, D.leadingSource_eq s,
      leadingPairing_smul_left,
    leadingPairing_exterior C _ (D.short_source_supported s), (D.neighbor_data hy hp).2.2]
  ring

/-- Mixed corrected pairings carry the same scalar factor in either order. -/
private theorem Contraction.outerPairing_inside_factor (D : Contraction S P B Q y)
    (C : MatrixSplit H M₀ Mᵦ M₁) (hl : loosePoints S B = []) (hy : y = .unit) (hp : 0 < p₀)
    {e : ℕ} (he : e < k₀) (f : ℕ) :
    outerPairing S v₀ t s₀ (p₀ + e) (lineAfterInsert p₀ k₀ f) =
        c₀ e * outerPairing S₁ v₁ t s₁ p₀ f ∧
      outerPairing S v₀ t s₀ (lineAfterInsert p₀ k₀ f) (p₀ + e) =
          c₀ e * outerPairing S₁ v₁ t s₁ f p₀ := by
  have hh := (D.neighbor_data (t := t) (s := s) hy hp).1
  simp only [outerPairing, D.slowLine_inside_closed C hl hy he, D.slowLine_exterior C, hh]
  constructor
  · rw [leadingPairing_smul_left, leadingPairing_exterior C _ (D.short_slowLine_supported f)]
  · rw [leadingPairing_smul_right, leadingPairing_exterior C _ (D.short_lineVector_supported p₀)]

end GaussianData

/-- **The Gaussian data of a word with one hard block** `B`, from those of the block and of the word
`v'` with one point `y` in its place. -/
theorem gaussian_of_block (S : Finset Photon) (v : PhotonWord) (hv : IsClosedCovered v)
    (bp : List PhotonWord) (B : PhotonWord) (bq : List PhotonWord)
    (hb : hardBlocks S v = bp ++ B :: bq) (hlen : B.length ≠ 1) (y : Point 4)
    (hy : loosePoints S B = [y] ∨ (loosePoints S B = [] ∧ y = .unit)) (t : Times)
    (ht : t ∈ orth Photon) (s : ℕ → ℝ) (hs : ∀ e, 0 ≤ s e) :
    let p := bp.flatten.length
    let k := lineCount B
    let b := unitBlock S B
    let v' := bp.flatten ++ [y] ++ bq.flatten
    let S' := S \ photonsOf B
    let r := removeLines p k s
    let h := fun e => s (p + e)
    let in1 := innerPairing S v t (fun e => s e)
    let in2 := innerPairing S' v' t (fun e => r e)
    let ou1 := outerPairing S v t (fun e => s e)
    let ou2 := outerPairing S' v' t (fun e => r e)
    let me1 := leadingMean S v t (fun e => s e)
    let me2 := leadingMean S' v' t (fun e => r e)
    let inB := fun e f => gramInv b t (fun e => h e) (lineVector b e) (lineVector b f)
    let c := fun e => 1 - ∑ g ∈ Finset.range k, h g * inB e g
    (v = bp.flatten ++ B ++ bq.flatten ∧ lineCount v = k + lineCount v' ∧ IsClosedCovered v' ∧
      hardBlocks S' v' = bp ++ [y] :: bq ∧
      hardPhotonCount S v = (photonsOf (hardCore S B)).card + hardPhotonCount S' v' ∧
          hardLineCount S v = k + hardLineCount S' v' ∧
      ∏ i ∈ photonsOf v, t i = timeProduct t (hardCore S B) * ∏ i ∈ photonsOf v', t i) ∧
    (leadingGram S v t (fun e => s e)).det = (gram b t (fun e => h e)).det *
      (leadingGram S' v' t (fun e => r e)).det ∧
    leadingExponent S v t (fun e => s e) = leadingExponent S' v' t (fun e => r e) ∧
    (∀ e < k, ∀ f < k, in1 (p + e) (p + f) = inB e f) ∧
    (∀ e < k, ∀ f < lineCount v', in1 (p + e) (lineAfterInsert p k f) = 0 ∧
      in1 (lineAfterInsert p k f) (p + e) = 0) ∧
    (∀ f < lineCount v', ∀ g < lineCount v', in1 (lineAfterInsert p k f) (lineAfterInsert p k g) =
      in2 f g ∧ ou1 (lineAfterInsert p k f) (lineAfterInsert p k g) = ou2 f g) ∧
    (∀ f < lineCount v', me1 (lineAfterInsert p k f) = me2 f) ∧
    (loosePoints S B = [] → ∀ e < k,
      (lineCount v' = 0 → me1 (p + e) = c e) ∧
      (lineCount v' ≠ 0 → 0 < p ∧ p < lineCount v' ∧ me2 (p - 1) = me2 p ∧
        me1 (p + e) = c e * me2 p ∧
        ∀ f < lineCount v', ou1 (p + e) (lineAfterInsert p k f) = c e * ou2 p f ∧
          ou1 (lineAfterInsert p k f) (p + e) = c e * ou2 f p)) := by
  have hspec := hardBlocks_spec (S := S) hv
  rw [hb] at hspec
  have hv_eq : v = bp.flatten ++ B ++ bq.flatten := by
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using hspec.1.symm
  subst v
  obtain ⟨D, hl, hr⟩ := contraction_of_cuts hspec.2 hv hlen hy
  obtain ⟨hph, htms⟩ := D.photon_factors t
  have C := D.matrix_split ht hs
  dsimp only
  refine ⟨⟨rfl, D.lineCount_eq, D.closedCovered_short, D.blocks_short hl hr, hph, D.line_count,
      htms⟩,
    C.det_split, D.leadingExponent_eq C, fun e he f hf => D.innerPairing_inside C he hf,
    fun e he f _ => D.innerPairing_cross C he f,
    fun f _ g _ => ⟨D.innerPairing_exterior C f g, D.outerPairing_exterior C f g⟩,
    fun f _ => D.mean_exterior C f, ?_⟩
  intro hno e he
  have hy' : y = .unit := by
    rcases hy with h | h
    · simp [hno] at h
    · exact h.2
  refine ⟨D.mean_inside_only C he, fun hg => ?_⟩
  obtain ⟨hp, hq⟩ := D.unit_bounds hy' hg
  exact ⟨hp, hq, (D.neighbor_data (t := t) (s := s) hy' hp).2.1,
    D.mean_inside_factor C hno hy' hp he, fun f _ => D.outerPairing_inside_factor C hno hy' hp he f⟩

end

end QED.FourLoop.GroupV.Word

end
