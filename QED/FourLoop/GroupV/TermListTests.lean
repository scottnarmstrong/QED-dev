/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TermList
public import QED.FourLoop.GroupV.TermTable
import Mathlib.Data.List.GetD

/-!
# Finite tests for lists of terms

Boolean tests that the kernel evaluates: `mergesB` for moving the terms of a set to a shorter list,
and `fitsHostB` for the conditions on a host. The photons over a line are the binary digits of a
number.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- Equality of words. -/
def eqWordB : List Photon → List Photon → Bool
  | [], [] => true
  | a :: v, b :: w => Nat.beq a.val b.val && eqWordB v w
  | _, _ => false

/-- Equality of factors. -/
def eqFactorB : ReadingFactor → ReadingFactor → Bool
  | .mass v j, .mass v' j' => Nat.beq j j' && eqWordB v v'
  | .vertex m v p j k, .vertex m' v' p' j' k' =>
      (m == m') && (Nat.beq p p' && (Nat.beq j j' && (Nat.beq k k' && eqWordB v v')))
  | _, _ => false

/-- A list without its first factor equal to `q`. -/
def eraseFactorB (q : ReadingFactor) : List ReadingFactor → Option (List ReadingFactor)
  | [] => none
  | x :: l => if eqFactorB q x then some l else (eraseFactorB q l).map (x :: ·)

/-- The same factors in another order. -/
def permFactorsB : List ReadingFactor → List ReadingFactor → Bool
  | [], [] => true
  | [], _ :: _ => false
  | q :: a, b => match eraseFactorB q b with
    | none => false
    | some b' => permFactorsB a b'

/-- Names from a list of four letters. -/
def photonNames (l : List Photon) (i : Photon) : Photon := l.getD i.val 0

/-- Four different names. -/
def injectiveB : List Photon → Bool
  | [a, b, c, d] =>
      Nat.beq (Nat.lor (Nat.lor (2 ^ a.val) (2 ^ b.val)) (Nat.lor (2 ^ c.val) (2 ^ d.val))) 15
  | _ => false

/-- New names and mirror images of the factors with flag `true`. -/
def moveFactorsB (f : List Photon) (b : List Bool) (l : List ReadingFactor) : List ReadingFactor :=
  List.zipWith (fun q b =>
      if b then (q.rename (photonNames f)).mirror else q.rename (photonNames f)) l b

/-- The sum of the coefficients that go to the term number `j`. -/
def coefficientSumB (j : ℕ) (a : List (ℤ × List ReadingFactor)) (g :
    List (ℕ × List Photon × List Bool)) : ℤ :=
  (List.zipWith (fun x y => if Nat.beq y.1 j then x.1 else 0) a g).sum

/-- **The test `Merges` for integer coefficients.** The certificate `g` has for each term the number
of its target, the names of the letters, and the factors that are replaced by their mirror image. -/
def mergesB (a : List (ℤ × List ReadingFactor)) (C : List ReadingTerm) (g :
    List (ℕ × List Photon × List Bool)) : Bool :=
  Nat.beq g.length a.length &&
  ((a.zip g).all fun x =>
      injectiveB x.2.2.1 && (Nat.beq x.2.2.2.length x.1.2.length && (Nat.blt x.2.1 C.length &&
    permFactorsB (moveFactorsB x.2.2.1 x.2.2.2 x.1.2) (C.getD x.2.1 (0, [])).2))) &&
  (C.zipIdx.all fun x => Nat.beq x.1.1.den 1 && decide (x.1.1.num = coefficientSumB x.2 a g))

/-- The photons over the lines of a word as binary numbers: all of them are in `ms`, and at the end
no photon is open. -/
def scanWordB (ms : List ℕ) : ℕ → List Photon → Bool
  | _, [] => false
  | a, [i] => Nat.beq (Nat.xor a (2 ^ i.val)) 0
  | a, i :: j :: w =>
      ms.any (Nat.beq (Nat.xor a (2 ^ i.val))) && scanWordB ms (Nat.xor a (2 ^ i.val)) (j :: w)

/-- The external vertex is inside the word, and the numbers of mass insertions are at most 4. -/
def isPlacedB : ReadingFactor → Bool
  | .mass _ j => Nat.ble j 4
  | .vertex _ w p j k => (Nat.blt 0 p && Nat.blt p w.length) && (Nat.ble j 4 && Nat.ble k 4)

/-- **The conditions on a host whose lines have the photons `ms`**: each word closes only at its end
and has only lines of the host; places and powers are in their ranges; there are eight letters in
all, and each photon occurs; there is one Pauli vertex. -/
def fitsHostB (ms : List ℕ) (κ : ReadingTerm) : Bool :=
  (κ.2.all fun q => scanWordB ms 0 q.word && isPlacedB q) &&
  (Nat.beq (κ.2.map fun q => q.word.length).sum 8 &&
  (Nat.beq (κ.2.flatMap ReadingFactor.word |>.foldr (fun i a => Nat.lor (2 ^ i.val) a) 0) 15 &&
  Nat.beq (κ.2.countP ReadingFactor.isPauli) 1))

/-- The word comparison checks equality letter by letter. -/
private theorem eq_of_eqWordB : ∀ {v w : List Photon}, eqWordB v w = true → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: v, b :: w, h => by
    obtain ⟨hab, hvw⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ List.cons (Fin.ext (Nat.eq_of_beq_eq_true hab)) (eq_of_eqWordB hvw)

/-- The piece comparison checks its constructor and all its fields. -/
private theorem eq_of_eqFactorB {q r : ReadingFactor} (h : eqFactorB q r = true) : q = r := by
  cases q <;> cases r <;>
    simp only [eqFactorB, Bool.and_eq_true_iff, Nat.beq_eq, beq_iff_eq, Bool.false_eq_true] at h
  · obtain ⟨rfl, hw⟩ := h
    rw [eq_of_eqWordB hw]
  · obtain ⟨rfl, rfl, rfl, rfl, hw⟩ := h
    rw [eq_of_eqWordB hw]

/-- A successful erasure moves the erased piece to the front of the original list. -/
private theorem perm_of_eraseFactorB {q : ReadingFactor} {l rest : List ReadingFactor}
    (h : eraseFactorB q l = some rest) : (q :: rest).Perm l := by
  induction l generalizing rest with
  | nil => simp [eraseFactorB] at h
  | cons x l ih =>
    by_cases hx : eqFactorB q x = true
    · have hqx := eq_of_eqFactorB hx
      simp only [eraseFactorB, ite_eq_left hx, Option.some.injEq] at h
      subst x
      subst rest
      exact List.Perm.rfl
    · cases htail : eraseFactorB q l with
      | none => simp [eraseFactorB, hx, htail] at h
      | some tail =>
        simp only [eraseFactorB, ite_eq_right hx, htail, Option.map_some, Option.some.injEq] at h
        subst rest
        exact (List.Perm.swap x q tail).trans (List.Perm.cons x (ih htail))

/-- The permutation check erases each requested piece in turn. -/
private theorem perm_of_permFactorsB {a b : List ReadingFactor} (h : permFactorsB a b = true) :
    a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact List.Perm.nil
    | cons => simp [permFactorsB] at h
  | cons q a ih =>
    cases herase : eraseFactorB q b with
    | none => simp [permFactorsB, herase] at h
    | some rest =>
      have htail : permFactorsB a rest = true := by simpa only [permFactorsB, herase] using h
      exact (List.Perm.cons q (ih htail)).trans (perm_of_eraseFactorB herase)

/-- A finite check verifies injectivity for four names with a full bit mask. -/
private theorem names_four_injective :
    ∀ a b c d : Photon, injectiveB [a, b, c, d] = true → Function.Injective (photonNames [a, b, c,
        d]) := by
  decide

/-- Only lists of four names can pass the injectivity check. -/
private theorem injective_of_injectiveB {l : List Photon} (h : injectiveB l = true) :
    Function.Injective (photonNames l) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩ <;>
    simp only [injectiveB, Bool.false_eq_true] at h
  exact names_four_injective a b c d h

/-- The integer sum casts to the rational sum of coefficients sent to one destination. -/
private theorem coefficientSumB_eq (j : ℕ) (a : List (ℤ × List ReadingFactor))
    (g : List (ℕ × List Photon × List Bool)) :
    (coefficientSumB j a g : ℚ) =
      (((a.zip g).filter fun x => x.2.1 = j).map fun x => (x.1.1 : ℚ)).sum := by
  induction a generalizing g with
  | nil => simp [coefficientSumB]
  | cons x a ih =>
    cases g with
    | nil => simp [coefficientSumB]
    | cons y g =>
      have htail := ih g
      simp [coefficientSumB] at htail
      by_cases hy : y.1 = j <;> simp [coefficientSumB, hy, htail]

/-- A successful Boolean merge certifies the moves and the collected coefficients. -/
theorem merges_of_mergesB (a : List (ℤ × List ReadingFactor)) (C : List ReadingTerm)
    (g : List (ℕ × List Photon × List Bool)) (h : mergesB a C g = true) :
    Merges (a.map fun x => ((x.1 : ℚ), x.2)) C (g.map fun x => (x.1, photonNames x.2.1, x.2.2)) :=
        by
  simp only [mergesB, Bool.and_eq_true_iff, Nat.beq_eq, Nat.blt_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hmoves⟩, hcoeff⟩ := h
  unfold Merges
  rw [List.zip_map]
  refine ⟨by simpa only [List.length_map] using hlen, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hinj, hflags, hlt, hperm⟩ := hmoves y hy
    refine ⟨injective_of_injectiveB hinj, hflags, hlt, ?_⟩
    simpa only [List.getD_eq_getElem C (0, []) hlt, moveFactorsB, ReadingTerm.move, Prod.map] using
      perm_of_permFactorsB hperm
  · intro j hj
    have hmem : (C[j], j) ∈ C.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
    obtain ⟨hden, hnum⟩ := hcoeff _ hmem
    calc
      _ = (coefficientSumB j a g : ℚ) := by
        simpa only [List.filter_map, List.map_map, Function.comp_def, Prod.map] using
          (coefficientSumB_eq j a g).symm
      _ = C[j].1 := (congrArg (fun n : ℤ => (n : ℚ)) hnum).symm.trans
        (Rat.coe_int_num_of_den_eq_one hden)

/-- Apply the scanner's bit toggles to a list of endpoints. -/
private def scanMask (a : ℕ) (w : List Photon) : ℕ :=
  w.foldl (fun b i => Nat.xor b (2 ^ i.val)) a

/-- A toggle changes the parity of just the count of its own photon. -/
private theorem scanMask_bit (a : ℕ) (w : List Photon) (i : Photon) :
    (scanMask a w).testBit i.val = (a.testBit i.val ^^ (w.count i).testBit 0) := by
  induction w generalizing a with
  | nil => simp [scanMask]
  | cons b w ih =>
    change (scanMask (Nat.xor a (2 ^ b.val)) w).testBit i.val = _
    rw [ih]
    change ((a ^^^ 2 ^ b.val).testBit i.val ^^ (w.count i).testBit 0) = _
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : b = i
    · subst b
      rw [List.count_cons_self]
      have hflip : (w.count i + 1).testBit 0 = !(w.count i).testBit 0 := by
        simpa only [Nat.pow_zero, Nat.add_comm] using Nat.testBit_two_pow_add_eq (w.count i) 0
      simp only [decide_true, Bool.xor_assoc, Bool.true_xor, hflip]
    · have hv : b.val ≠ i.val := fun he => h (Fin.ext he)
      simp only [List.count_cons_of_ne h, hv, decide_false, Bool.xor_false]

/-- Toggling any of the four photon bits preserves the four-bit bound. -/
private theorem scanMask_lt (w : List Photon) (a : ℕ) (ha : a < 2 ^ 4) :
    scanMask a w < 2 ^ 4 := by
  induction w generalizing a with
  | nil => exact ha
  | cons b w ih =>
    apply ih
    exact Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) b.isLt)

/-- A successful scan closes the word and records every strictly interior prefix. -/
private theorem scanWordB_spec {ms : List ℕ} {a : ℕ} {w : List Photon} (h : scanWordB ms a w =
    true) :
    w ≠ [] ∧ scanMask a w = 0 ∧
      ∀ j, 0 < j → j < w.length → scanMask a (w.take j) ∈ ms := by
  induction w generalizing a with
  | nil => simp [scanWordB] at h
  | cons b w ih =>
    cases w with
    | nil =>
      refine ⟨by simp, ?_, ?_⟩
      · simpa [scanWordB, scanMask] using h
      · intro j hj hlen
        simp at hlen
        omega
    | cons c w =>
      obtain ⟨hm, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨_, hclose, hpref⟩ := ih hs
      obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp hm
      have hb : Nat.xor a (2 ^ b.val) ∈ ms := by simpa [← Nat.eq_of_beq_eq_true heq] using hm
      refine ⟨by simp, hclose, ?_⟩
      intro j hj hlen
      cases j with
      | zero => omega
      | succ j =>
        by_cases hz : j = 0
        · subst j
          exact hb
        · exact hpref j (by omega) (by simpa only [List.length_cons,
            Nat.succ_lt_succ_iff] using hlen)

/-- With no photons open at either end, all endpoint counts are even. -/
private theorem scan_counts_even {w : List Photon} (h : scanMask 0 w = 0) (i : Photon) :
    w.count i % 2 = 0 := by
  apply (Nat.mod_two_eq_zero_iff_testBit_zero).mpr
  simpa only [Nat.zero_testBit, Bool.false_xor] using (scanMask_bit 0 w i).symm.trans
    (congrArg (fun m => m.testBit i.val) h)

/-- The bits in the union of singleton masks record occurrence in the list. -/
private theorem occurs_bit (w : List Photon) (i : Photon) :
    (w.foldr (fun b a => Nat.lor (2 ^ b.val) a) 0).testBit i.val = true ↔ i ∈ w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    change ((2 ^ b.val ||| w.foldr (fun c a => Nat.lor (2 ^ c.val) a) 0).testBit i.val = true) ↔ _
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [Fin.ext_iff, eq_comm (a := i.val)]

/-- The four possible photon counts partition the list. -/
private theorem count_four (w : List Photon) :
    w.count 0 + w.count 1 + w.count 2 + w.count 3 = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
    rcases hb with rfl | rfl | rfl | rfl <;>
      norm_num [List.count_cons, beq_iff_eq, Fin.ext_iff] <;> omega

/-- The counts of a photon across closed factors have even sum. -/
private theorem even_total_count (l : List ReadingFactor) (i : Photon)
    (h : ∀ x ∈ l, scanMask 0 x.word = 0) :
    (l.flatMap ReadingFactor.word).count i % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.count_append]
    have hx := scan_counts_even (h x (by simp)) i
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Eight endpoints, with all four photon names present in closed words, give two per name. -/
private theorem total_count_two (l : List ReadingFactor)
    (hclose : ∀ x ∈ l, scanMask 0 x.word = 0) (hlen : (l.map fun x => x.word.length).sum = 8)
    (hnames : (l.flatMap ReadingFactor.word).foldr (fun i a => Nat.lor (2 ^ i.val) a) 0 = 15)
    (i : Photon) : (l.flatMap ReadingFactor.word).count i = 2 := by
  let w := l.flatMap ReadingFactor.word
  change w.count i = 2
  have hlength : w.length = 8 := by simpa only [w, List.length_flatMap,
      Function.comp_def] using hlen
  have hsum := count_four w
  rw [hlength] at hsum
  have hpos (j : Photon) : 0 < w.count j := by
    rw [List.count_pos_iff, ← occurs_bit, hnames]
    exact (Nat.testBit_two_pow_sub_one 4 j.val).trans (decide_eq_true j.isLt)
  have heven (j : Photon) : w.count j % 2 = 0 := even_total_count l j hclose
  have hb : w.count 0 = 2 ∧ w.count 1 = 2 ∧ w.count 2 = 2 ∧ w.count 3 = 2 := by
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    have h3 := hpos 3
    have e0 := heven 0
    have e1 := heven 1
    have e2 := heven 2
    have e3 := heven 3
    omega
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl <;> tauto

/-- A photon in a closed factor uses both of its endpoints in that factor. -/
private theorem factor_count (l : List ReadingFactor) (i : Photon) {x : ReadingFactor} (hx : x ∈ l)
    (hclose : scanMask 0 x.word = 0) (htotal : (l.flatMap ReadingFactor.word).count i = 2) :
    x.word.count i = if i ∈ x.word then 2 else 0 := by
  by_cases hm : i ∈ x.word
  · have hle : x.word.count i ≤ (l.flatMap ReadingFactor.word).count i := by
      rw [List.count_flatMap]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := List.count i ∘ ReadingFactor.word) hx)
    have hpos := List.count_pos_iff.mpr hm
    have heven := scan_counts_even hclose i
    rw [ite_eq_left hm]
    omega
  · rw [ite_eq_right hm, List.count_eq_zero_of_not_mem hm]

/-- The two endpoints therefore contribute a single piece to the term's occurrence count. -/
private theorem photon_once (l : List ReadingFactor) (i : Photon)
    (h : ∀ x ∈ l, x.word.count i = if i ∈ x.word then 2 else 0)
    (htotal : (l.flatMap ReadingFactor.word).count i = 2) :
    (l.map fun x => if i ∈ x.word then 1 else 0).sum = 1 := by
  have hmap :
      l.map (List.count i ∘ ReadingFactor.word) = l.map (fun x => 2 *
          if i ∈ x.word then 1 else 0) := by
    apply List.map_congr_left
    intro x hx
    change x.word.count i = _
    rw [h x hx]
    split <;> rfl
  rw [List.count_flatMap, hmap, List.sum_map_mul_left] at htotal
  omega

/-- A nonzero mask reached by the scan records exactly the singly seen photons. -/
private theorem scan_prefix_cover {n : ℕ} {mask : Fin n → Finset Photon} {ms : List ℕ} {w :
    List Photon}
    (hm : ∀ m ∈ ms, m ≠ 0 ∧ ∃ j, mask j = Finset.univ.filter fun i : Photon => m.testBit i.val)
    (hcount : ∀ i, w.count i ≤ 2) {j : ℕ}
    (hj : scanMask 0 (w.take j) ∈ ms) :
    ∃ k, (mask k).Nonempty ∧ mask k = Finset.univ.filter fun i : Photon => (w.take j).count i = 1 :=
        by
  let a := scanMask 0 (w.take j)
  obtain ⟨hnz, k, hk⟩ := hm a hj
  refine ⟨k, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero hnz
    have hb4 : b < 4 := by
      by_contra h
      have ha := scanMask_lt (w.take j) 0 (by decide)
      have hbnd : a < 2 ^ b := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hbnd).symm.trans hb)
    exact ⟨⟨b, hb4⟩, by simpa only [hk, Finset.mem_filter, Finset.mem_univ, true_and] using hb⟩
  · rw [hk]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, scanMask_bit, Nat.zero_testBit,
      Bool.false_xor, Nat.mod_two_eq_one_iff_testBit_zero.symm]
    have hle : (w.take j).count i ≤ 2 :=
      (List.take_sublist j w).count_le i |>.trans (hcount i)
    omega

/-- A scanned word with two ends per occurring photon and covered prefixes is proper. -/
private theorem proper_of_prefixes {n : ℕ} {mask : Fin n → Finset Photon} {w : List Photon}
    (hw : w ≠ []) (hc : ∀ i, w.count i = if i ∈ w then 2 else 0)
    (hp : ∀ j, 0 < j → j < w.length →
      ∃ k, (mask k).Nonempty ∧ mask k = Finset.univ.filter fun i : Photon => (w.take j).count i =
          1) :
    IsIrreducibleWord w.toFinset w := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · cases w with
    | nil => contradiction
    | cons i w => exact ⟨i, by simp⟩
  · intro i hi
    rw [List.mem_toFinset] at hi
    rw [hc, ite_eq_left hi]
  · intro j hj hlt
    obtain ⟨k, ⟨i, hi⟩, heq⟩ := hp j hj hlt
    rw [heq, Finset.mem_filter] at hi
    have hmem : i ∈ w.take j := List.count_pos_iff.mp (by rw [hi.2]; decide)
    exact ⟨i, List.mem_toFinset.mpr (List.mem_of_mem_take hmem), hi.2⟩

/-- The place test supplies the range checks in `Fine`. -/
private theorem isProper_of_isPlacedB {x : ReadingFactor} (hw :
    IsIrreducibleWord x.word.toFinset x.word)
    (h : isPlacedB x = true) : x.IsProper := by
  cases x <;> exact ⟨hw, by simpa [isPlacedB, and_assoc] using h⟩

/-! ### Covers of decorated words -/

/-- Read a photon name, skipping probe, unit and kick points. -/
private def photonName : Point 4 → Option Photon
  | .photon i => some i
  | _ => none

/-- Erasing the auxiliary points preserves every photon count. -/
private theorem count_photon (v : List (Point 4)) (i : Photon) :
    v.count (.photon i) = (v.filterMap photonName).count i := by
  rw [List.count_filterMap, List.count_eq_countP]
  apply List.countP_congr
  intro x _
  cases x <;> simp [photonName]

/-- A word with the mapped head of a nonempty list is nonempty. -/
private theorem ne_nil_of_head_map {α β : Type*} {v : List α} {u : List β} {f : α → β}
    (h : u.head? = v.head?.map f) (hv : v ≠ []) : u ≠ [] := by
  intro hu
  simp [hu, List.head?_eq_some_head hv] at h

/-- The unit insertions preserve the names and the first point, and respect the last-point flag. -/
private theorem units_spec (last : Bool) (v : List (Option Photon)) (n : ℕ) {u : List (Point 4)}
    (hu : u ∈ unitWords last v n) :
    u.filterMap photonName = v.filterMap id ∧ u.head? = v.head?.map Point.ofMark ∧
      (last = true → u.getLast? = v.getLast?.map Point.ofMark) := by
  induction v generalizing n u with
  | nil =>
    simp only [unitWords] at hu
    split at hu <;> simp_all
  | cons a v ih =>
    simp only [unitWords] at hu
    split at hu
    · rename_i hlast
      have hv : v = [] := by simpa using (Bool.and_eq_true_iff.mp hlast).2
      subst v
      split at hu
      · obtain rfl := List.mem_singleton.mp hu
        cases a <;> simp [Point.ofMark, photonName]
      · simp at hu
    · rename_i hlast
      obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hm
      obtain ⟨hproj, hhead, hend⟩ := ih _ hu'
      refine ⟨?_, rfl, ?_⟩
      · have hunits : (List.replicate m Point.unit).filterMap photonName = [] :=
          List.filterMap_replicate_of_none rfl
        cases a <;> simp [List.filterMap_cons, Point.ofMark, photonName, hunits, hproj]
      · intro hb
        have hv : v ≠ [] := by
          intro hnil
          simp [hb, hnil] at hlast
        have hu' : u' ≠ [] := ne_nil_of_head_map hhead hv
        change ((Point.ofMark a :: List.replicate m Point.unit) ++ u').getLast? = _
        rw [List.getLast?_append_of_ne_nil _ hu', hend hb, List.getLast?_cons_of_ne_nil hv]

/-- A spread with a positive split keeps the photon sequence and its outer points. -/
private theorem spreads_spec {v : List (Option Photon)} {p j k : ℕ} {u : List (Point 4)}
    (hp : 0 < p) (hu : u ∈ insertedWords v p j k) :
    u.filterMap photonName = v.filterMap id ∧ u.head? = v.head?.map Point.ofMark ∧
      u.getLast? = v.getLast?.map Point.ofMark := by
  by_cases hpv : p < v.length
  · simp only [insertedWords, hpv, ite_true] at hu
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    obtain ⟨haProj, haHead, _⟩ := units_spec false _ _ ha
    obtain ⟨hbProj, hbHead, hbLast⟩ := units_spec true _ _ hb
    have hv : v ≠ [] := by
      rintro rfl
      simp at hpv
    have htake : v.take p ≠ [] := by simp [hp.ne', hv]
    have hdrop : v.drop p ≠ [] := by simp [Nat.not_le.mpr hpv]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.filterMap_append, haProj, hbProj, ← List.filterMap_append, List.take_append_drop]
    · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head_map haHead htake), haHead,
        List.head?_take, ite_eq_right hp.ne']
    · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_head_map hbHead hdrop), hbLast rfl,
        List.getLast?_drop, ite_eq_right (Nat.not_le.mpr hpv)]
  · simp only [insertedWords, hpv, ite_false] at hu
    split at hu
    · obtain ⟨hproj, hhead, hend⟩ := units_spec true _ _ hu
      exact ⟨hproj, hhead, hend rfl⟩
    · simp at hu

/-- The decorated word has the same photons in order, with a photon at either end. -/
private def RealizesWord (v : List (Point 4)) (w : List Photon) : Prop :=
  v.filterMap photonName = w ∧ v.head? = w.head?.map Point.photon ∧
    v.getLast? = w.getLast?.map Point.photon

/-- A legal mark and a spread preserve the original word's photons and its endpoints. -/
private theorem spread_mark_realizes {w : List Photon} {p : Option ℕ} (hw : w ≠ [])
    (hp : IsPosition w p) {j k : ℕ} {v : List (Point 4)}
    (hv : v ∈ insertedWords (markedWord w p) (p.getD (markedWord w p).length) j k) :
    RealizesWord v w := by
  have hpos : 0 < p.getD (markedWord w p).length := by
    cases p with
    | none => simpa [markedWord] using List.length_pos_iff.mpr hw
    | some n => exact hp.1
  obtain ⟨hproj, hhead, hend⟩ := spreads_spec hpos hv
  have hmark : (markedWord w p).filterMap id = w := by
    cases p <;> simp [markedWord, List.filterMap_map, -List.map_take, -List.map_drop]
  have hends : (markedWord w p).head? = w.head?.map some ∧ (markedWord w p).getLast? =
      w.getLast?.map some := by
    cases p with
    | none => simp [markedWord]
    | some n =>
      obtain ⟨hn, hn'⟩ := hp
      constructor
      · simp [markedWord, List.head?_take, hn.ne', List.head?_eq_some_head hw]
      · have hd : ((w.drop n).map some) ≠ [] := by
          simp [List.drop_eq_nil_iff, Nat.not_le.mpr hn']
        rw [markedWord, List.getLast?_append_of_ne_nil _ hd, List.getLast?_map,
          List.getLast?_drop, ite_eq_right (Nat.not_le.mpr hn')]
  refine ⟨hproj.trans hmark, ?_, ?_⟩
  · rw [hhead, hends.1, Option.map_map]
    rfl
  · rw [hend, hends.2, Option.map_map]
    rfl

/-- Inserting at an in-range index splits a list into its prefix and suffix. -/
private theorem insertIdx_split {α : Type*} (v : List α) (x : α) {p : ℕ}
    (hp : p ≤ v.length) : v.insertIdx p x = v.take p ++ x :: v.drop p := by
  induction p generalizing v with
  | zero => simp
  | succ p ih =>
    cases v with
    | nil => simp at hp
    | cons a v => simpa using congrArg (List.cons a) (ih v (by simpa using hp))

/-- An interior kick preserves the photon sequence and both outer points. -/
private theorem realize_kick {v : List (Point 4)} {w : List Photon} (h : RealizesWord v w)
    {p : ℕ} (hp : 0 < p) (hlt : p < v.length) : RealizesWord (v.insertIdx p .transfer) w := by
  obtain ⟨hproj, hhead, hend⟩ := h
  have htake : v.take p ≠ [] := by
    have hv : v ≠ [] := by rintro rfl; simp at hlt
    simp [hp.ne', hv]
  have hdrop : v.drop p ≠ [] := by simp [Nat.not_le.mpr hlt]
  unfold RealizesWord
  rw [insertIdx_split v .transfer hlt.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filterMap_append, List.filterMap_cons_none (rfl : photonName .transfer = none),
      ← List.filterMap_append, List.take_append_drop, hproj]
  · rw [List.head?_append_of_ne_nil _ htake, List.head?_take, ite_eq_right hp.ne', hhead]
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hdrop,
      List.getLast?_drop, ite_eq_right (Nat.not_le.mpr hlt), hend]

/-- Every cut of a fine piece keeps the word's photons and starts and ends at photons. -/
private theorem cut_realizes {x : ReadingFactor} (h : x.IsProper) (hw : x.word ≠ [])
    {u : WeightedWord} (hu : u ∈ x.words) : RealizesWord u.2.2 x.word := by
  cases x with
  | mass w j =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact spread_mark_realizes (p := none) hw trivial hv
  | vertex mag w p j k =>
    obtain ⟨_, hp, hlt, _, _⟩ := h
    have hlegal : IsPosition w (some p) := ⟨hp, hlt⟩
    cases mag with
    | false =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact spread_mark_realizes hw hlegal hv
    | true =>
      obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
      have hv' := spread_mark_realizes hw hlegal hv
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv'
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
        have hg' := List.mem_range.mp hg
        unfold lineCount at hg'
        exact realize_kick hv' (Nat.succ_pos _) (by omega)

/-- Each decorated gap corresponds to a strictly interior prefix of the photon word. -/
private theorem fits_of_realizes {n : ℕ} {mask : Fin n → Finset Photon} {w : List Photon} {v :
    List (Point 4)}
    (hw : w ≠ []) (hv : RealizesWord v w)
    (hprefix : ∀ j, 0 < j → j < w.length →
      ∃ k, mask k = Finset.univ.filter fun i : Photon => (w.take j).count i = 1) :
    LinesIn mask v := by
  obtain ⟨hproj, hhead, hend⟩ := hv
  intro e he
  have helt : e + 1 < v.length := by unfold lineCount at he; omega
  let a := (v.take (e + 1)).filterMap photonName
  let b := (v.drop (e + 1)).filterMap photonName
  have hsplit : a ++ b = w := by
    dsimp [a, b]
    rw [← List.filterMap_append, List.take_append_drop, hproj]
  have ha : 0 < a.length := by
    apply List.length_pos_of_mem (a := w.head hw)
    refine List.mem_filterMap.mpr ⟨.photon (w.head hw), List.mem_of_head? ?_, rfl⟩
    simp [List.head?_take, hhead, List.head?_eq_some_head hw]
  have hb : 0 < b.length := by
    apply List.length_pos_of_mem (a := w.getLast hw)
    refine List.mem_filterMap.mpr ⟨.photon (w.getLast hw), List.mem_of_getLast? ?_, rfl⟩
    simp [List.getLast?_drop, Nat.not_le.mpr helt, hend, List.getLast?_eq_some_getLast hw]
  have hlen : a.length < w.length := by
    rw [← hsplit, List.length_append]
    omega
  have htake : w.take a.length = a := by rw [← hsplit, List.take_left]
  obtain ⟨k, hk⟩ := hprefix _ ha hlen
  refine ⟨k, ?_⟩
  rw [hk, htake]
  simp only [photonsOver, count_photon, a]

/-- The Boolean checks imply that a term is good for its host and has one Pauli vertex. -/
theorem fitsHost_of_fitsHostB {n : ℕ} (mask : Fin n → Finset Photon) (ms : List ℕ) (κ : ReadingTerm)
    (hm : ∀ m ∈ ms, m ≠ 0 ∧ ∃ j, mask j = Finset.univ.filter fun i : Photon => m.testBit i.val)
    (hg : fitsHostB ms κ = true) : κ.FitsHost mask ∧ κ.2.countP ReadingFactor.isPauli = 1 := by
  simp only [fitsHostB, Bool.and_eq_true, Nat.beq_eq] at hg
  obtain ⟨htest, hlen, hnames, hPauli⟩ := hg
  have tests (x : ReadingFactor) (hx : x ∈ κ.2) :
      scanWordB ms 0 x.word = true ∧ isPlacedB x = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp htest x hx)
  have scans (x : ReadingFactor) (hx : x ∈ κ.2) := scanWordB_spec (tests x hx).1
  have total (i : Photon) := total_count_two κ.2 (fun x hx => (scans x hx).2.1) hlen hnames i
  have counts (x : ReadingFactor) (hx : x ∈ κ.2) (i : Photon) :=
    factor_count κ.2 i hx (scans x hx).2.1 (total i)
  have prefixes (x : ReadingFactor) (hx : x ∈ κ.2) (j : ℕ) (hpos : 0 < j) (hlt :
      j < x.word.length) :
      ∃ k, (mask k).Nonempty ∧ mask k = Finset.univ.filter fun i : Photon =>
          (x.word.take j).count i = 1 := by
    have hbound (i : Photon) : x.word.count i ≤ 2 := by rw [counts x hx i]; split <;> decide
    exact scan_prefix_cover hm hbound ((scans x hx).2.2 j hpos hlt)
  have fine (x : ReadingFactor) (hx : x ∈ κ.2) : x.IsProper :=
    isProper_of_isPlacedB (proper_of_prefixes (scans x hx).1 (counts x hx) (prefixes x hx)) (tests x
        hx).2
  refine ⟨⟨fine, fun i => photon_once κ.2 i (fun x hx => counts x hx i) (total i), ?_⟩, hPauli⟩
  intro x hx u hu
  exact fits_of_realizes (scans x hx).1 (cut_realizes (fine x hx) (scans x hx).1 hu)
    (fun j hj hlt => (prefixes x hx j hj hlt).imp fun _ hk => hk.2)

end

end QED.FourLoop.GroupV.Word

end
