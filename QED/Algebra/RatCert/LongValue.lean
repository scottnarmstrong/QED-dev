/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Long
import Mathlib.Combinatorics.Colex

/-!
# Relations with long coefficients: the sum of the terms is the value of the record
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open scoped BigOperators

/-- Carrying a repeated power of two shortens its list of exponents. -/
private theorem carry_duplicate {l : List ℕ} (h : ¬ l.Nodup) :
    ∃ l' : List ℕ, l'.length < l.length ∧
      (l'.map (fun i => (2 : ℕ) ^ i)).sum = (l.map (fun i => (2 : ℕ) ^ i)).sum := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons a l ih =>
    by_cases ha : a ∈ l
    · refine ⟨(a + 1) :: l.erase a, ?_, ?_⟩
      · simp only [List.length_cons, List.length_erase_add_one ha, Nat.lt_succ_self]
      · have he := ((List.perm_cons_erase ha).map (fun i => (2 : ℕ) ^ i)).sum_eq
        simp only [List.map_cons, List.sum_cons] at he ⊢
        rw [he, pow_succ, Nat.mul_two, Nat.add_assoc]
    · obtain ⟨l', hlen, hsum⟩ := ih (fun hn => h (List.nodup_cons.mpr ⟨ha, hn⟩))
      refine ⟨a :: l', ?_, ?_⟩
      · simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hlen
      · simp only [List.map_cons, List.sum_cons, hsum]

/-- Distinct binary digits minimize the number of summands in a sum of powers of two. -/
private theorem binary_support (l : List ℕ) (s : Finset ℕ)
    (hs : (l.map (fun i => (2 : ℕ) ^ i)).sum = ∑ i ∈ s, (2 : ℕ) ^ i) :
    s.card ≤ l.length ∧ (s.card = l.length → l.toFinset = s ∧ l.Nodup) := by
  revert hs
  induction l using (measure (List.length : List ℕ → ℕ)).wf.induction with
  | h l ih =>
    intro hs
    by_cases hn : l.Nodup
    · have hset : l.toFinset = s :=
        Finset.geomSum_injective (Nat.le_refl 2) ((List.sum_toFinset _ hn).trans hs)
      have hcard : s.card = l.length := by
        rw [← hset, List.toFinset_card_of_nodup hn]
      exact ⟨hcard.le, fun _ => ⟨hset, hn⟩⟩
    · obtain ⟨l', hlen, hsum⟩ := carry_duplicate hn
      have hlt := (ih l' hlen (hsum.trans hs)).1.trans_lt hlen
      exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩

/-- The all-ones binary sum with the matching number of terms enumerates the range. -/
private theorem perm_range_of_power_sum {l : List ℕ} {n : ℕ} (hlen : l.length = n)
    (hsum : (l.map (fun i => (2 : ℕ) ^ i)).sum + 1 = 2 ^ n) :
    l.Perm (List.range n) := by
  have hgeom : (∑ i ∈ Finset.range n, (2 : ℕ) ^ i) = 2 ^ n - 1 := by
    simpa using Nat.geomSum_eq (Nat.le_refl 2) n
  have hs : (l.map (fun i => (2 : ℕ) ^ i)).sum = ∑ i ∈ Finset.range n, (2 : ℕ) ^ i := by
    rw [hgeom]
    omega
  have hcard : (Finset.range n).card = l.length := by rw [Finset.card_range, hlen]
  obtain ⟨hset, hn⟩ := (binary_support l (Finset.range n) hs).2 hcard
  exact List.perm_of_nodup_nodup_toFinset_eq hn List.nodup_range
    (by simpa only [List.toFinset_range] using hset)

/-- The count accumulator adds the number of terms to its initial value. -/
private theorem esC_eq_length_add (l : LongTerms) (a : ℕ) : longCount l a = l.list.length + a := by
  induction l with
  | z => simp [longCount, LongTerms.list]
  | c p f L l ih =>
    change Nat.succ (longCount l a) = (l.list.length + 1) + a
    rw [ih]
    omega

/-- The sum accumulator adds a power of two for each term index. -/
private theorem esS_eq_sum_add (l : LongTerms) (a : ℕ) :
    longFunctionSet l a = (l.list.map (fun u => (2 : ℕ) ^ u.1)).sum + a := by
  induction l with
  | z => simp [longFunctionSet, LongTerms.list]
  | c p f L l ih =>
    change 2 ^ p + longFunctionSet l a = (2 ^ p + (l.list.map (fun u => (2 : ℕ) ^ u.1)).sum) + a
    rw [ih, Nat.add_assoc]

/-- An accepted term uses the stored column of its function. -/
private theorem okEl_column {x K E p : ℕ} {f : Cofactor} {L : Label} (h : checkLongTerm x K E p f L
    = true) :
    columnAndPowers x p % 2 ^ 64 = L.key := by
  cases L
  simp only [checkLongTerm, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h
  exact h.2.2

/-- Acceptance of a term list gives the column equality at every term. -/
private theorem esA_columns {x K E : ℕ} {l : LongTerms} (h : longTermsMatch x K E l = true)
    (u : ℕ × Cofactor × Label) (hu : u ∈ l.list) : columnAndPowers x u.1 % 2 ^ 64 = u.2.2.key := by
  induction l with
  | z => simp [LongTerms.list] at hu
  | c p f L l ih =>
    change lazyAnd (checkLongTerm x K E p f L) (longTermsMatch x K E l) = true at h
    rw [lazyAnd_eq, Bool.and_eq_true] at h
    change u ∈ (p, f, L) :: l.list at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact okEl_column h.1
    · exact ih h.2 hu

/-- The acceptance check supplies the columns, term count and binary sum. -/
private theorem okLA_columns_and_count {r : LongRelation} (h : checkLongShape r = true) :
    (∀ u ∈ r.list, columnAndPowers r.V.x u.1 % 2 ^ 64 = u.2.2.key) ∧
    r.list.length = r.V.n ∧ (r.list.map (fun u => (2 : ℕ) ^ u.1)).sum + 1 = 2 ^ r.V.n := by
  rcases r with ⟨⟨N, B, x⟩, K, E, v, M, p, n⟩
  simp only [checkLongShape, lazyAnd_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨_, _, ⟨hp, hn⟩, hc, hs⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    change u ∈ p.list ++ n.list at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact esA_columns hp u hu
    · exact esA_columns hn u hu
  · change (p.list ++ n.list).length = N
    simpa only [esC_eq_length_add, Nat.add_zero, List.length_append] using hc
  · change ((p.list ++ n.list).map (fun u => (2 : ℕ) ^ u.1)).sum + 1 = 2 ^ N
    change longFunctionSet p (longFunctionSet n 0) + 1 = (2 : ℕ) ^ N at hs
    simpa only [esS_eq_sum_add, Nat.add_zero, List.map_append, List.sum_append] using hs

/-- An accepted long relation sums the stored functions with the matching column values. -/
theorem longValueSound : LongValueSound := by
  intro Fs r h J x y X hJ
  obtain ⟨hcol, hlen, hsum⟩ := okLA_columns_and_count h
  have hperm : (r.list.map Prod.fst).Perm (List.range r.V.n) :=
    perm_range_of_power_sum (by simpa only [List.length_map] using hlen)
      (by simpa only [List.map_map, Function.comp_def] using hsum)
  let F (p : ℕ) : ℂ := r.V.fn Fs x y p * J (columnAndPowers r.V.x p % 2 ^ 64)
  calc
    r.V.val Fs J x y = ∑ p ∈ Finset.range r.V.n, F p := rfl
    _ = ((List.range r.V.n).map F).sum := by
      rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    _ = ((r.list.map Prod.fst).map F).sum := (hperm.map F).sum_eq.symm
    _ = r.val Fs x y X := by
      rw [List.map_map, LongRelation.val]
      congr 1
      apply List.map_congr_left
      intro u hu
      change r.V.fn Fs x y u.1 * J (columnAndPowers r.V.x u.1 % 2 ^ 64) = r.V.fn Fs x y u.1 * X
          u.2.2
      rw [hcol u hu, hJ u hu]

end QED.Algebra.RatCert.Replay

end
