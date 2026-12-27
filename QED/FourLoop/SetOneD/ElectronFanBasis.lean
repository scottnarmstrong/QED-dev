/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFan
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lowest monomial on all rays of an ordering

* `exists_least`: a family of finite sets with the exchange property has a member that meets every
  set of a chain in the least possible number of points.
* `Fan.lowest`: a polynomial with the exchange property has one monomial that is of lowest order on
  all rays of an ordering of `N + 2` items. `basisStatement` is the case `N = 8`.
-/

@[expose] public section

open Finset QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Electron

/-- **A polynomial with the exchange property has a monomial of lowest order on all rays of an
ordering.** A statement, proved as `basisStatement` in this file. -/
def BasisStatement : Prop :=
  ∀ p : Poly, p ≠ [] → (∀ m ∈ p, m.1.length = 9) → exch p = true → ∀ σ : Equiv.Perm (Fin 10),
    ∃ m ∈ p, ∀ j : Fin 9, ∀ m' ∈ p, idot m.1 (bv (chainSet σ j)) ≤ idot m'.1 (bv (chainSet σ j))

namespace Fan

/-! ### Families with the exchange property -/

section Exchange

/-- The number of points of `A` for which `c` holds. -/
def cnt (A : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] : ℕ := ∑ i ∈ A, if c i then 1 else 0

/-- One point of `A` is replaced by one point of `B`. -/
def Exchange (L : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, ∀ i ∈ A, i ∉ B → ∃ j ∈ B, j ∉ A ∧ insert j (A.erase i) ∈ L

variable {L : Finset (Finset ℕ)}

theorem cnt_swap (c : ℕ → Prop) [DecidablePred c] {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A)
    (hj : j ∉ A) : cnt (insert j (A.erase i)) c + (if c i then 1 else 0) =
      cnt A c + if c j then 1 else 0 := by
  have h : j ∉ A.erase i := fun h => hj (mem_of_mem_erase h)
  rw [cnt, sum_insert h, add_assoc, sum_erase_add _ _ hi, add_comm]
  rfl

theorem card_swap {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∉ A) :
    (insert j (A.erase i)).card = A.card := by
  rw [card_insert_of_notMem fun h => hj (mem_of_mem_erase h), card_erase_add_one hi]

/-- All members have the same number of points. -/
theorem card_eq_of_exchange (hL : Exchange L) {A B : Finset ℕ} (hA : A ∈ L) (hB : B ∈ L) :
    A.card = B.card := by
  have h : ∀ (n : ℕ) (A : Finset ℕ), A ∈ L → ∀ B ∈ L, (A \ B).card = n → A.card ≤ B.card := by
    intro n
    induction n with
    | zero =>
      intro A _ B _ h
      exact card_le_card (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h))
    | succ n ih =>
      intro A hA B hB h
      obtain ⟨i, hi⟩ : (A \ B).Nonempty := card_pos.1 (by lia)
      obtain ⟨hiA, hiB⟩ := mem_sdiff.1 hi
      obtain ⟨j, hjB, hjA, hM⟩ := hL A hA B hB i hiA hiB
      rw [← card_swap hiA hjA]
      refine ih _ hM B hB ?_
      have e : insert j (A.erase i) \ B = (A \ B).erase i := by
        rw [insert_sdiff_of_mem _ hjB, erase_sdiff_comm]
      rw [e, card_erase_of_mem hi, h, Nat.add_sub_cancel]
  exact le_antisymm (h _ A hA B hB rfl) (h _ B hB A hA rfl)

/-- **One member of the family is lowest for all conditions of a chain.** -/
theorem exists_least {K : Type*} [Fintype K] (hne : L.Nonempty) (hL : Exchange L)
    (c : K → ℕ → Prop) [∀ k, DecidablePred (c k)]
    (hc : ∀ k l, (∀ i, c k i → c l i) ∨ ∀ i, c l i → c k i) :
    ∃ B ∈ L, ∀ k, ∀ A ∈ L, cnt B (c k) ≤ cnt A (c k) := by
  obtain ⟨B, hB, hmin⟩ := exists_min_image L (fun A => ∑ k, cnt A (c k)) hne
  refine ⟨B, hB, fun k => ?_⟩
  by_contra! hcon
  obtain ⟨A₀, hA₀, hlt₀⟩ := hcon
  obtain ⟨A, hA', hmax⟩ := exists_max_image (L.filter fun A => cnt A (c k) < cnt B (c k))
    (fun A => (A ∩ B).card) ⟨A₀, mem_filter.2 ⟨hA₀, hlt₀⟩⟩
  obtain ⟨hA, hlt⟩ := mem_filter.1 hA'
  by_cases h : ∃ j ∈ A, j ∉ B ∧ c k j
  · obtain ⟨j, hjA, hjB, hj⟩ := h
    obtain ⟨i, hiB, hiA, hM⟩ := hL A hA B hB j hjA hjB
    have h1 := cnt_swap (c k) hjA hiA
    have h2 : cnt (insert i (A.erase j)) (c k) < cnt B (c k) := by
      rw [ite_eq_left hj] at h1
      split at h1 <;> lia
    have h3 := hmax _ (mem_filter.2 ⟨hM, h2⟩)
    have e : insert i (A.erase j) ∩ B = insert i (A ∩ B) := by
      rw [insert_inter_of_mem hiB, erase_inter_comm, erase_eq_of_notMem hjB]
    rw [e, card_insert_of_notMem fun h => hiA (mem_inter.1 h).1] at h3
    lia
  · push Not at h
    obtain ⟨i, hiB, hiA, hi⟩ : ∃ i ∈ B, i ∉ A ∧ c k i := by
      by_contra! h'
      refine absurd hlt (not_lt.2 ?_)
      rw [cnt, cnt, ← sum_filter, ← sum_filter]
      refine sum_le_sum_of_subset fun i hi => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨by_contra fun h3 => h' i h1 h3 h2, h2⟩
    obtain ⟨j, hjA, hjB, hM⟩ := hL B hB A hA i hiB hiA
    have hj := h j hjA hjB
    refine absurd (hmin _ hM) (not_le.2 (sum_lt_sum (fun l _ => ?_) ⟨k, mem_univ _, ?_⟩))
    · have h1 := cnt_swap (c l) hiB hjB
      by_cases hl : c l j
      · have h2 : c l i := (hc k l).elim (fun h => h i hi) fun h => absurd (h j hl) hj
        rw [ite_eq_left hl, ite_eq_left h2] at h1
        lia
      · rw [ite_eq_right hl] at h1
        lia
    · have h1 := cnt_swap (c k) hiB hjB
      rw [ite_eq_left hi, ite_eq_right hj] at h1
      lia

end Exchange

/-! ### The supports of the monomials -/

/-- The variables of a monomial among the first `N`. -/
def vars (N : ℕ) (m : List ℕ) : Finset ℕ := (range N).filter fun i => m.getD i 0 = 1

theorem foldr_eq (l : List ℕ) : l.foldr (fun a s => 2 * s + a) 0 =
    ∑ i ∈ range l.length, l.getD i 0 * 2 ^ i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    refine congrArg (· + a) (sum_congr rfl fun i _ => ?_)
    ring

theorem idot_eq : ∀ (m : List ℕ) (v : List ℤ), m.length = v.length →
    idot m v = ∑ i ∈ range m.length, (m.getD i 0 : ℤ) * v.getD i 0 := by
  intro m
  induction m with
  | nil => intro v _; simp [idot]
  | cons a m ih =>
    intro v h
    cases v with
    | nil => simp at h
    | cons b v =>
      rw [idot, ih v (by simpa using h), List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

section Supports
variable {N : ℕ} {m : List ℕ}

theorem getD_le_one (hm : m.length = N + 1) (h : ∀ a ∈ m.take N, a ≤ 1) {i : ℕ} (hi : i < N) :
    m.getD i 0 ≤ 1 := by
  have h1 : i < (m.take N).length := by rw [List.length_take]; lia
  have h2 : i < m.length := by lia
  have := h _ (List.getElem_mem h1)
  rwa [List.getElem_take, ← List.getD_eq_getElem _ 0 h2] at this

theorem supp_eq (hm : m.length = N + 1) (h : ∀ a ∈ m.take N, a ≤ 1) :
    supp N m = ∑ i ∈ vars N m, 2 ^ i := by
  have hl : (m.take N).length = N := by rw [List.length_take]; lia
  rw [supp, foldr_eq, hl, vars, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have e : (m.take N).getD i 0 = m.getD i 0 := by simp [List.getD, hi]
  have := getD_le_one hm h hi
  rw [e]
  interval_cases m.getD i 0 <;> simp

/-- The order of a monomial on a ray. -/
theorem idot_bv (hm : m.length = N + 1) (h : ∀ a ∈ m.take N, a ≤ 1) (b : ℕ) :
    idot m (bv N b) = 2 * (cnt (vars N m) fun i => b.testBit i = true : ℕ) -
      2 * bit b (N + 1) * (vars N m).card + m.getD N 0 * (bit b (N + 1) - bit b N) := by
  rw [idot_eq m _ (hm.trans (length_bv N b).symm), hm, sum_range_succ, bv_last]
  congr 1
  rw [vars, cnt, sum_filter, card_filter, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have := getD_le_one hm h hi
  rw [bv_lt b hi, bit]
  interval_cases m.getD i 0 <;> split <;> simp [mul_sub]

/-- What `exch` says. -/
theorem exch_spec {p : Poly} (hlen : ∀ m ∈ p, m.1.length = N + 1) (h : exch N p = true) :
    (∀ m ∈ p, ∀ a ∈ m.1.take N, a ≤ 1) ∧
      (∀ m ∈ p, ∀ m' ∈ p, m.1.getD N 0 = m'.1.getD N 0) ∧
      Exchange (p.map fun m => vars N m.1).toFinset := by
  simp only [exch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_map, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.any_eq_true, List.contains_iff_mem, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.not_eq_false'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun m hm m' hm' => (h2 m hm).trans (h2 m' hm').symm, ?_⟩
  have tb (m) (hm : m ∈ p) (i : ℕ) : (supp N m.1).testBit i = true ↔ i ∈ vars N m.1 := by
    rw [supp_eq (hlen m hm) (h1 m hm), testBit_sum]
  intro A hA B hB i hiA hiB
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hA)
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
  have hi : i < N := mem_range.1 (mem_filter.1 hiA).1
  rcases h3 m hm m' hm' i hi with h | ⟨j, -, ⟨h4, h5⟩, m'', hm'', h6⟩
  · rcases h with h | h
    · exact absurd ((tb m hm i).2 hiA) (by rw [h]; exact Bool.false_ne_true)
    · exact absurd ((tb m' hm' i).1 h) hiB
  · have hjB := (tb m' hm' j).1 h4
    have hjA : j ∉ vars N m.1 := fun h => by
      rw [(tb m hm j).2 h] at h5
      exact absurd h5 (by decide)
    refine ⟨j, hjB, hjA, List.mem_toFinset.2 (List.mem_map.2 ⟨m'', hm'', ?_⟩)⟩
    refine geomSum_injective le_rfl ?_
    change ∑ k ∈ vars N m''.1, 2 ^ k = ∑ k ∈ insert j ((vars N m.1).erase i), 2 ^ k
    rw [← supp_eq (hlen _ hm'') (h1 _ hm''), h6, supp_eq (hlen m hm) (h1 m hm),
      sum_insert fun h => hjA (mem_of_mem_erase h), ← sum_erase_add _ _ hiA]
    lia

/-- A monomial that is of lowest order on the rays of all sets of a chain. -/
theorem exists_lowest {K : Type*} [Fintype K] {p : Poly} (hp : p ≠ [])
    (hlen : ∀ m ∈ p, m.1.length = N + 1) (h : exch N p = true) (b : K → ℕ)
    (hb : ∀ k l, (∀ i, (b k).testBit i = true → (b l).testBit i = true) ∨
      ∀ i, (b l).testBit i = true → (b k).testBit i = true) :
    ∃ m ∈ p, ∀ k, ∀ m' ∈ p, idot m.1 (bv N (b k)) ≤ idot m'.1 (bv N (b k)) := by
  obtain ⟨h1, h2, h3⟩ := exch_spec hlen h
  obtain ⟨m₀, hm₀⟩ := List.exists_mem_of_ne_nil p hp
  have mem {m} (hm : m ∈ p) : vars N m.1 ∈ (p.map fun m => vars N m.1).toFinset :=
    List.mem_toFinset.2 (List.mem_map_of_mem hm)
  have hne : (p.map fun m => vars N m.1).toFinset.Nonempty := ⟨vars N m₀.1, mem hm₀⟩
  obtain ⟨B, hB, hmin⟩ := exists_least hne h3 (fun k i => (b k).testBit i = true) hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hB)
  refine ⟨m, hm, fun k m' hm' => ?_⟩
  have hB' := mem hm'
  have a := Int.ofNat_le.2 (hmin k _ hB')
  rw [idot_bv (hlen m hm) (h1 m hm), idot_bv (hlen m' hm') (h1 m' hm'), h2 m hm m' hm',
    card_eq_of_exchange h3 hB hB']
  linarith

/-- **A polynomial with the exchange property has a monomial of lowest order on all rays of an
ordering**, for `N` parameters. -/
theorem lowest {p : Poly} (hp : p ≠ []) (hlen : ∀ m ∈ p, m.1.length = N + 1)
    (h : exch N p = true) (σ : Equiv.Perm (Fin (N + 2))) : ∃ m ∈ p, ∀ j : Fin (N + 1), ∀ m' ∈ p,
      idot m.1 (bv N (chainSet σ j)) ≤ idot m'.1 (bv N (chainSet σ j)) :=
  exists_lowest hp hlen h (chainSet σ) fun k l =>
    (le_total k l).imp (testBit_chain_mono σ) (testBit_chain_mono σ)

end Supports

end Fan

theorem basisStatement : BasisStatement := fun _ hp hlen h σ => Fan.lowest (N := 8) hp hlen h σ

end QED.FourLoop.QuenchedLoop.Electron
