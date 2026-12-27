/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LineCone
public import QED.DimReg.FacetFamily
public import QED.DimReg.SchwingerDil
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# The family of rows of a set of lines

The inequalities of `LineCone` give all fields of a `FacetFamily`, for any number of loop momenta
and any number of lines. The list of rows is the list of all rows with small entries that are
valid, so no table is needed.

There is one condition, `NonSplit`: a nonempty set of photons does not have the same number of
lines in each base. If it had, then the loop momenta of these photons would separate from the
others.

* `lineFamily`: **the family**;
* `NonSplit.of_height`: a sufficient condition for `NonSplit` with exchanges of single lines.
-/

@[expose] public section

open Matrix Finset QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.DimReg.LineCone

variable {L N M : ℕ} {u : Fin N → Fin L → ℝ} {Hv El : Fin N → Prop}
  {Phi : (Fin (L + 1) → Fin N) → Prop}

/-! ### Counting -/

theorem cnt_eq_sum (q : Fin M → Fin N) (S : Finset (Fin N)) :
    cnt q S = ∑ k, if q k ∈ S then 1 else 0 := card_filter _ _

theorem cnt_succAbove (q : Fin (M + 1) → Fin N) (j : Fin (M + 1)) (S : Finset (Fin N)) :
    cnt q S = (if q j ∈ S then 1 else 0) + cnt (q ∘ j.succAbove) S := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succAbove _ j]
  rfl

theorem cnt_cons (b : Fin M → Fin N) (i : Fin N) (S : Finset (Fin N)) :
    cnt (Fin.cons i b : Fin (M + 1) → Fin N) S = (if i ∈ S then 1 else 0) + cnt b S := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem cnt_le_card (q : Fin M → Fin N) (S : Finset (Fin N)) : cnt q S ≤ M :=
  (card_filter_le _ _).trans (by simp)

theorem one_le_cnt {q : Fin M → Fin N} {S : Finset (Fin N)} {k : Fin M} (h : q k ∈ S) :
    1 ≤ cnt q S := card_pos.2 ⟨k, mem_filter.2 ⟨mem_univ _, h⟩⟩

theorem cnt_union (q : Fin M → Fin N) {A E : Finset (Fin N)} (h : Disjoint A E) :
    cnt q (A ∪ E) = cnt q A + cnt q E := by
  simp only [cnt_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : q k ∈ A
  · simp [h1, disjoint_left.1 h h1]
  · simp [h1]

theorem sum_mul_cnt {R : Type*} [Semiring R] (q : Fin M → Fin N) (f : Fin N → R) :
    ∑ i, f i * (cnt q {i} : R) = ∑ k, f (q k) := by
  rw [← sum_fiberwise' univ q f]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, nsmul_eq_mul, cnt]
  simp only [mem_singleton]
  exact (Nat.cast_commute _ _).symm.eq

/-- The exponents of the product of the variables of a tuple. -/
def expL (q : Fin M → Fin N) : List ℕ := List.ofFn fun i => cnt q {i}

theorem expL_getD (q : Fin M → Fin N) (i : Fin N) : (expL q).getD i 0 = cnt q {i} := by
  rw [expL, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem mono_expL (q : Fin M → Fin N) (x : Fin N → ℝ) : mono (expL q) x = ∏ k, x (q k) := by
  rw [mono, ← prod_fiberwise' univ q x]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const, expL_getD, cnt]
  simp only [mem_singleton]

theorem sum_expL (q : Fin M → Fin N) : ∑ i : Fin N, (expL q).getD i 0 = M := by
  have h := sum_mul_cnt q (fun _ => (1 : ℕ))
  simp only [expL_getD]
  simpa using h

/-! ### Rows -/

/-- The row with the entries `r` and the last entry `e`. -/
def rowL (r : Fin N → ℤ) (e : ℤ) : List ℤ := rowOf N fun j => if h : j < N then r ⟨j, h⟩ else e

theorem rowL_getD (r : Fin N → ℤ) (e : ℤ) (i : Fin N) : (rowL r e).getD i 0 = r i := by
  have h := getD_rowOf (N := N) (fun j => if h : j < N then r ⟨j, h⟩ else e) i.castSucc
  rw [Fin.val_castSucc] at h
  exact h.trans (dite_eq_left i.2)

theorem rowL_getD_last (r : Fin N → ℤ) (e : ℤ) : (rowL r e).getD N 0 = e := by
  have h := getD_rowOf (N := N) (fun j => if h : j < N then r ⟨j, h⟩ else e) (Fin.last N)
  rw [Fin.val_last] at h
  exact h.trans (dite_eq_right (lt_irrefl N))

theorem rowNat_expL (r : Fin N → ℤ) (e : ℤ) (q : Fin M → Fin N) :
    rowNat N (rowL r e) (expL q) = ∑ k, r (q k) + e := by
  simp only [rowNat, rowL_getD, rowL_getD_last, expL_getD]
  rw [sum_mul_cnt]

theorem sum_ind (q : Fin M → Fin N) (S : Finset (Fin N)) (a : ℤ) :
    (∑ k, if q k ∈ S then a else 0) = a * cnt q S := by
  rw [cnt_eq_sum, Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun k _ => by split <;> simp

/-- The rows that a family may have: valid on all exponents, and not `0` on all of them. -/
structure Good (u : Fin N → Fin L → ℝ) (Phi : (Fin (L + 1) → Fin N) → Prop) (r : Fin N → ℤ)
    (e : ℤ) : Prop where
  base : ∀ b, IsBase u b → 0 ≤ ∑ k, r (b k) + e
  phi : ∀ q, Phi q → 0 ≤ ∑ k, r (q k) + e
  zero : e = 0 → (∀ i, 0 ≤ r i) ∧ ∃ i, 1 ≤ r i
  pos : (∃ b, IsBase u b ∧ 1 ≤ ∑ k, r (b k) + e) ∨ ∃ q, Phi q ∧ 1 ≤ ∑ k, r (q k) + e

/-- **The condition on the photons**: a nonempty set of photons does not have the same number of
lines in each base. -/
def NonSplit (u : Fin N → Fin L → ℝ) (Hv El : Fin N → Prop) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → (∀ i ∈ S, ¬ Hv i ∧ ¬ El i) →
    ∃ b b', IsBase u b ∧ IsBase u b' ∧ cnt b S < cnt b' S

/-- It is enough that each photon can be exchanged in a base for a line that is not a photon or
for a photon of smaller height. -/
theorem NonSplit.of_height (ht : Fin N → ℕ)
    (h : ∀ i, ¬ Hv i ∧ ¬ El i → ∃ (b : Fin L → Fin N) (k : Fin L) (j : Fin N), IsBase u b ∧
      b k = i ∧ IsBase u (Function.update b k j) ∧ ((Hv j ∨ El j) ∨ ht j < ht i)) :
    NonSplit u Hv El := by
  intro S hS hp
  obtain ⟨i, hi, hmin⟩ := exists_min_image S ht hS
  obtain ⟨b, k, j, hb, hk, hb', hj⟩ := h i (hp i hi)
  have hjS : j ∉ S := fun hjS => hj.elim
    (fun h => h.elim (hp j hjS).1 (hp j hjS).2) fun h => absurd (hmin j hjS) (not_le.2 h)
  refine ⟨_, b, hb', hb, ?_⟩
  rw [cnt_eq_sum, cnt_eq_sum]
  refine sum_lt_sum (fun l _ => ?_) ⟨k, mem_univ _, ?_⟩
  · by_cases hl : l = k
    · subst hl
      simp [hjS]
    · simp [Function.update_of_ne hl]
  · simp [hjS, hk, hi]

theorem IsBase.exists_mem {b : Fin L → Fin N} (hb : IsBase u b) {i : Fin N} (hi : u i ≠ 0) :
    ∃ b' k, IsBase u b' ∧ b' k = i := by
  obtain ⟨a, ha, h⟩ := hb.exists_coeff i
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h0
    exact hi (by rw [ha]; simp [h0])
  exact ⟨_, k, h k hk, Function.update_self ..⟩

theorem good_total (h0 : ∃ b, IsBase u b) :
    Good u Phi (fun _ => -1) (L + 1) where
  base b _ := by simp
  phi q _ := by simp
  zero h := by omega
  pos := by
    obtain ⟨b, hb⟩ := h0
    exact .inl ⟨b, hb, by simp⟩

theorem good_single (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0) (i : Fin N) :
    Good u Phi (fun j => if j ∈ ({i} : Finset (Fin N)) then 1 else 0) 0 where
  base b _ := by rw [sum_ind]; positivity
  phi q _ := by rw [sum_ind]; positivity
  zero _ := ⟨fun j => by split <;> simp, i, by simp⟩
  pos := by
    obtain ⟨b, hb⟩ := h0
    obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (hu i)
    refine .inl ⟨b', hb', ?_⟩
    rw [sum_ind]
    have := one_le_cnt (q := b') (S := {i}) (k := k) (by simp [hk])
    omega

theorem good_lower (hK : Kinds u Hv El Phi) (hu : ∀ i, u i ≠ 0) (hS : NonSplit u Hv El)
    {S : Finset (Fin N)} (hne : S.Nonempty) {b : Fin L → Fin N} (hb : IsBase u b)
    (hmin : ∀ b', IsBase u b' → cnt b S ≤ cnt b' S) :
    Good u Phi (fun j => if j ∈ S then 1 else 0) (-(cnt b S : ℤ)) where
  base b' hb' := by
    rw [sum_ind]
    have := hmin b' hb'
    omega
  phi q hq := by
    rw [sum_ind]
    obtain ⟨j, hj, -⟩ := hK.only q hq
    have h1 := hmin _ hj
    have h2 := cnt_succAbove q j S
    omega
  zero _ := ⟨fun j => by split <;> simp, hne.imp fun i hi => by simp [hi]⟩
  pos := by
    simp only [sum_ind]
    by_cases hp : ∀ i ∈ S, ¬ Hv i ∧ ¬ El i
    · obtain ⟨b₁, b₂, h1, h2, h3⟩ := hS S hne hp
      refine .inl ⟨b₂, h2, ?_⟩
      have := hmin b₁ h1
      omega
    · push Not at hp
      obtain ⟨i, hi, hi'⟩ := hp
      obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (hu i)
      have h1 := hmin b' hb'
      have h2 := cnt_cons b' i S
      rw [ite_eq_left hi] at h2
      refine .inr ⟨Fin.cons i b', ?_, by omega⟩
      by_cases hh : Hv i
      · exact hK.heavy b' hb' i hh
      · have h3 := hK.shell b' hb' k (by rw [hk]; exact hi' hh)
        rwa [hk] at h3

theorem good_upper (hK : Kinds u Hv El Phi) (hu : ∀ i, u i ≠ 0) (hS : NonSplit u Hv El)
    {A E : Finset (Fin N)} (hA : ∀ i ∈ A, ¬ Hv i ∧ ¬ El i) (hE : ∀ i ∈ E, El i)
    (hne : (A ∪ E).Nonempty) {b : Fin L → Fin N} (hb : IsBase u b)
    (hmax : ∀ b', IsBase u b' → cnt b' (A ∪ E) ≤ cnt b (A ∪ E)) :
    Good u Phi (fun j => (if j ∈ A then -2 else 0) + if j ∈ E then -1 else 0)
      (2 * cnt b (A ∪ E)) := by
  have hd : Disjoint A E := disjoint_left.2 fun i h1 h2 => (hA i h1).2 (hE i h2)
  have hs {M : ℕ} (q : Fin M → Fin N) :
      ∑ k, ((if q k ∈ A then -2 else 0) + if q k ∈ E then (-1 : ℤ) else 0) =
        -2 * cnt q A + -1 * cnt q E := by
    rw [sum_add_distrib, sum_ind, sum_ind]
  have h1 (b' : Fin L → Fin N) (h : IsBase u b') : cnt b' A + cnt b' E ≤ cnt b (A ∪ E) := by
    rw [← cnt_union b' hd]
    exact hmax b' h
  refine ⟨fun b' hb' => ?_, fun q hq => ?_, fun h => ?_, ?_⟩
  · rw [hs]
    have := h1 b' hb'
    omega
  · rw [hs]
    obtain ⟨j, hj, h2⟩ := hK.only q hq
    have h3 := h1 _ hj
    have hA' := cnt_succAbove q j A
    have hE' := cnt_succAbove q j E
    rcases h2 with h2 | ⟨h2, j', hj', h4, h5⟩
    · rw [ite_eq_right fun h => (hA _ h).1 h2] at hA'
      rw [ite_eq_right fun h => hK.disj _ h2 (hE _ h)] at hE'
      omega
    · rw [ite_eq_right fun h => (hA _ h).2 h2] at hA'
      have h6 := h1 _ h4
      have hA₁ := cnt_succAbove q j' A
      have hE₁ := cnt_succAbove q j' E
      rw [ite_eq_right fun h => (hA _ h).2 h5] at hA₁
      by_cases h7 : q j' ∈ E
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj'
        have h8 := one_le_cnt (q := q ∘ j.succAbove) (S := E) (k := k) (by simpa [hk] using h7)
        have h9 : (if q j ∈ E then 1 else 0) ≤ 1 := by split <;> simp
        omega
      · rw [ite_eq_right h7] at hE₁
        omega
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (hu i)
    have h2 := hmax b' hb'
    have h3 := one_le_cnt (q := b') (S := A ∪ E) (k := k) (by rwa [hk])
    omega
  · simp only [hs]
    rcases E.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [union_empty] at *
      obtain ⟨b₁, b₂, h2, h3, h4⟩ := hS A hne hA
      have h5 := hmax b₂ h3
      have h6 : cnt b₁ ∅ = 0 := by simp [cnt]
      exact .inl ⟨b₁, h2, by omega⟩
    · obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (hu i)
      have h2 := h1 b' hb'
      have h3 := one_le_cnt (q := b') (S := E) (k := k) (by rwa [hk])
      exact .inl ⟨b', hb', by omega⟩

/-! ### The lists -/

open Classical in
/-- The exponents of the first polynomial. -/
noncomputable def termsU (u : Fin N → Fin L → ℝ) : Finset (List ℕ) :=
  (univ.filter (IsBase u)).image expL

open Classical in
/-- The exponents of the second polynomial. -/
noncomputable def termsPhi (Phi : (Fin (L + 1) → Fin N) → Prop) : Finset (List ℕ) :=
  (univ.filter Phi).image expL

theorem mem_termsU {a : List ℕ} : a ∈ termsU u ↔ ∃ b, IsBase u b ∧ expL b = a := by
  simp [termsU]

theorem mem_termsPhi {a : List ℕ} : a ∈ termsPhi Phi ↔ ∃ q, Phi q ∧ expL q = a := by
  simp [termsPhi]

/-- A set of exponents as a list of terms. -/
noncomputable def toN (T : Finset (List ℕ)) : NPoly := T.toList.map fun a => (a, 1)

theorem mem_toN {T : Finset (List ℕ)} {t : List ℕ × ℕ} : t ∈ toN T ↔ t.1 ∈ T ∧ t.2 = 1 := by
  rcases t with ⟨a, n⟩
  simp [toN, eq_comm]

/-- All exponents. -/
noncomputable def allG (u : Fin N → Fin L → ℝ) (Phi : (Fin (L + 1) → Fin N) → Prop) : NPoly :=
  toN (termsU u) ++ toN (termsPhi Phi)

theorem mem_allG {t : List ℕ × ℕ} : t ∈ allG u Phi ↔
    ((∃ b, IsBase u b ∧ expL b = t.1) ∨ ∃ q, Phi q ∧ expL q = t.1) ∧ t.2 = 1 := by
  rw [allG, List.mem_append, mem_toN, mem_toN, mem_termsU, mem_termsPhi, or_and_right]

open Classical in
/-- All good rows with small entries. -/
noncomputable def allRows (u : Fin N → Fin L → ℝ) (Phi : (Fin (L + 1) → Fin N) → Prop) :
    List (List ℤ) :=
  (((Fintype.piFinset fun _ : Fin N => Icc (-3 : ℤ) 1) ×ˢ
    Icc (-(2 * L + 2) : ℤ) (2 * L + 2)).filter fun p => Good u Phi p.1 p.2).toList.map
      fun p => rowL p.1 p.2

theorem mem_allRows {a : List ℤ} : a ∈ allRows u Phi ↔ ∃ (r : Fin N → ℤ) (e : ℤ),
    ((∀ i, -3 ≤ r i ∧ r i ≤ 1) ∧ -(2 * L + 2 : ℤ) ≤ e ∧ e ≤ 2 * L + 2) ∧
      Good u Phi r e ∧ rowL r e = a := by
  simp [allRows, Fintype.mem_piFinset, and_assoc]

theorem sum_rowNat (a : List ℤ) (G : NPoly) :
    ∑ i : Fin N, a.getD i 0 * ((G.map fun t => t.1.getD i 0).sum : ℕ) + a.getD N 0 * G.length =
      (G.map fun t => rowNat N a t.1).sum := by
  induction G with
  | nil => simp
  | cons t G ih =>
    rw [List.map_cons, List.sum_cons, ← ih, rowNat]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      mul_add, sum_add_distrib]
    ring

theorem rows_bounds (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0)
    (hS : NonSplit u Hv El) {y : Fin N → ℝ}
    (h : ∀ (r : Fin N → ℤ) (e : ℤ), ((∀ i, -3 ≤ r i ∧ r i ≤ 1) ∧
        -(2 * L + 2 : ℤ) ≤ e ∧ e ≤ 2 * L + 2) →
      Good u Phi r e → 0 ≤ ∑ i, (r i : ℝ) * y i + (e : ℝ)) : Bounds u Hv El y where
  total := by
    have h1 := h _ _ ⟨fun i => by norm_num, by omega, by omega⟩ (good_total h0)
    push_cast at h1
    simp only [neg_mul, one_mul, sum_neg_distrib] at h1
    linarith
  lower S m hm := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨b, hb⟩ := h0
      have h1 := hm b hb
      have h2 : cnt b ∅ = 0 := by simp [cnt]
      rw [sum_empty]
      exact_mod_cast h1.trans h2.le
    obtain ⟨b, hb, hmin⟩ := (Set.toFinite {b | IsBase u b}).exists_minimalFor
      (fun b => cnt b S) _ h0
    have h1 := cnt_le_card b S
    have h2 := h _ _ ⟨fun i => by split <;> norm_num, by omega, by omega⟩
      (good_lower hK hu hS hne hb fun b' h => (le_total _ _).elim id fun h' => hmin h h')
    have h3 : (m : ℝ) ≤ cnt b S := by exact_mod_cast hm b hb
    push_cast at h2
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at h2
    linarith
  upper A E m hA hE hm := by
    rcases (A ∪ E).eq_empty_or_nonempty with he | hne
    · rw [union_eq_empty] at he
      rw [he.1, he.2]
      simp
    obtain ⟨b, hb, hmax⟩ := (Set.toFinite {b | IsBase u b}).exists_maximalFor
      (fun b => cnt b (A ∪ E)) _ h0
    have h1 := cnt_le_card b (A ∪ E)
    have h2 := h _ _ ⟨fun i => by split <;> split <;> norm_num, by omega, by omega⟩
      (good_upper hK hu hS hA hE hne hb fun b' h => (le_total _ _).elim id fun h' => hmax h h')
    have h3 : (cnt b (A ∪ E) : ℝ) ≤ m := by exact_mod_cast hm b hb
    push_cast at h2
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_mem, univ_inter,
      ← mul_sum] at h2
    linarith

/-- The terms generate the cone of the rows. -/
theorem complete_aux (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0)
    (hS : NonSplit u Hv El) (y : Fin N → ℝ) (s : ℝ)
    (h : ∀ a ∈ allRows u Phi, 0 ≤ ∑ i : Fin N, (a.getD i 0 : ℝ) * y i + (a.getD N 0 : ℝ) * s) :
    ∃ t : Fin (allG u Phi).length → ℝ, (∀ j, 0 ≤ t j) ∧
      (∀ i : Fin N, y i = ∑ j, t j * (((allG u Phi).get j).1.getD i 0 : ℝ)) ∧ s = ∑ j, t j := by
  classical
  have h' (r : Fin N → ℤ) (e : ℤ)
      (hr : (∀ i, -3 ≤ r i ∧ r i ≤ 1) ∧ -(2 * L + 2 : ℤ) ≤ e ∧ e ≤ 2 * L + 2)
      (hg : Good u Phi r e) : 0 ≤ ∑ i, (r i : ℝ) * y i + (e : ℝ) * s := by
    have h1 := h _ (mem_allRows.2 ⟨r, e, hr, hg, rfl⟩)
    simpa only [rowL_getD, rowL_getD_last] using h1
  have hy (i : Fin N) : 0 ≤ y i := by
    have h1 := h' _ _ ⟨fun j => by split <;> norm_num, by omega, by omega⟩
      (good_single h0 hu i)
    simpa using h1
  have ht := h' _ _ ⟨fun i => by norm_num, by omega, by omega⟩ (good_total h0)
  push_cast at ht
  simp only [neg_mul, one_mul, sum_neg_distrib] at ht
  have hsum : 0 ≤ ∑ i, y i := sum_nonneg fun i _ => hy i
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hs : 0 ≤ s := by
    by_contra! hs
    have := mul_neg_of_pos_of_neg hL hs
    linarith
  rcases hs.eq_or_lt with rfl | hs
  · have h1 : ∑ i, y i = 0 := le_antisymm (by linarith) hsum
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => hy i).1 h1
    exact ⟨0, fun _ => le_rfl, fun i => by simp [h2 i (mem_univ i)], by simp⟩
  have hB : Bounds u Hv El fun i => y i / s := rows_bounds hK h0 hu hS fun r e hr hg => by
    have h1 := div_nonneg (h' r e hr hg) hs.le
    rw [add_div, mul_div_cancel_right₀ _ hs.ne', sum_div] at h1
    simp only [mul_div_assoc] at h1
    exact h1
  let f (j : Fin (allG u Phi).length) (i : Fin N) : ℝ := (((allG u Phi).get j).1.getD i 0 : ℝ)
  have hf {M : ℕ} (q : Fin M → Fin N) (hq : (expL q, 1) ∈ allG u Phi) (c : Fin N → ℝ) :
      ∃ a ∈ Set.range f, ∑ i, c i * a i = ∑ k, c (q k) := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hq
    refine ⟨_, ⟨j, rfl⟩, ?_⟩
    simp only [f, hj, expL_getD]
    exact sum_mul_cnt q c
  have hmem := mem_convexHull_of_forall (Set.finite_range f) (y := fun i => y i / s) fun c => by
    rcases hK.exists_le hB h0 c with ⟨b, hb, h1⟩ | ⟨q, hq, h1⟩
    · obtain ⟨a, ha, h2⟩ := hf b (mem_allG.2 ⟨.inl ⟨b, hb, rfl⟩, rfl⟩) c
      exact ⟨a, ha, h2.trans_le h1⟩
    · obtain ⟨a, ha, h2⟩ := hf q (mem_allG.2 ⟨.inr ⟨q, hq, rfl⟩, rfl⟩) c
      exact ⟨a, ha, h2.trans_le h1⟩
  obtain ⟨ι, _, w, z, hw, hw1, hz, hy'⟩ := mem_convexHull_iff_exists_fintype.1 hmem
  choose J hJ using hz
  refine ⟨fun j => s * ∑ i with J i = j, w i,
    fun j => mul_nonneg hs.le (sum_nonneg fun i _ => hw i), fun i => ?_, ?_⟩
  · have h1 := congrFun hy' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ k, w k * z k i = ∑ j, (∑ k with J k = j, w k) * f j i := by
      rw [← sum_fiberwise univ J fun k => w k * z k i]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun k hk => by rw [← hJ k, (mem_filter.1 hk).2]
    rw [h2, eq_div_iff hs.ne'] at h1
    rw [← h1, sum_mul]
    exact sum_congr rfl fun j _ => by simp only [f]; ring
  · rw [← mul_sum, sum_fiberwise, hw1, mul_one]

theorem exists_mem_allG (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0) (i : Fin N) :
    ∃ t ∈ allG u Phi, 1 ≤ t.1.getD i 0 := by
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b', k, hb', hk⟩ := hb.exists_mem (hu i)
  exact ⟨(expL b', 1), mem_allG.2 ⟨.inl ⟨b', hb', rfl⟩, rfl⟩, by
    rw [expL_getD]; exact one_le_cnt (k := k) (by simp [hk])⟩

theorem rowNat_nonneg {a : List ℤ} (ha : a ∈ allRows u Phi) {t : List ℕ × ℕ}
    (ht : t ∈ allG u Phi) : 0 ≤ rowNat N a t.1 := by
  obtain ⟨r, e, -, hg, rfl⟩ := mem_allRows.1 ha
  obtain ⟨⟨b, hb, h⟩ | ⟨q, hq, h⟩, -⟩ := mem_allG.1 ht
  · rw [← h, rowNat_expL]
    exact hg.base b hb
  · rw [← h, rowNat_expL]
    exact hg.phi q hq

/-- **The family of a set of lines.** -/
noncomputable def lineFamily (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0)
    (hS : NonSplit u Hv El) : FacetFamily N where
  G := allG u Phi
  U := allRows u Phi
  w i := ((allG u Phi).map fun t => t.1.getD i 0).sum
  one_le_w i := by
    obtain ⟨t, ht, h⟩ := exists_mem_allG (Phi := Phi) h0 hu i
    exact h.trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨t, ht, rfl⟩))
  h := (allG u Phi).length
  one_le_h := by
    obtain ⟨b, hb⟩ := h0
    exact List.length_pos_of_mem (mem_allG.2 ⟨.inl ⟨b, hb, rfl⟩, rfl⟩ : (expL b, 1) ∈ _)
  Lp := L + 1
  ne_nil := by
    obtain ⟨b, hb⟩ := h0
    exact List.ne_nil_of_mem (mem_allG.2 ⟨.inl ⟨b, hb, rfl⟩, rfl⟩ : (expL b, 1) ∈ _)
  coeff_pos t ht := (mem_allG.1 ht).2.ge
  deg t ht := by
    obtain ⟨⟨b, -, h⟩ | ⟨q, -, h⟩, -⟩ := mem_allG.1 ht
    · rw [← h, sum_expL]
      exact L.le_succ
    · rw [← h, sum_expL]
  valid a ha t ht := rowNat_nonneg ha ht
  zero_row a ha := by
    obtain ⟨r, e, -, hg, rfl⟩ := mem_allRows.1 ha
    simp only [rowL_getD, rowL_getD_last]
    exact hg.zero
  slope a ha := by
    rw [sum_rowNat]
    obtain ⟨t, ht, h⟩ : ∃ t ∈ allG u Phi, 1 ≤ rowNat N a t.1 := by
      obtain ⟨r, e, -, hg, rfl⟩ := mem_allRows.1 ha
      rcases hg.pos with ⟨b, hb, h⟩ | ⟨q, hq, h⟩
      · exact ⟨(expL b, 1), mem_allG.2 ⟨.inl ⟨b, hb, rfl⟩, rfl⟩, by rwa [rowNat_expL]⟩
      · exact ⟨(expL q, 1), mem_allG.2 ⟨.inr ⟨q, hq, rfl⟩, rfl⟩, by rwa [rowNat_expL]⟩
    refine h.trans (List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨t, ht, rfl⟩))
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hx
    exact rowNat_nonneg ha ht'
  complete := complete_aux hK h0 hu hS

/-- The two parts of the family. -/
noncomputable def lineSplit (hK : Kinds u Hv El Phi) (h0 : ∃ b, IsBase u b) (hu : ∀ i, u i ≠ 0)
    (hS : NonSplit u Hv El) : (lineFamily hK h0 hu hS).Split where
  l := L
  U := toN (termsU u)
  Φ := toN (termsPhi Phi)
  perm := .refl _
  Lp_eq := rfl
  ne_nil := by
    obtain ⟨b, hb⟩ := h0
    exact List.ne_nil_of_mem (mem_toN.2 ⟨mem_termsU.2 ⟨b, hb, rfl⟩, rfl⟩ : (expL b, 1) ∈ _)
  degU t ht := by
    obtain ⟨b, -, h⟩ := mem_termsU.1 (mem_toN.1 ht).1
    rw [← h, sum_expL]
  degΦ t ht := by
    obtain ⟨b, -, h⟩ := mem_termsPhi.1 (mem_toN.1 ht).1
    rw [← h, sum_expL]
  degRow := by
    refine mem_allRows.2 ⟨_, _, ⟨fun i => by norm_num, by omega, by omega⟩,
      good_total h0, ?_⟩
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < N + 1 := List.mem_range.1 hj
    by_cases h : j = N
    · subst h
      simp [lineFamily]
    · simp [show j < N by omega, Nat.beq_eq, h]

end QED.DimReg.LineCone

end
