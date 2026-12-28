/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# The letters that are still to come

The letters at the five sites are the digits of a number in base `16`: `0` if the site has been
passed, `1`, `3`, `5` for a vector, `8 + i` for the index `i < 2` if both of its sites are still to
come, and `6 + i` if one of them has been passed.

* `dg`: the digit at a site; `pass`: the number after a site has been passed;
* `Fine`: each index occurs twice with the digit `8 + i`, or once with the digit `6 + i`, or not at
  all;
* `dg_pass`, `fine_pass`, `pass_comm`: the digits after a site, and the order of two sites;
* `isOpen`, `occurs`: the index has been passed once, it has still a site to come; `open_pass_*`,
  `occurs_pass_*`: how they change.
-/

@[expose] public section

namespace QED.FourLoop.TraceModel

/-- The digit at the site `s`. -/
def dg (r s : ℕ) : ℕ := r / 16 ^ s % 16

/-- The number `r` with `2` less at the last site before `n` that has the digit `z`. -/
def seek (z r : ℕ) : ℕ → ℕ
  | 0 => r
  | t + 1 => if dg r t = z then r - 2 * 16 ^ t else seek z r t

/-- The letters after the site `s`. -/
def pass (r s : ℕ) : ℕ :=
  if 8 ≤ dg r s then seek (dg r s) (r - dg r s * 16 ^ s) 5 else r - dg r s * 16 ^ s

/-- The kind of a digit for the index `i`: `2` if both sites are to come, `1` if one has been
passed. -/
def kind (i d : ℕ) : Fin 3 := if d = 8 + i then 2 else if d = 6 + i then 1 else 0

/-- Two sites are to come, or one of two, or none. -/
def Paired (a : Fin 5 → Fin 3) : Bool :=
  decide (((List.finRange 5).countP fun s => a s = 2) = 2 ∧
    ((List.finRange 5).countP fun s => a s = 1) = 0) ||
  decide (((List.finRange 5).countP fun s => a s = 2) = 0 ∧
    ((List.finRange 5).countP fun s => a s = 1) ≤ 1)

/-- The kinds at the five sites. -/
def kinds (r i : ℕ) (s : Fin 5) : Fin 3 := kind i (dg r s)

/-- **The numbers of letters**: a digit is `0`, `1`, `3`, `5` or from `6` to `9`, and each
index is still to come at two sites, or at one site after it has been passed, or at none. -/
structure Fine (r : ℕ) : Prop where
  lt : r < 16 ^ 5
  le : ∀ s < 5, dg r s ≤ 9
  odd : ∀ s < 5, dg r s ≠ 2 ∧ dg r s ≠ 4
  pair : ∀ i < 2, Paired (kinds r i) = true

/-- The index `i` has been passed once. -/
def isOpen (r i : ℕ) : Bool := decide (∃ s : Fin 5, kinds r i s = 1)

/-- The index `i` has a site to come. -/
def occurs (r i : ℕ) : Bool := decide (∃ s : Fin 5, kinds r i s ≠ 0)

/-! ### Digits -/

theorem dg_sub {r c s t : ℕ} (hs : s < 5) (ht : t < 5) (hc : c ≤ dg r s) :
    dg (r - c * 16 ^ s) t = if t = s then dg r s - c else dg r t := by
  unfold dg at *
  interval_cases s <;> interval_cases t <;> simp only [Nat.reducePow, Nat.reduceEqDiff,
    ite_true, ite_false, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, one_ne_zero, zero_ne_one,
    OfNat.ofNat_ne_one, OfNat.one_ne_ofNat] at * <;> omega

theorem dg_ext {r r' : ℕ} (h : r < 16 ^ 5) (h' : r' < 16 ^ 5) (hd : ∀ s < 5, dg r s = dg r' s) :
    r = r' := by
  have h0 := hd 0 (by omega)
  have h1 := hd 1 (by omega)
  have h2 := hd 2 (by omega)
  have h3 := hd 3 (by omega)
  have h4 := hd 4 (by omega)
  simp only [dg, Nat.reducePow] at *
  omega

theorem seek_eq {z r t : ℕ} (ht : dg r t = z) : ∀ {n : ℕ}, t < n →
    (∀ u < n, dg r u = z → u = t) → seek z r n = r - 2 * 16 ^ t := by
  intro n
  induction n with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro h hu
    rw [seek]
    split_ifs with h1
    · rw [hu n (Nat.lt_succ_self n) h1]
    · exact ih (lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun e => h1 (e ▸ ht))
        fun u hu' => hu u (hu'.trans (Nat.lt_succ_self n))

theorem kind_two {i d : ℕ} : kind i d = 2 ↔ d = 8 + i := by
  unfold kind
  split_ifs with h1 h2
  · simp [h1]
  · simpa using h1
  · simpa using h1

theorem kind_one {i d : ℕ} : kind i d = 1 ↔ d = 6 + i := by
  unfold kind
  split_ifs with h1 h2
  · subst h1
    simp
  · simp [h2]
  · simpa using h2

/-- The other site of an index that is to come at two sites. -/
theorem paired_two : ∀ (a0 a1 a2 a3 a4 : Fin 3) (s : Fin 5), Paired ![a0, a1, a2, a3, a4] = true →
    ![a0, a1, a2, a3, a4] s = 2 → ∃ t : Fin 5, t ≠ s ∧
      ∀ u : Fin 5, ![a0, a1, a2, a3, a4] u = 2 ↔ u = s ∨ u = t := by decide +kernel

theorem vec_eta (a : Fin 5 → Fin 3) : a = ![a 0, a 1, a 2, a 3, a 4] := by
  funext s
  fin_cases s <;> rfl

theorem exists_site {r s : ℕ} (hr : Fine r) (hs : s < 5) (h : 8 ≤ dg r s) :
    ∃ t < 5, t ≠ s ∧ ∀ u < 5, dg r u = dg r s ↔ u = s ∨ u = t := by
  have h9 := hr.le s hs
  obtain ⟨i, hi, hz⟩ : ∃ i < 2, dg r s = 8 + i := ⟨dg r s - 8, by omega, by omega⟩
  have hp := hr.pair i hi
  rw [vec_eta (kinds r i)] at hp
  obtain ⟨t, ht, hu⟩ := paired_two _ _ _ _ _ ⟨s, hs⟩ hp
    (by rw [← vec_eta]; exact kind_two.2 hz)
  refine ⟨t, t.isLt, fun e => ht (Fin.ext e), fun u hu5 => ?_⟩
  have h1 := hu ⟨u, hu5⟩
  rw [← vec_eta, kinds, kind_two, ← hz] at h1
  rw [h1, Fin.ext_iff, Fin.ext_iff]

/-- **The digits after a site.** -/
theorem dg_pass {r s t : ℕ} (hr : Fine r) (hs : s < 5) (ht : t < 5) : dg (pass r s) t =
    if t = s then 0 else if 8 ≤ dg r s ∧ dg r t = dg r s then dg r s - 2 else dg r t := by
  have h0 (u : ℕ) (hu : u < 5) : dg (r - dg r s * 16 ^ s) u = if u = s then 0 else dg r u := by
    rw [dg_sub hs hu le_rfl, Nat.sub_self]
  rw [pass]
  by_cases h1 : 8 ≤ dg r s
  · obtain ⟨v, hv, hvs, hu⟩ := exists_site hr hs h1
    have hd : dg (r - dg r s * 16 ^ s) v = dg r s := by
      rw [h0 v hv, ite_eq_right hvs]
      exact (hu v hv).2 (.inr rfl)
    have hq (u : ℕ) (hu5 : u < 5) (h : dg (r - dg r s * 16 ^ s) u = dg r s) : u = v := by
      rw [h0 u hu5] at h
      by_cases h4 : u = s
      · rw [ite_eq_left h4] at h
        omega
      · rw [ite_eq_right h4] at h
        exact ((hu u hu5).1 h).resolve_left h4
    rw [ite_eq_left h1, seek_eq hd hv hq, dg_sub hv ht (by omega), hd, h0 t ht]
    by_cases h2 : t = s
    · rw [ite_eq_right (fun e => hvs (e.symm.trans h2)), ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : t = v
      · rw [ite_eq_left h3, ite_eq_left ⟨h1, (hu t ht).2 (.inr h3)⟩]
      · rw [ite_eq_right h3, ite_eq_right fun e => h3 (((hu t ht).1 e.2).resolve_left h2)]
  · rw [ite_eq_right h1, h0 t ht, ite_eq_right fun e : 8 ≤ dg r s ∧ dg r t = dg r s => h1 e.1]

theorem seek_le (z r n : ℕ) : seek z r n ≤ r := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [seek]
    split_ifs
    · exact Nat.sub_le _ _
    · exact ih

theorem pass_le (r s : ℕ) : pass r s ≤ r := by
  rw [pass]
  split_ifs
  · exact (seek_le _ _ _).trans (Nat.sub_le _ _)
  · exact Nat.sub_le _ _

/-! ### The kinds after a site -/

/-- The kinds after the site `s`. -/
def passKind (a : Fin 5 → Fin 3) (s t : Fin 5) : Fin 3 :=
  if t = s then 0 else if a s = 2 ∧ a t = 2 then 1 else a t

theorem kinds_pass {r s i : ℕ} (hr : Fine r) (hs : s < 5) (hi : i < 2) :
    kinds (pass r s) i = passKind (kinds r i) ⟨s, hs⟩ := by
  funext t
  have hl := hr.le s hs
  simp only [kinds, passKind, dg_pass hr hs t.isLt, kind_two]
  by_cases h : t = ⟨s, hs⟩
  · have h' : t.val = s := congrArg Fin.val h
    simp only [h, ite_true]
    unfold kind
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h' : t.val ≠ s := fun e => h (Fin.ext e)
    simp only [h, h', ite_false]
    by_cases h1 : dg r s = 8 + i ∧ dg r t = 8 + i
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h1, kind_one]
      omega
    · rw [ite_eq_right h1]
      split_ifs with h2
      · have h3 : dg r s ≠ 8 + i := fun e => h1 ⟨e, by omega⟩
        unfold kind
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      · rfl

theorem kind_facts : ∀ (a0 a1 a2 a3 a4 : Fin 3) (s : Fin 5),
    let a : Fin 5 → Fin 3 := ![a0, a1, a2, a3, a4]
    Paired a = true → Paired (passKind a s) = true ∧
      (a s = 2 → decide (∃ t, a t = 1) = false ∧ decide (∃ t, passKind a s t = 1) = true ∧
        decide (∃ t, a t ≠ 0) = true ∧ decide (∃ t, passKind a s t ≠ 0) = true) ∧
      (a s = 1 → decide (∃ t, a t = 1) = true ∧ decide (∃ t, passKind a s t = 1) = false ∧
        decide (∃ t, a t ≠ 0) = true ∧ decide (∃ t, passKind a s t ≠ 0) = false) ∧
      (a s = 0 → decide (∃ t, passKind a s t = 1) = decide (∃ t, a t = 1) ∧
        decide (∃ t, passKind a s t ≠ 0) = decide (∃ t, a t ≠ 0)) := by decide +kernel

theorem fine_pass {r s : ℕ} (hr : Fine r) (hs : s < 5) : Fine (pass r s) where
  lt := (pass_le r s).trans_lt hr.lt
  le t ht := by
    rw [dg_pass hr hs ht]
    have h1 := hr.le s hs
    have h2 := hr.le t ht
    split_ifs <;> omega
  odd t ht := by
    rw [dg_pass hr hs ht]
    have h1 := hr.le s hs
    have h2 := hr.odd t ht
    split_ifs <;> omega
  pair i hi := by
    have hp := hr.pair i hi
    rw [kinds_pass hr hs hi]
    rw [vec_eta (kinds r i)] at hp ⊢
    exact (kind_facts _ _ _ _ _ ⟨s, hs⟩ hp).1

/-- An index that is passed for the first time. -/
theorem pass_first {r s i : ℕ} (hr : Fine r) (hs : s < 5) (hi : i < 2) (h : dg r s = 8 + i) :
    isOpen r i = false ∧ isOpen (pass r s) i = true ∧ occurs r i = true ∧
      occurs (pass r s) i = true := by
  have hp := hr.pair i hi
  have h1 : kinds r i ⟨s, hs⟩ = 2 := kind_two.2 h
  rw [isOpen, isOpen, occurs, occurs, kinds_pass hr hs hi]
  rw [vec_eta (kinds r i)] at hp h1 ⊢
  exact (kind_facts _ _ _ _ _ ⟨s, hs⟩ hp).2.1 h1

/-- An index that is passed for the second time. -/
theorem pass_second {r s i : ℕ} (hr : Fine r) (hs : s < 5) (hi : i < 2) (h : dg r s = 6 + i) :
    isOpen r i = true ∧ isOpen (pass r s) i = false ∧ occurs r i = true ∧
      occurs (pass r s) i = false := by
  have hp := hr.pair i hi
  have h1 : kinds r i ⟨s, hs⟩ = 1 := kind_one.2 h
  rw [isOpen, isOpen, occurs, occurs, kinds_pass hr hs hi]
  rw [vec_eta (kinds r i)] at hp h1 ⊢
  exact (kind_facts _ _ _ _ _ ⟨s, hs⟩ hp).2.2.1 h1

/-- An index that is not passed. -/
theorem pass_other {r s i : ℕ} (hr : Fine r) (hs : s < 5) (hi : i < 2) (h : dg r s ≠ 8 + i)
    (h' : dg r s ≠ 6 + i) :
    isOpen (pass r s) i = isOpen r i ∧ occurs (pass r s) i = occurs r i := by
  have hp := hr.pair i hi
  have h1 : kinds r i ⟨s, hs⟩ = 0 := by
    simp only [kinds, kind]
    rw [ite_eq_right h, ite_eq_right h']
  rw [isOpen, isOpen, occurs, occurs, kinds_pass hr hs hi]
  rw [vec_eta (kinds r i)] at hp h1 ⊢
  exact (kind_facts _ _ _ _ _ ⟨s, hs⟩ hp).2.2.2 h1

/-- **The order of two sites does not matter.** -/
theorem pass_comm {r s t : ℕ} (hr : Fine r) (hs : s < 5) (ht : t < 5) :
    pass (pass r s) t = pass (pass r t) s := by
  refine dg_ext (fine_pass (fine_pass hr hs) ht).lt (fine_pass (fine_pass hr ht) hs).lt
    fun u hu => ?_
  rcases eq_or_ne s t with rfl | hst
  · rfl
  rw [dg_pass (fine_pass hr hs) ht hu, dg_pass (fine_pass hr ht) hs hu, dg_pass hr hs ht,
    dg_pass hr hs hu, dg_pass hr ht hs, dg_pass hr ht hu]
  have h1 := hr.le s hs
  have h2 := hr.le t ht
  have h3 := hr.le u hu
  simp only [hst, hst.symm, ite_false]
  rcases eq_or_ne u s with rfl | hus
  · simp only [hst, ite_true, ite_false]
    split_ifs <;> omega
  · rcases eq_or_ne u t with rfl | hut
    · simp only [hus, ite_true, ite_false]
      split_ifs <;> omega
    · simp only [hus, hut, ite_false]
      split_ifs <;> omega

end QED.FourLoop.TraceModel

end
