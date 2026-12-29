/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRanges

/-!
# Joining columns

Consecutive source intervals and consecutive column offsets give a join of the closing rows.
-/

@[expose] public section

open QED.DimReg.GaussCert Finset

namespace QED.FourLoop.GroupV.Relations

/-- Breaks that increase step by step increase. -/
theorem bound_mono {a : ℕ → ℕ} {n u v : ℕ}
    (hm : ∀ j < n, a j ≤ a (j + 1)) (huv : u ≤ v) (hv : v ≤ n) : a u ≤ a v := by
  induction v with
  | zero => obtain rfl : u = 0 := Nat.eq_zero_of_le_zero huv; exact le_rfl
  | succ v ih =>
    rcases lt_or_eq_of_le huv with h | rfl
    · exact (ih (by omega) (by omega)).trans (hm v (by omega))
    · exact le_rfl

/-- A number between the first and the last break lies between two neighbours. -/
theorem interval_cover {a : ℕ → ℕ} {n c : ℕ}
    (ha : a 0 ≤ c) (hb : c < a n) : ∃ i : Fin n, a i ≤ c ∧ c < a (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hc : c < a n
    · obtain ⟨i, hi⟩ := ih hc
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, Nat.le_of_not_gt hc, hb⟩

/-- It lies between only one pair of neighbours. -/
theorem interval_unique {a : ℕ → ℕ} {n c : ℕ} {i j : Fin n}
    (hm : ∀ k < n, a k ≤ a (k + 1))
    (hi : a i ≤ c ∧ c < a (i + 1)) (hj : a j ≤ c ∧ c < a (j + 1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have h' : a (i + 1) ≤ a j :=
      bound_mono hm (Nat.succ_le_of_lt h) j.isLt.le
    omega
  · exact h
  · have h' : a (j + 1) ≤ a i :=
      bound_mono hm (Nat.succ_le_of_lt h) i.isLt.le
    omega

/-- Sum of the column widths before the given file index. -/
def columnPrefix {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < k), w i

/-- Before the first file the sum is zero. -/
theorem prefix_zero {n : ℕ} (w : Fin n → ℕ) : columnPrefix w 0 = 0 := by
  simp [columnPrefix]

/-- After the last file it is the whole sum. -/
theorem prefix_end {n : ℕ} (w : Fin n → ℕ) : columnPrefix w n = ∑ i, w i := by
  simp [columnPrefix]

/-- One file further. -/
theorem prefix_succ {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    columnPrefix w (i + 1) = columnPrefix w i + w i := by
  have he : univ.filter (fun j : Fin n => (j : ℕ) < i + 1) =
      insert i (univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rw [← Fin.val_inj]
    omega
  unfold columnPrefix
  rw [he, sum_insert]
  · exact Nat.add_comm _ _
  · simp

/-- The sums increase. -/
theorem prefix_mono {n : ℕ} (w : Fin n → ℕ) : Monotone (columnPrefix w) := by
  intro u v huv
  apply sum_le_sum_of_subset
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le huv⟩

/-- The unused chunks in each column, from its total through the last chunk in range. -/
def columnRest {n : ℕ} (tot : Fin n → ℕ) : Finset (Fin n × ℕ) :=
  (univ ×ˢ range NC).filter fun y => tot y.1 ≤ y.2

/-- Join closing rows using breaks in each file and the consecutive offsets in each table. -/
theorem joined_columns {nF nJ : ℕ} {F : Fin nF → File} {J : Fin nJ → File}
    (ja : Fin nF → ℕ → ℕ) (h0 : 0 < nJ)
    (hm : ∀ i, ∀ x < nJ, ja i x ≤ ja i (x + 1)) (hb : ∀ i, ja i nJ ≤ NC)
    (_ht : ∀ x : Fin nJ, ∑ i, (ja i (x + 1) - ja i x) ≤ NC)
    (hF : ∀ i, ∀ c < NC, (F i).labs c ≠ [] → ja i 0 ≤ c ∧ c < ja i nJ)
    (hJ : ∀ x, (J x).Good)
    (hJ2 : ∀ x, ∀ c < NC, ∀ y, (J x).info c = some y → ∃ Ls, y = .close Ls)
    (hS : ∀ (i : Fin nF) (x : Fin nJ), ja i x < ja i (x + 1) →
      SameR (F i) (J x) (ja i x) (∑ j with j < i, (ja j (x + 1) - ja j x))
        0 (ja i (x + 1) - ja i x)) :
    ∃ φ : Fin nF → ℕ → Fin nJ × ℕ,
      Joined F J φ (columnRest fun x => ∑ i, (ja i (x + 1) - ja i x)) := by
  classical
  let len (x : Fin nJ) (i : Fin nF) := ja i (x + 1) - ja i x
  let off (x : Fin nJ) := columnPrefix (len x)
  have step (x : Fin nJ) (i : Fin nF) : off x (i + 1) = off x i + len x i :=
    prefix_succ (len x) i
  have end_off (x : Fin nJ) : off x nF = ∑ i, len x i := prefix_end (len x)
  have mono_off (x : Fin nJ) : Monotone (off x) := prefix_mono (len x)
  let source (i : Fin nF) (c : ℕ) (x : Fin nJ) := ja i x ≤ c ∧ c < ja i (x + 1)
  have cover (i : Fin nF) (c : ℕ) (hc : c < NC) (hne : (F i).labs c ≠ []) :
      ∃ x, source i c x :=
    interval_cover (hF i c hc hne).1 (hF i c hc hne).2
  let place (i : Fin nF) (c : ℕ) (x : Fin nJ) : Fin nJ × ℕ :=
    (x, off x i + (c - ja i x))
  let φ (i : Fin nF) (c : ℕ) : Fin nJ × ℕ :=
    if h : ∃ x, source i c x then place i c (Classical.choose h) else (⟨0, h0⟩, 0)
  have at_source {i c x} (hs : source i c x) : φ i c = place i c x := by
    have hex : ∃ x, source i c x := ⟨x, hs⟩
    have he : Classical.choose hex = x :=
      interval_unique (hm i) (Classical.choose_spec hex) hs
    change (if h : ∃ x, source i c x then place i c (Classical.choose h) else _) = _
    rw [dite_eq_left hex, he]
  have at_place {i c x} (hs : source i c x) :
      off x i ≤ (place i c x).2 ∧ (place i c x).2 < off x (i + 1) := by
    rcases hs with ⟨ha, hc⟩
    rw [step]
    change off x i ≤ off x i + (c - ja i x) ∧
      off x i + (c - ja i x) < off x i + (ja i (x + 1) - ja i x)
    omega
  refine ⟨φ, hJ, hJ2, ?_, ?_, ?_, ?_⟩
  · intro i c hc hne
    obtain ⟨x, hs⟩ := cover i c hc hne
    rw [at_source hs]
    rcases hs with ⟨ha, hc'⟩
    have hd : ja i x + (c - ja i x) = c := by omega
    have h := (hS i x (ha.trans_lt hc') (c - ja i x) (Nat.zero_le _) (by omega)).1
    rw [hd] at h
    exact h
  · intro i c hc j d hd hne hne' he
    obtain ⟨x, hx⟩ := cover i c hc hne
    obtain ⟨y, hy⟩ := cover j d hd hne'
    rw [at_source hx, at_source hy] at he
    have hxy : x = y := congrArg Prod.fst he
    subst y
    have hy' := at_place hy
    rw [← he] at hy'
    have hij := interval_unique (fun k _ => mono_off x (Nat.le_succ k)) (at_place hx) hy'
    subst j
    have hd' : off x i + (c - ja i x) = off x i + (d - ja i x) := congrArg Prod.snd he
    exact ⟨rfl, by have := hx.1; have := hy.1; omega⟩
  · intro x d hd
    change (x, d) ∈ columnRest (fun y => ∑ i, len y i) ↔ _
    simp only [columnRest, mem_filter, mem_product, mem_univ, mem_range, true_and, hd]
    rw [← end_off]
    constructor
    · intro hRest i c hc hne he
      obtain ⟨y, hy⟩ := cover i c hc hne
      rw [at_source hy] at he
      have hxy : y = x := congrArg Prod.fst he
      subst y
      have hlt := (at_place hy).2
      rw [he] at hlt
      exact (not_lt_of_ge hRest) (hlt.trans_le (mono_off x i.isLt))
    · intro hRest
      by_contra hn
      have hzero : off x 0 ≤ d := by rw [show off x 0 = 0 from prefix_zero _]; omega
      obtain ⟨i, hi, hj⟩ := interval_cover hzero (Nat.lt_of_not_ge hn)
      rw [step] at hj
      let k := d - off x i
      have hk : k < ja i (x + 1) - ja i x := by
        change d < off x i + (ja i (x + 1) - ja i x) at hj
        dsimp [k]
        omega
      have hpos : ja i x < ja i (x + 1) := by omega
      have hs : source i (ja i x + k) x := ⟨by omega, by omega⟩
      have hbound : ja i (x + 1) ≤ NC :=
        (bound_mono (hm i) (by omega : (x : ℕ) + 1 ≤ nJ) le_rfl).trans (hb i)
      apply hRest i (ja i x + k) (hs.2.trans_le hbound)
        (hS i x hpos k (Nat.zero_le _) hk).2
      rw [at_source hs]
      change (x, off x i + (ja i x + k - ja i x)) = (x, d)
      congr 1
      dsimp [k]
      omega
  · intro y hy
    exact mem_range.mp (mem_product.mp (mem_filter.mp hy).1).2

end QED.FourLoop.GroupV.Relations
