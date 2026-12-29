/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveSeeds

/-!
# Move Images

How groups of shifted digits give the image exponents under a change of variables.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveRowProof

/-- An exponent-byte mask with left and right shifts for a group of variables. -/
abbrev Group := ℕ × ℕ × ℕ

/-- Tests whether a source exponent byte belongs to the group. -/
def selected (u : Group) (a : ℕ) : Bool := u.1 / 2 ^ (16 + 8 * a) % 256 == 255
/-- Tests whether the group leaves its byte positions fixed. -/
def stationary (u : Group) : Bool := u.2.1 == 0 && u.2.2 == 0
/-- The destination of a source byte after applying the group's shifts. -/
def dest (u : Group) (a : ℕ) : ℕ := (8 * a + u.2.1 - u.2.2) / 8

/-- A sum over `List.range n` is the sum over `range n`. -/
theorem list_range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The sum over a filtered list is the sum over the whole list of the values that pass the test,
and zero for the others. -/
theorem filter_sum {α R : Type*} [AddMonoid R] (l : List α) (p : α → Bool) (f : α → R) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

/-- The sum over a `flatMap` is the sum of the sums over the parts. -/
theorem sum_flatMap_map {α β R : Type*} [AddMonoid R] (l : List α) (g : α → List β) (f : β → R) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The sum of source exponents that the group sends to one destination. -/
def groupDigits (u : Group) (v : ℕ → ℕ) (b : ℕ) : ℕ := ((srcs [u] b).map v).sum

/-- The bounds and byte alignment required for a group of shifts. -/
structure GroupOk (u : Group) : Prop where
  aligned : u.2.1 % 8 = 0 ∧ u.2.2 % 8 = 0
  repr : u.1 = rowWord (fun a => if selected u a then 255 else 0) 0
      (if stationary u then 2 ^ 24 - 1 else 0)
  valid : ∀ a < 14, selected u a = true → u.2.2 ≤ 8 * a ∧ 8 * a + u.2.1 < 112 + u.2.2

private theorem dest_spec {u : Group} (h : GroupOk u) {a : ℕ} (ha : a < 14)
    (hs : selected u a = true) : dest u a < 14 ∧ 8 * dest u a + u.2.2 = 8 * a + u.2.1 := by
  have ⟨hl, hr⟩ := h.aligned
  have ⟨hb, hd⟩ := h.valid a ha hs
  have h1 := Nat.div_add_mod u.2.1 8
  have h2 := Nat.div_add_mod u.2.2 8
  have h3 := Nat.div_add_mod (8 * a + u.2.1 - u.2.2) 8
  unfold dest
  omega

private theorem groupDigits_pack {u : Group} (h : GroupOk u) (v : ℕ → ℕ) :
    pack 8 14 (groupDigits u v) =
      ∑ a ∈ range 14, if selected u a then v a * 2 ^ (8 * dest u a) else 0 := by
  have group_eq : groupDigits u v =
      fun b => ∑ a ∈ range 14,
        if selected u a && (8 * a + u.2.1 == 8 * b + u.2.2) then v a else 0 := by
    funext b'
    simp only [groupDigits, srcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      selected, filter_sum, list_range_sum]
    rfl
  simp only [group_eq, pack, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases hs : selected u a = true
  · have ⟨hb, he⟩ := dest_spec h (mem_range.1 ha) hs
    rw [ite_eq_left hs, Finset.sum_eq_single (dest u a)]
    · simp [hs, he]
    · intro b _ hne
      have hn : 8 * a + u.2.1 ≠ 8 * b + u.2.2 := by omega
      simp [hs, hn]
    · exact fun bad => (bad (mem_range.2 hb)).elim
  · simp [hs]

private theorem group_shift {u : Group} (h : GroupOk u) {v : ℕ → ℕ} {f j : ℕ}
    (hv : ∀ i < 14, v i < 256) (hf : f < 2 ^ 18) (hj : j < 2 ^ 24) :
    (rowWord v f j &&& u.1) * 2 ^ u.2.1 =
      rowWord (groupDigits u v) 0 (if stationary u then j else 0) * 2 ^ u.2.2 := by
  rw [h.repr, rowWord_land hv (fun i _ => by split <;> decide) hf (by decide), Nat.and_zero]
  have hm (i : ℕ) (hi : i < 14) :
      v i &&& (if selected u i then 255 else 0) = if selected u i then v i else 0 := by
    cases selected u i
    · simp
    · simp only [ite_true]
      exact (Nat.and_two_pow_sub_one_eq_mod (x := v i) (n := 8)).trans (Nat.mod_eq_of_lt (hv i hi))
  have ht : j &&& (if stationary u then 2 ^ 24 - 1 else 0) = if stationary u then j else 0 := by
    cases stationary u
    · simp
    · simp only [ite_true, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hj]
  rw [rowWord_congr hm, ht, rowWord, rowWord, groupDigits_pack h]
  simp only [zero_mul, add_zero, add_mul]
  apply congrArg₂ Nat.add
  · simp only [pack, Finset.sum_mul]
    apply sum_congr rfl
    intro a ha
    cases hs : selected u a
    · simp
    · have he := (dest_spec h (mem_range.1 ha) hs).2
      simp only [ite_true]
      simp only [mul_assoc, ← pow_add]
      exact congrArg (fun n => v a * 2 ^ n) (by omega)
  · cases ht : stationary u
    · simp
    · have hh : u.2.1 = 0 ∧ u.2.2 = 0 := by simpa [stationary, Bool.and_eq_true] using ht
      rw [hh.1, hh.2]

/-- A packing of `n` digits is a packing of `k >= n` digits, with zeros from `n` on. -/
theorem pack_pad (W n k : ℕ) (f : ℕ → ℕ) (h : n ≤ k) :
    pack W n f = pack W k (fun r => if r < n then f r else 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pack, pack, sum_range_add]
  have he : (∑ r ∈ range j, (if n + r < n then f (n + r) else 0) * 2 ^ (W * (n + r))) = 0 := by
    exact sum_eq_zero fun r _ => by rw [ite_eq_right (by omega), zero_mul]
  rw [he, add_zero]
  exact sum_congr rfl fun r hr => by rw [ite_eq_left (mem_range.1 hr)]

private theorem masked_group {Y n : ℕ} {v : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {j : ℕ → ℕ}
    {u : Group} (h : GroupOk u) (hY : 192 ≤ Y)
    (hv : ∀ r < n, ∀ i < 14, v r i < 256)
    (hf : ∀ r < n, f r < 2 ^ 18) (hj : ∀ r < n, j r < 2 ^ 24) :
    (((pack Y n (fun r => rowWord (v r) (f r) (j r)) &&& (ones Y n * u.1)) <<< u.2.1)
      >>> u.2.2) = pack Y n (fun r =>
        rowWord (groupDigits u (v r)) 0 (if stationary u then j r else 0)) := by
  have hm : u.1 < 2 ^ Y := by
    apply (Nat.pow_le_pow_right (by decide) hY).trans_lt' _
    rw [h.repr]
    apply rowWord_lt (B := 192) (fun _ _ => by split <;> decide) (by decide) (by decide)
    split <;> decide
  have hrow (r : ℕ) (hr : r < n) : rowWord (v r) (f r) (j r) < 2 ^ Y := by
    refine (rowWord_lt (B := 192) (hv r hr) (hf r hr) (by decide) ?_).trans_le
      (Nat.pow_le_pow_right (by decide) hY)
    exact (hj r hr).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  rw [repeated _ _ _ (by omega), land_pack _ _ _ _ (fun _ _ => hm),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ← pack_mul]
  have he : (pack Y n fun r => (digit Y (pack Y n (fun i => rowWord (v i) (f i) (j i))) r &&& u.1) *
      2 ^ u.2.1) =
        pack Y n (fun r => rowWord (groupDigits u (v r)) 0 (if stationary u then j r else 0) * 2 ^
            u.2.2) := by
    apply pack_congr
    intro r hr
    rw [digit_pack _ _ _ hrow, ite_eq_left hr]
    exact group_shift h (hv r hr) (hf r hr) (hj r hr)
  rw [he, pack_mul, Nat.mul_div_cancel _ (by positivity)]

/-- A word below `2 ^ 16` zero with the family `f` in its upper part is the row word of its
exponent bytes and `f`. -/
theorem gb_word {gb f : ℕ} (h : gb / 2 ^ 128 = f) (hf : f < 32) (hlo : gb % 2 ^ 16 = 0) :
    gb = rowWord (rawByte gb) f 0 := by
  conv_lhs => rw [rowWord_split gb]
  rw [hlo, zero_add, h, Nat.mod_eq_of_lt (show f < 2 ^ 18 by norm_num; omega),
    show gb / 2 ^ 146 = gb / 2 ^ 128 / 2 ^ 18 by rw [Nat.div_div_eq_div_mul, ← pow_add],
    h, Nat.div_eq_of_lt (show f < 2 ^ 18 by norm_num; omega)]

/-- The packed image calculation sends the source exponents to their destinations. -/
theorem image_word {st gb : ℕ} {f₀ : ℕ} {grp : List Group}
    {v : ℕ → ℕ → ℕ} {f j : ℕ → ℕ}
    (hY : 192 ≤ 192 * st) (hgrp : ∀ u ∈ grp, GroupOk u)
    (hgb : gb = rowWord (rawByte gb) f₀ 0)
    (hv : ∀ r < 32, ∀ i < 14, v r i < 256)
    (hf : ∀ r < 32, f r < 2 ^ 18) (hj : ∀ r < 32, j r < 2 ^ 24) :
    imF st gb grp (pack (192 * st) 32 (fun r => rowWord (v r) (f r) (j r))) =
      pack (192 * st) 32 (fun r =>
        rowWord (fun b => rawByte gb b + ((srcs grp b).map (v r)).sum) f₀
          ((grp.filter stationary).length * j r)) := by
  induction grp with
  | nil =>
    change ones (192 * st) 32 * gb = _
    rw [repeated _ _ _ (by omega)]
    apply pack_congr
    intro r _
    simpa [srcs] using hgb
  | cons u grp ih =>
    let K := pack (192 * st) 32 (fun r => rowWord (v r) (f r) (j r))
    change (((K &&& (ones (192 * st) 32 * u.1)) <<< u.2.1) >>> u.2.2) +
      imF st gb grp K = _
    dsimp only [K]
    rw [masked_group (hgrp u List.mem_cons_self) hY hv hf hj,
      ih (fun a ha => hgrp a (List.mem_cons_of_mem _ ha)), ← pack_add]
    apply pack_congr
    intro r _
    rw [rowWord_add, zero_add]
    have hd : ∀ b < 14,
        groupDigits u (v r) b + (rawByte gb b + ((srcs grp b).map (v r)).sum) =
        rawByte gb b + ((srcs (u :: grp) b).map (v r)).sum := by
      intro b _
      simp only [groupDigits, srcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append]
      ac_rfl
    rw [rowWord_congr hd]
    apply congrArg (rowWord _ f₀)
    cases hs : stationary u <;> simp [hs, Nat.succ_mul, add_comm]

end QED.FourLoop.GroupV.Relations.MoveRowProof
