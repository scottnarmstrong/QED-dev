/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationWeights

/-!
# Relation Decoding

How to decode a segment of packed coefficients and label shifts.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- Applies a function to the indexed list element and its index, with a default. -/
def indexed {α R : Type*} (z : R) (l : List α) (g : α → ℕ → R) (i : ℕ) : R :=
  l[i]?.elim z (g · i)

/-- A sum over the entries of a list with their indices, starting at `j`, is a sum over the
indices. -/
theorem zip_sum {α R : Type*} [AddCommMonoid R] (l : List α) (g : α → ℕ → R) (j : ℕ) :
    ((l.zipIdx j).map fun u => g u.1 u.2).sum =
      ∑ i ∈ range l.length, indexed 0 l (fun a i => g a (j + i)) i := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ']
    rw [indexed, List.getElem?_cons_zero, Option.elim_some, Nat.add_zero, add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by
      simp only [indexed, List.getElem?_cons_succ, show j + 1 + i = j + (i + 1) by omega]

/-- Packs the values assigned to the entries of a segment. -/
def lane {α : Type*} (l : List α) (z : ℕ) (g : α → ℕ → ℕ) : ℕ → ℕ
  | 0 => z
  | i + 1 => indexed 0 l g i

/-- Beyond the list `indexed` gives the default. -/
theorem indexed_none {α R : Type*} (z : R) (l : List α) (g : α → ℕ → R) {i : ℕ}
    (h : l.length ≤ i) : indexed z l g i = z := by
  rw [indexed, List.getElem?_eq_none (by omega)]
  rfl

/-- Below the length of the list `indexed` applies the function to the entry. -/
theorem indexed_eq {α R : Type*} (z : R) (l : List α) (g : α → ℕ → R) {i : ℕ}
    (h : i < l.length) : indexed z l g i = g l[i] i := by
  rw [indexed, List.getElem?_eq_getElem h]; rfl

private theorem indexed_pack {α : Type*} {l : List α} {n : ℕ} (hn : l.length ≤ n) (g : α → ℕ → ℕ) :
    pack 192 n (indexed 0 l g) =
      ((l.zipIdx).map fun u => g u.1 u.2 * 2 ^ (192 * u.2)).sum := by
  rw [zip_sum l (fun a i => g a i * 2 ^ (192 * i)) 0]
  simp only [Nat.zero_add]
  have he : ∀ i, indexed 0 l g i * 2 ^ (192 * i) =
      if i < l.length then indexed 0 l (fun a i => g a i * 2 ^ (192 * i)) i else 0 := by
    intro i
    by_cases hi : i < l.length
    · rw [ite_eq_left hi, indexed_eq _ _ _ hi, indexed_eq _ _ _ hi]
    · rw [ite_eq_right hi, indexed_none _ _ _ (by omega), zero_mul]
  change (∑ i ∈ range n, _) = _
  simp only [he]
  have h := pack_extend (w := 0) hn (indexed 0 l (fun a i => g a i * 2 ^ (192 * i)))
  simp only [pack, Nat.zero_mul, pow_zero, mul_one] at h
  exact h

/-- The packing of the lanes of a segment is the value of the first lane plus the values of the
entries, each in its lane. -/
theorem lane_pack {α : Type*} {l : List α} {st : ℕ} (hn : l.length < st)
    (z : ℕ) (g : α → ℕ → ℕ) :
    pack 192 st (lane l z g) =
      z + ((l.zipIdx).map fun u => g u.1 u.2 * 2 ^ (192 * (u.2 + 1))).sum := by
  cases st with
  | zero => omega
  | succ n =>
    rw [pack_succ]
    change z + pack 192 n (indexed 0 l g) * 2 ^ 192 = _
    rw [indexed_pack (by omega), ← List.sum_map_mul_right]
    apply congrArg (z + ·)
    exact congrArg List.sum (List.map_congr_left fun u _ => by
      simp only [Nat.mul_succ, pow_add, mul_assoc])

/-- Shifting the packing of the indexed values by one lane gives the packing of the lanes with
first value zero. -/
theorem pack_shift {α : Type*} {l : List α} {st : ℕ} (hn : l.length < st)
    (g : α → ℕ → ℕ) :
    pack 192 st (indexed 0 l g) * 2 ^ 192 = pack 192 st (lane l 0 g) := by
  cases st with
  | zero => omega
  | succ n =>
    rw [pack_succ 192 n (lane l 0 g), pack_last 192 n (indexed 0 l g), indexed_none _ _ _ (by
        omega)]
    simp only [lane, zero_mul, add_zero, zero_add]

/-- The template factors whose indices pass the given test. -/
def select (b : ℕ → Bool) (u : Ln) : List (ℕ × ℕ) := u.f.filter (fun p => b p.1)

private theorem select_bound (b : ℕ → Bool) (u : Ln) :
    ((select b u).map Prod.snd).sum ≤ (u.f.map Prod.snd).sum := by
  unfold select
  generalize u.f = ws
  induction ws with
  | nil => exact le_rfl
  | cons p ws ih =>
    cases hb : b p.1
    · simpa [hb] using ih.trans (Nat.le_add_left _ p.2)
    · simpa [hb] using Nat.add_le_add_left ih p.2

private theorem select_mem {b : ℕ → Bool} {u : Ln} {p : ℕ × ℕ} (h : p ∈ select b u) : p ∈ u.f :=
  (List.mem_filter.mp h).1

/-- The packed factor word for the selected variables in a segment. -/
def encodedFactor (b : ℕ → Bool) (l : List Ln) :=
  (l.zipIdx.map fun u =>
    (u.1.f.map fun w => if b w.1 then w.2 * 2 ^ (192 * (u.2 + 1) - 16 - 8 * w.1) else 0).sum).sum

/-- The sum over a filtered list is the sum over the whole list of the values that pass the test,
and zero for the others. -/
theorem sum_filter_map {α : Type*} (f : α → Bool) (g : α → ℕ) (l : List α) :
    ((l.filter f).map g).sum = (l.map fun x => if f x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih]

private theorem encodedFactor_eq {l : List Ln} {st : ℕ} (hn : l.length < st) (b : ℕ → Bool)
    (hf : ∀ u ∈ l, ∀ w ∈ u.f, w.1 < 14) :
    encodedFactor b l = pack 192 st (indexed 0 l (fun a _ => factor (select b a))) * 2 ^ 72 := by
  rw [encodedFactor, indexed_pack (hn.le), ← List.sum_map_mul_right]
  apply congrArg List.sum
  refine List.map_congr_left fun u hu => ?_
  simp only [factor, weighted, select, sum_filter_map]
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hm := List.mem_zipIdx_iff_getElem?.mp hu
  have hj := hf u.1 (List.mem_of_getElem? hm) p hp
  split
  · simp only [mul_assoc, ← pow_add]
    exact congrArg (fun z => p.2 * 2 ^ z) (by omega)
  · simp

private theorem pack_indexed_mul {α : Type*} (l : List α) (st x y : ℕ) (g : α → ℕ → ℕ) :
    x * pack 192 st (indexed 0 l g) * y =
      pack 192 st (indexed 0 l (fun a i => x * g a i * y)) := by
  rw [mul_comm x, ← pack_mul, ← pack_mul]
  apply pack_congr
  intro i hi
  by_cases ht : i < l.length
  · rw [indexed_eq _ _ _ ht, indexed_eq _ _ _ ht, mul_comm x]
  · rw [indexed_none _ _ _ (by omega), indexed_none _ _ _ (by omega), zero_mul, zero_mul]

/-- The product of a number with the encoded factor of a segment is the packing of the upper
contributions plus the lower contributions, lane by lane. -/
theorem factor_product {l : List Ln} {st : ℕ} (hn : l.length < st) (b : ℕ → Bool)
    (hf : ∀ u ∈ l, ∀ w ∈ u.f, w.1 < 14) (x : ℕ) :
    x * encodedFactor b l =
      pack 192 st (fun i => lane l 0 (fun u _ => upper (select b u) x) i +
        indexed 0 l (fun u _ => lower (select b u) x * 2 ^ 72) i) := by
  rw [encodedFactor_eq hn b hf, ← mul_assoc, pack_indexed_mul, pack_add,
    ← pack_shift hn (fun u _ => upper (select b u) x)]
  rw [← pack_mul 192 st (2 ^ 192) (indexed 0 l (fun u _ => upper (select b u) x)), ← pack_add]
  apply pack_congr
  intro i hi
  by_cases ht : i < l.length
  · simp only [indexed_eq _ _ _ ht]
    rw [factor_split _ (fun p hp => hf _ (List.getElem_mem ht) _ (select_mem hp)), add_mul,
      mul_assoc _ (2 ^ 120), ← pow_add]
  · simp only [indexed_none _ _ _ (show l.length ≤ i by omega), zero_mul, add_zero]

/-- The sum of the upper and lower contributions in each lane is below `2 ^ 192`. -/
theorem lane_factor_lt {l : List Ln} (b : ℕ → Bool)
    (hf : ∀ u ∈ l, ∀ w ∈ u.f, w.1 < 14) (hw : ∀ u ∈ l, (u.f.map Prod.snd).sum ≤ 32)
    {v : ℕ → ℕ} (hv : ∀ j < 14, v j ≤ 7) (H : ℕ) (hx : bytes v + H * 2 ^ 128 < 2 ^ 175)
    (i : ℕ) :
    lane l 0 (fun u _ => upper (select b u) (bytes v + H * 2 ^ 128)) i +
        indexed 0 l (fun u _ => lower (select b u) (bytes v + H * 2 ^ 128) * 2 ^ 72) i < 2 ^ 192 :=
            by
  have h₁ : lane l 0 (fun u _ => upper (select b u) (bytes v + H * 2 ^ 128)) i ≤ 2 ^ 164 := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ j =>
      simp only [lane]
      by_cases hj : j < l.length
      · rw [indexed_eq _ _ _ hj]
        exact upper_bound ((select_bound _ _).trans (hw _ (List.getElem_mem hj))) hx
      · rw [indexed_none _ _ _ (by omega)]
        exact Nat.zero_le _
  have h₂ : indexed 0 l (fun u _ => lower (select b u) (bytes v + H * 2 ^ 128) * 2 ^ 72) i * 255
      ≤ 224 * 2 ^ 192 := by
    by_cases hi : i < l.length
    · rw [indexed_eq _ _ _ hi, mul_right_comm]
      have hb := lower_bound (ws := select b l[i]) (fun p hp => hf _ (List.getElem_mem hi) _
          (select_mem hp))
        ((select_bound _ _).trans (hw _ (List.getElem_mem hi))) hv H
      have := Nat.mul_le_mul_right (2 ^ 72) hb
      rwa [mul_assoc 224, ← pow_add] at this
    · rw [indexed_none _ _ _ (by omega), zero_mul]
      exact Nat.zero_le _
  omega

/-- Selects the lanes of the segment with nonempty factor lists. -/
def maskI (l : List Ln) := lane l 0 (fun u _ => if u.f.isEmpty then 0 else 255)
/-- The constant part of a relation lane, including the shift, row number and sign. -/
def constI (J : ℕ) (u : Ln) (t : ℕ) : ℕ :=
  u.up * 2 ^ 16 + (J + t) * 2 ^ 133 + u.c + (if u.neg then 2 ^ 190 else 0)

/-- The values of the mask are below `2 ^ 192`. -/
theorem maskI_lt (l : List Ln) (i : ℕ) : maskI l i < 2 ^ 192 := by
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i =>
    simp only [maskI, lane]
    by_cases hi : i < l.length
    · rw [indexed_eq _ _ _ hi]; split <;> decide
    · rw [indexed_none _ _ _ (by omega)]; exact Nat.zero_lt_succ _

/-- The masked product gives the weighted exponent sum in every relation lane. -/
theorem factor_mask {l : List Ln} {st : ℕ} (hn : l.length < st) (b : ℕ → Bool)
    (hf : ∀ u ∈ l, ∀ w ∈ u.f, w.1 < 14) (hw : ∀ u ∈ l, (u.f.map Prod.snd).sum ≤ 32)
    {v : ℕ → ℕ} (hv : ∀ j < 14, v j ≤ 7) (H : ℕ) (hx : bytes v + H * 2 ^ 128 < 2 ^ 175) :
    (bytes v + H * 2 ^ 128) * encodedFactor b l &&& pack 192 st (maskI l) =
      pack 192 st (lane l 0 (fun u _ => weighted (select b u) v)) := by
  rw [factor_product hn b hf, land_pack _ _ _ _ (fun j _ => maskI_lt l j)]
  apply pack_congr
  intro i hi
  rw [digit_pack (fun j _ => lane_factor_lt b hf hw hv H hx j) hi]
  cases i with
  | zero => simp [maskI, lane]
  | succ i =>
    simp only [maskI, lane]
    by_cases ht : i < l.length
    · rw [indexed_eq _ _ _ ht, indexed_eq _ _ _ ht]
      rw [indexed_eq _ _ _ ht]
      split
      · rename_i he
        have he' : l[i].f = [] := List.isEmpty_iff.mp he
        simp [select, he', weighted]
      · rw [show (255 : ℕ) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        have he (y : ℕ) : y * 2 ^ 72 = (y * 2 ^ 64) * 256 := by
          rw [mul_assoc, ← show (2 : ℕ) ^ 8 = 256 by rfl, ← pow_add]
        have hm : indexed 0 l (fun u _ => lower (select b u) (bytes v + H * 2 ^ 128) * 2 ^ 72) (i+1)
            = indexed 0 l (fun u _ => lower (select b u) (bytes v + H * 2 ^ 128)) (i+1) * 2 ^ 72 :=
                by
          by_cases ha : i+1 < l.length
          · rw [indexed_eq _ _ _ ha, indexed_eq _ _ _ ha]
          · rw [indexed_none _ _ _ (by omega), indexed_none _ _ _ (by omega), zero_mul]
        rw [hm, he, Nat.add_mul_mod_self_right]
        exact upper_mod (fun p hp => hf _ (List.getElem_mem ht) _ (select_mem hp))
          ((select_bound _ _).trans (hw _ (List.getElem_mem ht))) hv H
    · simp only [indexed_none _ _ _ (show l.length ≤ i by omega), Nat.and_zero,
        zero_add]

end QED.FourLoop.GroupV.Relations.RelationRowProof
