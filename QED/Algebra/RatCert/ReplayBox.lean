/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Replay
public import QED.Algebra.RowCert.Main
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Masks and boxes of digits

The numbers of the test are sums of digits at the places of a box. Copies of a number, the bias and
the mask are written as such sums, and a number that passes the mask has its digits in the box.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay
open Finset

/-- The digit of `v` at the power `i` of `z`, the power `j` of `e` and the lane `t`. -/
noncomputable def digit (p : PackParams) (v i j t : ℕ) : ℕ :=
    v / 2 ^ (p.w * (i + p.nz * (j + p.nh * t))) % 2 ^ p.w

/-- Digits, rows and lanes fit their widths. -/
noncomputable def ParamsFit (p : PackParams) : Prop := p.ht + 1 ≤ p.w ∧ p.zm ≤ p.nz ∧ p.em ≤ p.nh

/-- `v` has bits only at the places of the mask. -/
noncomputable def inMask (p : PackParams) (v : ℕ) : Bool := Nat.beq (Nat.land v (maskNumber p)) v

/-- Copies of a small number at equal distances. -/
noncomputable def RepEq : Prop := ∀ x p n : ℕ, x < 2 ^ p → copies x p n = ∑ i ∈ range n,
    x * 2 ^ (p * i)

/-- The bias is `2 ^ ht` in each place of the box. -/
noncomputable def BoxBias : Prop := ∀ p : PackParams, ParamsFit p → biasNumber p = ∑ t ∈ range p.ts,
    ∑ j ∈ range p.em,
  ∑ i ∈ range p.zm, 2 ^ p.ht * 2 ^ (p.w * (i + p.nz * (j + p.nh * t)))

/-- A number that passes the mask is the sum of its digits in the box, and these have `ht + 1` bits.
-/
noncomputable def BoxSpec : Prop := ∀ p : PackParams, ParamsFit p → ∀ v : ℕ, inMask p v = true →
  (∀ t < p.ts, ∀ j < p.em, ∀ i < p.zm, digit p v i j t < 2 ^ (p.ht + 1)) ∧
  v = ∑ t ∈ range p.ts, ∑ j ∈ range p.em, ∑ i ∈ range p.zm,
    digit p v i j t * 2 ^ (p.w * (i + p.nz * (j + p.nh * t)))


/-- Moving the start of a sum multiplies it by the corresponding power of two. -/
private theorem sum_shifted (f : ℕ → ℕ) (w start n : ℕ) :
    (∑ i ∈ range n, f i * 2 ^ (w * (start + i))) =
      (∑ i ∈ range n, f i * 2 ^ (w * i)) * 2 ^ (w * start) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_add, pow_add]
  ac_rfl

/-- One step of `doubledCopies` adds a copy of the previous result above its last block. -/
private theorem dup_succ (x w k : ℕ) :
    doubledCopies x w (k + 1) = doubledCopies x w k + doubledCopies x w k * 2 ^ (w * 2 ^ k) := by
  change doubledCopies x w k + (doubledCopies x w k <<< (w * 2 ^ k)) = _
  rw [Nat.shiftLeft_eq]

/-- Before truncation, `doubledCopies` has exactly `2 ^ k` copies. -/
private theorem dup_sum (x w k : ℕ) :
    doubledCopies x w k = ∑ i ∈ range (2 ^ k), x * 2 ^ (w * i) := by
  induction k with
  | zero => simp [show doubledCopies x w 0 = x from rfl]
  | succ k ih =>
    rw [dup_succ, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    rw [sum_shifted (fun _ => x)]

/-- Digits that fit individually give a sum that fits in the total width. -/
private theorem rep_sum_lt {x w : ℕ} (hx : x < 2 ^ w) (n : ℕ) :
    (∑ i ∈ range n, x * 2 ^ (w * i)) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    calc
      _ < 2 ^ (w * n) + x * 2 ^ (w * n) := Nat.add_lt_add_right ih _
      _ = (x + 1) * 2 ^ (w * n) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ (w * n) * 2 ^ w := by
        rw [Nat.mul_comm (2 ^ (w * n))]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hx)

/-- The truncation in `copies` keeps the first `n` copies. -/
theorem repEq : RepEq := by
  intro x w n hx
  change doubledCopies x w (n.log2 + 1) % 2 ^ (w * n) = _
  rw [dup_sum]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_log2_self (n := n)))
  rw [hm, Finset.sum_range_add, sum_shifted (fun _ => x)]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rep_sum_lt hx n)]

/-- A repetition with room for `n` blocks also fits in any wider capacity. -/
private theorem rep_lt_padded (x w : ℕ) {n cap : ℕ} (h : n ≤ cap) :
    copies x w n < 2 ^ (w * cap) := by
  change doubledCopies x w (n.log2 + 1) % 2 ^ (w * n) < _
  exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left w h))

/-- The Boolean conjunction in the parameter check is ordinary conjunction. -/
theorem lazyAnd_eq (a b : Bool) : lazyAnd a b = (a && b) := by
  cases a <;> rfl

/-- The parameter check ensures that digits, rows, and lanes fit their widths. -/
theorem paramsFit_of_admissible {dz de : ℕ} {p : PackParams} (h : paramsAdmissible dz de p = true) :
    ParamsFit p := by
  simp only [paramsAdmissible, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1, (Nat.le_add_right _ _).trans h.2.2.1, (Nat.le_add_right _ _).trans h.2.2.2.1⟩

/-- The three shifts add up to the position of the digit in the box. -/
private theorem box_weight (p : PackParams) (x i j t : ℕ) :
    x * 2 ^ (p.w * i) * 2 ^ (rowBits p * j) * 2 ^ (C p * t) =
      x * 2 ^ (p.w * (i + p.nz * (j + p.nh * t))) := by
  change x * 2 ^ (p.w * i) * 2 ^ ((p.w * p.nz) * j) *
    2 ^ (((p.w * p.nz) * p.nh) * t) = _
  simp only [Nat.mul_add, Nat.mul_assoc, pow_add]

/-- Each digit in the bias box is `2 ^ ht`. -/
theorem boxBias : BoxBias := by
  intro p hp
  obtain ⟨hh, hz, he⟩ := hp
  have digitFits : 2 ^ p.ht < 2 ^ p.w :=
    Nat.pow_lt_pow_right (by decide) hh
  have rowFits : copies (2 ^ p.ht) p.w p.zm < 2 ^ rowBits p :=
    rep_lt_padded _ _ hz
  have laneFits : copies (copies (2 ^ p.ht) p.w p.zm) (rowBits p) p.em < 2 ^ C p :=
    rep_lt_padded _ _ he
  change copies (copies (copies (2 ^ p.ht) p.w p.zm) (rowBits p) p.em) (C p) p.ts = _
  rw [repEq _ _ _ laneFits, repEq _ _ _ rowFits, repEq _ _ _ digitFits]
  simp only [Finset.sum_mul, box_weight]

/-- Block `i` of a number in base `2 ^ w`, starting at the least significant block. -/
private def chunk (w v i : ℕ) : ℕ := v / 2 ^ (w * i) % 2 ^ w

/-- The first block is the remainder modulo the base. -/
private theorem chunk_zero (w v : ℕ) : chunk w v 0 = v % 2 ^ w := by
  simp only [chunk, Nat.mul_zero, pow_zero, Nat.div_one]

/-- Dividing by the base moves every block one place down. -/
private theorem chunk_succ (w v i : ℕ) :
    chunk w v (i + 1) = chunk w (v / 2 ^ w) i := by
  simp only [chunk, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2 ^ w) (2 ^ (w * i))]

/-- Isolating the first block leaves a weighted sum whose indices start at one. -/
private theorem sum_blocks_succ (f : ℕ → ℕ) (w n : ℕ) :
    (∑ i ∈ range (n + 1), f i * 2 ^ (w * i)) =
      f 0 + (∑ i ∈ range n, f (i + 1) * 2 ^ (w * i)) * 2 ^ w := by
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.mul_succ, pow_add, Nat.mul_assoc]
  exact Nat.add_comm _ _

/-- The first block of a nonempty repetition sits below the remaining copies. -/
private theorem rep_succ {m w : ℕ} (hm : m < 2 ^ w) (n : ℕ) :
    copies m w (n + 1) = m + copies m w n * 2 ^ w := by
  rw [repEq m w (n + 1) hm, repEq m w n hm, sum_blocks_succ]

/-- Each block within the repetition contains the repeated value. -/
private theorem chunk_rep {m w n i : ℕ} (hm : m < 2 ^ w) (hi : i < n) :
    chunk w (copies m w n) i = m := by
  induction i generalizing n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    rw [chunk_zero, rep_succ hm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ n =>
      rw [chunk_succ, rep_succ hm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hm, Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- A value that fits in `n` blocks equals the weighted sum of those blocks. -/
private theorem chunks_eq_sum {w n v : ℕ} (hv : v < 2 ^ (w * n)) :
    v = ∑ i ∈ range n, chunk w v i * 2 ^ (w * i) := by
  induction n generalizing v with
  | zero => simpa only [Nat.mul_zero, pow_zero, Nat.lt_one_iff, Finset.sum_range_zero] using hv
  | succ n ih =>
    have hq : v / 2 ^ w < 2 ^ (w * n) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
        simpa only [Nat.mul_succ, pow_add] using hv)
    rw [sum_blocks_succ, chunk_zero]
    simp only [chunk_succ]
    rw [← ih hq]
    exact (Nat.mod_add_div' v (2 ^ w)).symm

/-- Block extraction commutes with bitwise AND. -/
private theorem chunk_and (w v m i : ℕ) :
    chunk w (v &&& m) i = chunk w v i &&& chunk w m i := by
  simp only [chunk, Nat.and_div_two_pow, Nat.and_mod_two_pow]

/-- A repeated mask constrains each block and bounds the number of blocks. -/
private theorem masked_rep_chunks {v m w n : ℕ} (hm : m < 2 ^ w)
    (h : v &&& copies m w n = v) :
    (∀ i < n, chunk w v i &&& m = chunk w v i) ∧
      v = ∑ i ∈ range n, chunk w v i * 2 ^ (w * i) := by
  constructor
  · intro i hi
    have hBlock := congrArg (fun u => chunk w u i) h
    simpa only [chunk_and, chunk_rep hm hi] using hBlock
  · have hFit := Nat.and_lt_two_pow v (rep_lt_padded m w (Nat.le_refl n))
    rw [h] at hFit
    exact chunks_eq_sum hFit

/-- Extracting a block within a larger block adds their offsets. -/
private theorem chunk_nested {w n i : ℕ} (v j : ℕ) (hi : i < n) :
    chunk w (chunk (w * n) v j) i = chunk w v (i + n * j) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [chunk, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hk : k < w
  · have hki : k + w * i < w * n := calc
      _ < w + w * i := Nat.add_lt_add_right hk _
      _ = w * (i + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ w * n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    simp only [hk, hki, decide_true, Bool.true_and, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  · simp only [hk, decide_false, Bool.false_and]

/-- A lane extraction followed by row and cell extractions gives `digit`. -/
private theorem box_chunk (p : PackParams) (v t j i : ℕ) (hj : j < p.nh) (hi : i < p.nz) :
    chunk p.w (chunk (rowBits p) (chunk (C p) v t) j) i = digit p v i j t := by
  change chunk p.w (chunk (p.w * p.nz) (chunk ((p.w * p.nz) * p.nh) v t) j) i =
    chunk p.w v (i + p.nz * (j + p.nh * t))
  rw [chunk_nested v t hj, chunk_nested v (j + p.nh * t) hi]

/-- The mask bounds each digit and gives the weighted expansion of the value. -/
theorem boxSpec : BoxSpec := by
  intro p hp v hsmall
  obtain ⟨hh, hz, he⟩ := hp
  let m := ones (p.ht + 1)
  let rowMask := copies m p.w p.zm
  let laneMask := copies rowMask (rowBits p) p.em
  have maskFits : m < 2 ^ (p.ht + 1) := by
    change 2 ^ (p.ht + 1) - 1 < _
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have digitFits : m < 2 ^ p.w :=
    maskFits.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hh)
  have rowFits : rowMask < 2 ^ rowBits p := rep_lt_padded _ _ hz
  have laneFits : laneMask < 2 ^ C p := rep_lt_padded _ _ he
  have hmask : v &&& copies laneMask (C p) p.ts = v := Nat.eq_of_beq_eq_true hsmall
  obtain ⟨lanes, hPacked⟩ := masked_rep_chunks laneFits hmask
  have rows (t : ℕ) (ht : t < p.ts) := masked_rep_chunks rowFits (lanes t ht)
  have digits (t : ℕ) (ht : t < p.ts) (j : ℕ) (hj : j < p.em) :=
    masked_rep_chunks digitFits ((rows t ht).1 j hj)
  constructor
  · intro t ht j hj i hi
    rw [← box_chunk p v t j i (hj.trans_le he) (hi.trans_le hz)]
    calc
      _ = _ &&& m := ((digits t ht j hj).1 i hi).symm
      _ ≤ m := Nat.and_le_right
      _ < 2 ^ (p.ht + 1) := maskFits
  · calc
      v = ∑ t ∈ range p.ts, chunk (C p) v t * 2 ^ (C p * t) := hPacked
      _ = _ := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        rw [(rows t ht').2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [(digits t ht' j hj').2]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [box_chunk p v t j i (hj'.trans_le he) ((Finset.mem_range.mp hi).trans_le hz),
          box_weight]

/-- Cutting a repetition keeps the first copies. -/
theorem copies_mod {x w n h : ℕ} (hx : x < 2 ^ w) (hn : h ≤ n) : copies x w n % 2 ^ (w * h) = copies
    x w h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [repEq _ _ _ hx, repEq _ _ _ hx, Finset.sum_range_add, sum_shifted (fun _ => x),
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (rep_sum_lt hx h)]

/-- The bias and the mask of the first `h` lanes. -/
theorem cutLanes_mask {p : PackParams} (hp : ParamsFit p) {h : ℕ} (hh : h ≤ p.ts) :
    cutLanes p (biasNumber p) h = biasNumber { p with ts := h } ∧ cutLanes p (maskNumber p) h =
        maskNumber { p with ts := h } :=
  ⟨copies_mod (rep_lt_padded _ _ hp.2.2) hh, copies_mod (rep_lt_padded _ _ hp.2.2) hh⟩

end QED.Algebra.RatCert.Replay

end
