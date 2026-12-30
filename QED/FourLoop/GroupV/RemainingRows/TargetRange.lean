/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.WholeTarget

/-!
# A range of rows of a stored target, for the evaluation by the kernel

The rows `p` to `q - 1` of a target are read many times. `rowsInRange` finds them quickly: whole
hosts before the range are passed over by their number of chunks, the chunks before the range are
not read, and the 32 rows of a chunk are written down at once. `rowsInRange_eq` says that the result
is `rowsBetween`, if the numbers of chunks are right (`HasChunkCounts`).
-/

open QED.FourLoop.GroupV.TargetRows

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The 256 bits of the first row of a chunk. -/
def firstRowMask : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- The 32 rows of a chunk in front of a list. -/
def chunkRowsThen (s : ℕ) (rest : List ℕ) : List ℕ :=
  Nat.land s firstRowMask :: Nat.land (Nat.shiftRight s 256) firstRowMask ::
  Nat.land (Nat.shiftRight s 512) firstRowMask :: Nat.land (Nat.shiftRight s 768) firstRowMask ::
  Nat.land (Nat.shiftRight s 1024) firstRowMask :: Nat.land (Nat.shiftRight s 1280) firstRowMask ::
  Nat.land (Nat.shiftRight s 1536) firstRowMask :: Nat.land (Nat.shiftRight s 1792) firstRowMask ::
  Nat.land (Nat.shiftRight s 2048) firstRowMask :: Nat.land (Nat.shiftRight s 2304) firstRowMask ::
  Nat.land (Nat.shiftRight s 2560) firstRowMask :: Nat.land (Nat.shiftRight s 2816) firstRowMask ::
  Nat.land (Nat.shiftRight s 3072) firstRowMask :: Nat.land (Nat.shiftRight s 3328) firstRowMask ::
  Nat.land (Nat.shiftRight s 3584) firstRowMask :: Nat.land (Nat.shiftRight s 3840) firstRowMask ::
  Nat.land (Nat.shiftRight s 4096) firstRowMask :: Nat.land (Nat.shiftRight s 4352) firstRowMask ::
  Nat.land (Nat.shiftRight s 4608) firstRowMask :: Nat.land (Nat.shiftRight s 4864) firstRowMask ::
  Nat.land (Nat.shiftRight s 5120) firstRowMask :: Nat.land (Nat.shiftRight s 5376) firstRowMask ::
  Nat.land (Nat.shiftRight s 5632) firstRowMask :: Nat.land (Nat.shiftRight s 5888) firstRowMask ::
  Nat.land (Nat.shiftRight s 6144) firstRowMask :: Nat.land (Nat.shiftRight s 6400) firstRowMask ::
  Nat.land (Nat.shiftRight s 6656) firstRowMask :: Nat.land (Nat.shiftRight s 6912) firstRowMask ::
  Nat.land (Nat.shiftRight s 7168) firstRowMask :: Nat.land (Nat.shiftRight s 7424) firstRowMask ::
  Nat.land (Nat.shiftRight s 7680) firstRowMask :: Nat.land (Nat.shiftRight s 7936) firstRowMask ::
  rest

/-- The list without its first `n` entries. -/
def skip (l : List ℕ) (n : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x xs ih n => bif Nat.beq n 0 then x :: xs else ih (Nat.sub n 1)) l n

/-- The rows of the first `n` chunks and the first `r` rows of the next one. -/
def firstRows (l : List ℕ) (n r : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun s _ ih n => bif Nat.beq n 0 then (chunkRowsThen s []).take r
      else chunkRowsThen s (ih (Nat.sub n 1))) l n

/-- Several lists one after the other, without the first `n` entries. The second number of each pair
is the length of its list. -/
def skipLists (l : List (List ℕ × ℕ)) (n : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun x xs ih n => bif Nat.ble x.2 n then ih (Nat.sub n x.2)
      else List.append (skip x.1 n) (xs.flatMap Prod.fst)) l n

/-- The chunks of all hosts, each host with its number of chunks. -/
def chunksWithCounts (D : Data) (counts : List ℕ) : List (List ℕ × ℕ) :=
  (List.finRange 17).map fun h => (D.B h, counts.getD h 0)

/-- `counts` are the numbers of chunks of the 17 hosts. -/
def HasChunkCounts (D : Data) (counts : List ℕ) : Prop :=
  ((chunksWithCounts D counts).all fun x => Nat.beq x.1.length x.2) = true

/-- The number of all chunks is the sum of the numbers for the 17 hosts. -/
theorem HasChunkCounts.length_allChunks {D : Data} {counts : List ℕ} (h : HasChunkCounts D counts) :
    (allChunks D).length = ((List.finRange 17).map fun k => counts.getD k 0).sum := by
  rw [HasChunkCounts, chunksWithCounts, List.all_map, List.all_eq_true] at h
  rw [allChunks, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun k hk => Nat.eq_of_beq_eq_true (h k hk))

/-- **The rows `p` to `q - 1` of the target**, for the evaluation by the kernel. -/
def rowsInRange (D : Data) (counts : List ℕ) (p q : ℕ) : List ℕ :=
  skip (firstRows (skipLists (chunksWithCounts D counts) (Nat.div p 32))
    (Nat.sub (Nat.div q 32) (Nat.div p 32)) (Nat.mod q 32)) (Nat.mod p 32)

/-! ### The same rows as before -/

/-- The rows of a chunk. -/
private theorem chunkRowsThen_eq (s : ℕ) (rest : List ℕ) :
    chunkRowsThen s rest = chunkRows s ++ rest := by
  have h (i : ℕ) : Nat.land (Nat.shiftRight s i) firstRowMask = s / 2 ^ i % 2 ^ 256 := by
    change s >>> i &&& firstRowMask = _
    rw [show firstRowMask = 2 ^ 256 - 1 by norm_num [firstRowMask], Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  have h0 : Nat.land s firstRowMask = s / 2 ^ 0 % 2 ^ 256 := h 0
  simp only [chunkRowsThen, chunkRows, rowAt, h, h0, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, Nat.mul_zero, Nat.mul_one, Nat.reduceMul]

/-- `skip` is `List.drop`. -/
private theorem skip_eq (l : List ℕ) : ∀ n, skip l n = l.drop n := by
  induction l with
  | nil => intro n; exact List.drop_nil.symm
  | cons x xs ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n

/-- `firstRows` is the beginning of all rows. -/
private theorem firstRows_eq {r : ℕ} (hr : r ≤ 32) (l : List ℕ) :
    ∀ n, firstRows l n r = (l.flatMap chunkRows).take (32 * n + r) := by
  induction l with
  | nil => intro n; exact List.take_nil.symm
  | cons s l ih =>
    intro n
    cases n with
    | zero =>
      change (chunkRowsThen s []).take r = _
      rw [chunkRowsThen_eq, List.append_nil, List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
        List.take_append_of_le_length hr]
    | succ n =>
      change chunkRowsThen s (firstRows l n r) = _
      rw [chunkRowsThen_eq, ih, List.flatMap_cons,
        show 32 * (n + 1) + r = (chunkRows s).length + (32 * n + r) by
          rw [show (chunkRows s).length = 32 from rfl]; ring,
        List.take_length_add_append]

/-- `skipLists` is `List.drop` for the joined lists. -/
private theorem skipLists_eq (l : List (List ℕ × ℕ)) :
    (l.all fun x => Nat.beq x.1.length x.2) = true →
      ∀ n, skipLists l n = (l.flatMap Prod.fst).drop n := by
  induction l with
  | nil => intro _ n; exact List.drop_nil.symm
  | cons x l ih =>
    intro h n
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 : x.1.length = x.2 := Nat.eq_of_beq_eq_true h.1
    change (bif Nat.ble x.2 n then skipLists l (Nat.sub n x.2)
      else skip x.1 n ++ l.flatMap Prod.fst) = _
    rw [List.flatMap_cons, List.drop_append, h1]
    cases h2 : Nat.ble x.2 n with
    | true =>
      have h2 := Nat.le_of_ble_eq_true h2
      rw [Bool.cond_true, ih h.2, List.drop_of_length_le (h1.trans_le h2), List.nil_append]
      rfl
    | false =>
      have h2 : n < x.2 := Nat.lt_of_not_le fun h3 => by
        rw [Nat.ble_eq_true_of_le h3] at h2; exact absurd h2 (by simp)
      rw [Bool.cond_false, skip_eq, Nat.sub_eq_zero_of_le h2.le, List.drop_zero]

/-- **The range of rows**, by its definition and by the fast one. -/
theorem rowsInRange_eq {D : Data} {counts : List ℕ} (h : HasChunkCounts D counts) {p q : ℕ}
    (hpq : p ≤ q) : rowsInRange D counts p q = rowsBetween (allChunks D) p q := by
  have h1 : (chunksWithCounts D counts).flatMap Prod.fst = allChunks D := by
    rw [chunksWithCounts, List.flatMap_map]; rfl
  have h2 := drop_flatMap_of_length (f := chunkRows) (n := 32) (fun _ => rfl) (allChunks D)
    (p / 32) 0
  have h3 := Nat.div_le_div_right (c := 32) hpq
  have h4 := Nat.div_add_mod p 32
  have h5 := Nat.div_add_mod q 32
  change skip (firstRows (skipLists (chunksWithCounts D counts) (p / 32)) (q / 32 - p / 32)
    (q % 32)) (p % 32) = _
  rw [skip_eq, firstRows_eq (Nat.mod_lt q (by norm_num)).le, skipLists_eq _ h, h1, rowsBetween]
  rw [List.drop_zero, Nat.add_zero] at h2
  rw [← h2, List.drop_take, List.drop_drop, h4,
    show 32 * (q / 32 - p / 32) + q % 32 - p % 32 = q - p by omega]

end QED.FourLoop.GroupV.RemainingRows
