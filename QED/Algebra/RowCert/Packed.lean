/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit

/-!
# Blocks from packed lists of labels

A number `z` contains `n` entries, the first one lowest. An entry is a label of `b` bits and the
coefficients of `y^0, …, y^(s-1)`, each plus `2^(w-1)` in `w` bits. `unpack` reads the entries as
labels with polynomials, as they stand in the blocks of a certificate, and adds a number `U` to
each label. `unpack_eq` is the result as a list, `sideVal_unpack` its value.
-/

@[expose] public section

open QED.Algebra.CompactCert (force force_eq)

namespace QED.Algebra.RowCert

/-- The coefficients in `v` of the powers of `y` from `y^j` on. -/
def unpackC (w s j v : ℕ) : Poly :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Poly) (fun _ _ => [])
    (fun _ ih j v => force (Nat.mod v (Nat.pow 2 w)) fun c =>
      force (Nat.div v (Nat.pow 2 w)) fun v => force j fun j =>
        (0, j, Int.subNatNat c (Nat.pow 2 (Nat.pred w))) :: ih (Nat.succ j) v) s j v

/-- The entries of `z`, before the list `a`. -/
def unpack (U b s w n z : ℕ) (a : Side) : Side :=
  Nat.rec (motive := fun _ => ℕ → Side) (fun _ => a)
    (fun _ ih z => force (Nat.add (Nat.mod z (Nat.pow 2 b)) U) fun κ =>
      force (Nat.div z (Nat.pow 2 b)) fun v => (κ, unpackC w s 0 v) ::
        force (Nat.div v (Nat.pow 2 (Nat.mul s w))) ih) n z

theorem unpackC_succ (w s j v : ℕ) : unpackC w (s + 1) j v =
    (0, j, ((v % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1)) :: unpackC w s (j + 1) (v / 2 ^ w) := by
  have h : unpackC w (s + 1) j v = force (v % 2 ^ w) fun c => force (v / 2 ^ w) fun v =>
      force j fun j => (0, j, Int.subNatNat c (2 ^ (w - 1))) :: unpackC w s (j + 1) v := rfl
  rw [h, force_eq, force_eq, force_eq, Int.subNatNat_eq_coe]
  push_cast
  rfl

theorem unpack_succ (U b s w n z : ℕ) (a : Side) : unpack U b s w (n + 1) z a =
    (z % 2 ^ b + U, unpackC w s 0 (z / 2 ^ b)) :: unpack U b s w n (z / 2 ^ (b + s * w)) a := by
  have h : unpack U b s w (n + 1) z a = force (z % 2 ^ b + U) fun κ => force (z / 2 ^ b) fun v =>
      (κ, unpackC w s 0 v) :: force (v / 2 ^ (s * w)) fun z => unpack U b s w n z a := rfl
  rw [h, force_eq, force_eq, force_eq, Nat.div_div_eq_div_mul, ← pow_add]

theorem unpackC_eq (w s j v : ℕ) : unpackC w s j v =
    (List.range s).map fun i => (0, j + i, ((v / 2 ^ (i * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1)) := by
  induction s generalizing j v with
  | zero => rfl
  | succ s ih =>
    rw [unpackC_succ, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [zero_mul, pow_zero, Nat.div_one, add_zero]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, Nat.div_div_eq_div_mul, ← pow_add]
    rw [show w + i * w = (i + 1) * w by ring, show j + 1 + i = j + (i + 1) by ring]

/-- **The entries of a packed list.** -/
theorem unpack_eq (U b s w n z : ℕ) (a : Side) : unpack U b s w n z a =
    ((List.range n).map fun i => (z / 2 ^ (i * (b + s * w)) % 2 ^ b + U,
      (List.range s).map fun j =>
        (0, j, ((z / 2 ^ (i * (b + s * w)) / 2 ^ (b + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1)))) ++
      a := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [unpack_succ, ih, unpackC_eq, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons_append]
    simp only [zero_mul, pow_zero, Nat.div_one, zero_add, Nat.div_div_eq_div_mul, ← pow_add]
    refine congrArg _ (congrArg (· ++ a) (List.map_congr_left fun i _ => ?_))
    simp only [Function.comp, show b + s * w + i * (b + s * w) = (i + 1) * (b + s * w) by ring,
      ← add_assoc]

theorem eval_unpackC (w s j v : ℕ) (x y : ℂ) : Poly.eval x y (unpackC w s j v) =
    ∑ i ∈ Finset.range s,
      (((v / 2 ^ (i * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1) : ℤ) * y ^ (j + i) := by
  induction s generalizing j v with
  | zero => rfl
  | succ s ih =>
    rw [unpackC_succ, Finset.sum_range_succ']
    have h := ih (j + 1) (v / 2 ^ w)
    simp only [Poly.eval, List.map_cons, List.sum_cons] at h ⊢
    rw [h, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w + i * w = (i + 1) * w by ring,
        show j + 1 + i = j + (i + 1) by ring]
    · simp

/-- **The value of the entries of a packed list.** -/
theorem sideVal_unpack (I : ℕ → ℂ) (x y : ℂ) (U b s w n z : ℕ) (a : Side) :
    sideVal I x y (unpack U b s w n z a) = ∑ i ∈ Finset.range n,
      (∑ j ∈ Finset.range s, (((z / 2 ^ (i * (b + s * w)) / 2 ^ (b + j * w) % 2 ^ w : ℕ) : ℤ) -
        2 ^ (w - 1) : ℤ) * y ^ j) * I (z / 2 ^ (i * (b + s * w)) % 2 ^ b + U) +
          sideVal I x y a := by
  induction n generalizing z with
  | zero => simp [unpack]
  | succ n ih =>
    have h := ih (z / 2 ^ (b + s * w))
    rw [unpack_succ, Finset.sum_range_succ', add_right_comm]
    rw [sideVal] at h ⊢
    rw [List.map_cons, List.sum_cons, h, add_comm, eval_unpackC]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul z, ← pow_add,
        show b + s * w + i * (b + s * w) = (i + 1) * (b + s * w) by ring]
    · simp only [zero_mul, pow_zero, Nat.div_one, zero_add, Nat.div_div_eq_div_mul, ← pow_add]

end QED.Algebra.RowCert
