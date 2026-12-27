/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Compact
public import QED.DimReg.GaussCert.Target

/-!
# The left side of a compact certificate as a combination of labels

`checkT` proves that a combination of products of linear forms is a combination of values of packed
labels. The left side of a compact certificate is a combination of the values `secVal`, with index
vectors as lists. `tgLabels` writes the second as the first, and `tgLabels_sum` proves that both
have the same value.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

variable {P : Prob} {d t : ℝ} {k : ℕ}

/-- The label of the sector `k` with the powers `n`. -/
noncomputable def packLab (k : ℕ) (n : List ℤ) : ℕ := k * 16 ^ 9 + shPack n

/-- The left side of a certificate as a combination of labels of the sector `k`. The third variable
is not used. -/
noncomputable def tgLabels (k : ℕ) (l : List (List ℤ × Poly3)) : List (ℕ × List (ℕ × ℕ × ℤ)) :=
  l.map fun u => (packLab k u.1, u.2.map fun w =>
    (w.1, w.2.1, if u.1.sum % 2 = 0 then w.2.2.2 else -w.2.2.2))

/-- The powers are in range, those from the number `N` on are not positive, and the third variable
does not occur. -/
def tgOk (N : ℕ) (l : List (List ℤ × Poly3)) : Bool :=
  l.all fun u => decide (u.1.length = 9) && ((List.range 9).all (fun j =>
    decide (-6 ≤ u.1.getD j 0 ∧ u.1.getD j 0 ≤ 9 ∧ (N ≤ j → u.1.getD j 0 ≤ 0))) &&
      u.2.all fun w => decide (w.2.2.1 = 0))

theorem dgt_shPack : ∀ (n : List ℤ), (∀ x ∈ n, -6 ≤ x ∧ x ≤ 9) → ∀ j < n.length,
    dgt (shPack n) j = (n.getD j 0 + 6).toNat
  | [], _, j, hj => absurd hj j.not_lt_zero
  | x :: n, h, j, hj => by
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    rw [shPack_cons]
    rcases j with _ | j
    · rw [dgt_zero, Nat.add_mul_mod_self_left, List.getD_cons_zero, Nat.mod_eq_of_lt (by omega)]
    · rw [dgt_succ, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add,
        List.getD_cons_succ]
      exact dgt_shPack n (fun y hy => h y (List.mem_cons_of_mem _ hy)) j
        (Nat.lt_of_succ_lt_succ hj)

theorem shPack_lt : ∀ (n : List ℤ), (∀ x ∈ n, -6 ≤ x ∧ x ≤ 9) → shPack n < 16 ^ n.length
  | [], _ => by decide
  | x :: n, h => by
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    have h3 := shPack_lt n fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [shPack_cons, List.length_cons, pow_succ]
    omega

theorem sum_vec {N : ℕ} {n : List ℤ} (h : n.length = N) : ∑ j, vec N n j = n.sum := by
  subst h
  rw [← Fin.sum_univ_getElem]
  exact Finset.sum_congr rfl fun j _ => by simp [vec, List.getD_eq_getElem?_getD]

theorem neg_one_zpow_mod (s : ℤ) (c : ℂ) :
    (-1 : ℂ) ^ s * c = if s % 2 = 0 then c else -c := by
  split_ifs with h
  · rw [Even.neg_one_zpow (Int.even_iff.2 h), one_mul]
  · rw [Odd.neg_one_zpow (Int.odd_iff.2 (by omega)), neg_one_mul]

/-- **The left side of a certificate** is the combination of labels. -/
theorem tgLabels_sum (h9 : (P.sec k).N + (P.sec k).M = 9) {l : List (List ℤ × Poly3)}
    (h : tgOk (P.sec k).N l = true) (z : ℂ) :
    ((tgLabels k l).map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum =
      (l.map fun u => u.2.eval (d : ℂ) (t : ℂ) z * secVal P d t k (vec 9 u.1)).sum := by
  rw [tgLabels, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  have h1 := List.all_eq_true.1 h u hu
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
  obtain ⟨hl, hr, hw⟩ := h1
  have hr' : ∀ x ∈ u.1, -6 ≤ x ∧ x ≤ 9 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h2 := hr i (hi.trans_eq hl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h2
    exact ⟨h2.1, h2.2.1⟩
  have hlt : shPack u.1 < 16 ^ 9 := (shPack_lt u.1 hr').trans_eq (by rw [hl])
  have hsec : packLab k u.1 / 16 ^ 9 = k := by
    rw [packLab, add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hlt, zero_add]
  have hidx : idx 9 (packLab k u.1) = vec 9 u.1 := by
    funext j
    have h2 := hr j j.2
    rw [idx, vec, packLab, dgt_add_mul k 9 _ j j.2, dgt_shPack u.1 hr' j (j.2.trans_eq hl.symm)]
    omega
  have hsum : ∑ j, vec 9 u.1 j = u.1.sum := sum_vec hl
  have hv := secVal_idx (d := d) (t := t) h9 hsec fun j hj => by
    rw [hidx]; exact (hr j j.2).2.2 hj
  rw [hidx, hsum] at hv
  have hp : (-1 : ℂ) ^ u.1.sum * u.2.eval (d : ℂ) (t : ℂ) z = evL (u.2.map fun w =>
      (w.1, w.2.1, if u.1.sum % 2 = 0 then w.2.2.2 else -w.2.2.2)) (d : ℂ) (t : ℂ) := by
    rw [Poly3.eval, evL, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun w hw' => ?_)
    rw [hw w hw', pow_zero, mul_one, mul_assoc, ← mul_assoc, neg_one_zpow_mod]
    simp only [Function.comp_apply]
    split_ifs <;> push_cast <;> ring
  rw [hv, Function.comp_apply, ← hp]
  ring

end QED.DimReg.GaussCert

end
