/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChangeChecks1
public import QED.FourLoop.GroupV.OtherFive.EndChangeChecks2
public import QED.FourLoop.GroupV.OtherFive.EndChangeChecks3
public import QED.FourLoop.GroupV.OtherFive.EndIdentRows1
public import QED.FourLoop.GroupV.OtherFive.EndIdentRows2
public import QED.FourLoop.GroupV.OtherFive.EndIdentRows3
import Mathlib.Tactic.LinearCombination

/-!
# The functions with a numerator as labels of the hosts

A product `2 v ⬝ w` of two momenta is an integer combination of the lines and numerators of a host,
of `1` and of `z`. So a label of a further family is a combination of labels of its host, in every
dimension.

* `endRows`: the one hundred and seventy functions with a numerator, from the lists of the rows;
* `endRows_eq`: **the identities**, for `z ≤ 1` and irrational `d > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.GroupV.OtherFive

/-- **The identities of the one hundred and seventy functions with a numerator.** -/
def endRows : List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) :=
  endRows1 ++ (endRows2 ++ (endRows3 ++ (endRows4 ++ (endRows5 ++ (endRows6 ++ (endRows7 ++
  (endRows8 ++ endRows9)))))))

/-- The changes of the loop momenta pass their check, for both signs. -/
theorem endChg_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg s,
    (probS s).chOk ((probS s).tab m.k') m = true := fun s hs => by
  simp only [endChg, List.forall_mem_append]
  exact ⟨endChg1_ok s hs, endChg2_ok s hs, endChg3_ok s hs, endChg4_ok s hs, endChg5_ok s hs,
    endChg6_ok s hs⟩

/-- The rows of the identities pass their check, for both signs. -/
theorem endRows_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ r ∈ endRows, rowOk s r = true := fun s hs => by
  simp only [endRows, List.forall_mem_append]
  exact ⟨endRows1_ok s hs, endRows2_ok s hs, endRows3_ok s hs, endRows4_ok s hs, endRows5_ok s hs,
    endRows6_ok s hs, endRows7_ok s hs, endRows8_ok s hs, endRows9_ok s hs⟩

/-- The labels on the right side of a row belong to the hosts. -/
theorem endRows_host : ∀ r ∈ endRows, ∀ u ∈ r.2.2, u.1 / 16 ^ 14 < 17 := by
  simp only [endRows, List.forall_mem_append]
  exact ⟨endRows1_host, endRows2_host, endRows3_host, endRows4_host, endRows5_host, endRows6_host,
    endRows7_host, endRows8_host, endRows9_host⟩

/-- The list `same11` contains the numbers below eleven. -/
theorem mem_same11 {a : ℕ} : a ∈ same11.map Prod.fst ↔ a < 11 := by
  simp [same11]

/-- The sum of a list of terms does not change without the terms with the coefficient `0`. -/
theorem sum_filter_ne {l : List (ℕ × ℤ)} (f : ℕ × ℤ → ℂ) (hf : ∀ u, u.2 = 0 → f u = 0) :
    ((l.filter fun u => decide (u.2 ≠ 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    by_cases h : u.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons, hf u h,
        zero_add]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih]

/-- The identities for a parameter `t ≥ 0`, with the external square `s t`. -/
theorem rowOk_eq {s : ℤ} (hs : s ∈ [(-1 : ℤ), 1]) {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)}
    (hr : r ∈ endRows) {d t : ℝ} (h0 : 0 < d) (ht : 0 ≤ t)
    (hF : ∀ k < 124, (probS s).Fine d t k) :
    (probS s).packVal 14 d t r.2.1 = (r.2.2.map fun u =>
      (u.2.2 : ℂ) * (((-s : ℤ) * t : ℝ) : ℂ) ^ u.2.1 * (probS s).packVal 14 d t u.1).sum := by
  have h := endRows_ok s hs r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  replace h5 := Nat.le_of_ble_eq_true h5
  set m := chgOf s r.2.1 with hm
  have hmem : m ∈ endChg s := by
    have h9 : r.2.1 / 16 ^ 14 - 17 < (endChg s).length := by
      rw [h1, show (endChg s).length = 107 from rfl]
      omega
    rw [hm, chgOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h9]
    exact List.getElem_mem h9
  have hK : ∀ k < 124, ((probS s).sec k).K = 14 := by
    have : ∀ k < 124, (probAll.sec k).K = 14 := by decide
    exact this
  have hc : (probS s).ChgOk m := Prob.good rfl (endChg_ok s hs m hmem)
  have h10 := Prob.move_pack hc h0 ht (hF _ h2) (hF _ (h3.trans (by norm_num))) (hK _ h2)
    (hK _ (h3.trans (by norm_num))) h1
    (fun a ha h9 => by
      rw [h7, mem_same11] at h9
      have := h6 a ha
      rw [show Nat.blt a 11 = true from Nat.ble_eq_true_of_le h9, Bool.cond_true] at this
      exact h5.trans (Nat.le_of_ble_eq_true this))
    (fun a ha h9 => by
      rw [h7, mem_same11] at h9
      have := h6 a ha
      rw [show Nat.blt a 11 = false from Bool.eq_false_iff.2 fun h => h9 (Nat.le_of_ble_eq_true h),
        Bool.cond_false] at this
      exact Nat.le_of_ble_eq_true this) (by omega)
  rw [h4, Nat.cast_one, one_pow, one_mul] at h10
  rw [h10, ← sum_filter_ne _ fun u hu => by rw [hu, Int.cast_zero, zero_mul, zero_mul]]
  have h11 := (h8.map fun u => (u.2.2 : ℂ) * (t : ℂ) ^ u.2.1 * (probS s).packVal 14 d t u.1).sum_eq
  rw [List.map_map, List.map_map] at h11
  refine h11.trans (congrArg List.sum (List.map_congr_left fun u _ => ?_))
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Every label has a value also in the second notation. -/
theorem fine_neg {d z : ℝ} (k : Fin 124) (h : probAll.Fine d z k) : (probS 1).Fine d (-z) k := by
  unfold Prob.Fine at h ⊢
  rw [sq_probAll] at h
  rw [sq_probS, Int.cast_one, one_mul]
  have h1 := form_probS (-1) 1 z (-z) k
  change ((probS (-1)).sec k |>.form 4 z).Lines _ _ ∧ ((probS (-1)).sec k |>.form 4 z).Valued _ _ _
    at h
  rw [h1] at h
  exact h

/-- **The functions with a numerator as labels of the hosts**, in every dimension. -/
theorem endRows_eq {r : ℕ × ℕ × List (ℕ × ℕ × ℤ)} (hr : r ∈ endRows) {d z : ℝ} (hd : Irr d)
    (h0 : 0 < d) (hz : z ≤ 1) : probAll.packVal 14 d z r.2.1 =
      (r.2.2.map fun u => (u.2.2 : ℂ) * (z : ℂ) ^ u.2.1 * prob.packVal 14 d z u.1).sum := by
  have hF (k : ℕ) (hk : k < 124) : probAll.Fine d z k := by
    rcases hz.lt_or_eq with hz | rfl
    · exact fineAll hd hz ⟨k, hk⟩
    · exact fineAll_one hd ⟨k, hk⟩
  have h1 (u) (hu : u ∈ r.2.2) : prob.packVal 14 d z u.1 = probAll.packVal 14 d z u.1 :=
    (val_host ⟨_, endRows_host r hr u hu⟩ d z u.1 rfl).symm
  rw [List.map_congr_left fun u hu => by rw [h1 u hu]]
  rcases le_or_gt 0 z with h | h
  · have h2 := rowOk_eq (s := -1) (by simp) hr h0 h hF
    simp only [neg_neg, Int.cast_one, one_mul] at h2
    exact h2
  · have h2 := rowOk_eq (s := 1) (by simp) hr h0 (neg_nonneg.2 h.le) fun k hk =>
      fine_neg ⟨k, hk⟩ (hF k hk)
    have h3 : r.2.1 / 16 ^ 14 < 124 := by
      have h := endRows_ok 1 (by simp) r hr
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact h.2.1
    rw [val_neg d z ⟨_, h3⟩ _ rfl, h2]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [val_neg d z ⟨_, (endRows_host r hr u hu).trans (by norm_num)⟩ _ rfl]
    push_cast
    simp

end QED.FourLoop.GroupV.OtherFive
