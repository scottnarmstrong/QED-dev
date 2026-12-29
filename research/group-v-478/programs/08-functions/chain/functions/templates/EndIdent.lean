/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndHosts
import Mathlib.Tactic.LinearCombination

/-!
# The functions with a numerator as labels of the hosts

A product `2 v ⬝ w` of two momenta is an integer combination of the lines and numerators of a host,
of `1` and of `z`. So a label of a further family is a combination of labels of its host, in every
dimension.

* `endChg s`: the combinations, written as changes of the families for the external square `s t`;
* `endRows`: the @@WNUM@@ functions with a numerator. A row has the number of the function, its
  label, and the terms: a label of the host, the power of `z`, and the coefficient;
* `endRows_eq`: **the identities**, for `z ≤ 1` and irrational `d > 0`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace @@NS@@

/-- The unit matrix. -/
def unit5 : List (List ℤ) :=
  [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]

/-- The eleven lines are the same. -/
def same11 : List (ℕ × ℕ) := (List.range 11).map fun a => (a, a)

/-- The change from the family `k` to its host `k'`. The first numerator is the combination `l` of
the forms of the host, where the form `a` has the number `a + 2`, plus the constant `c` and `e`
times the external square `s t`. The other two numerators are the same. -/
def endC (s : ℤ) (k k' : ℕ) (e c : ℤ) (l : List (ℕ × ℤ)) : Chg :=
  ⟨k, k', unit5, unit5, same11, 1, (List.range 4).map fun a => (List.range 11).map fun b =>
    if a = b then 1 else 0, 1, List.replicate 11 (0, []) ++
      [(e, (0, c) :: (1, s * e) :: l), (0, [(14, 1)]), (0, [(15, 1)])]⟩

/-- **The products as combinations of the forms of the hosts**, for the external square `s t`. -/
def endChg (s : ℤ) : List Chg := [
@@changes@@]

/-- **The identities of the @@WNUM@@ functions with a numerator.** -/
def endRows : List (ℕ × ℕ × List (ℕ × ℕ × ℤ)) := [
@@rows@@]

/-- The change for the label `κ`. -/
def chgOf (s : ℤ) (κ : ℕ) : Chg :=
  (endChg s).getD (κ / 16 ^ 14 - 17) (endC s 17 1 0 0 [(13, 1)])

/-- The check of a row: the label belongs to a further family, and the terms are those of the change
of the family. In the terms the parameter is `t` with `z = -s t`. -/
def rowOk (s : ℤ) (r : ℕ × ℕ × List (ℕ × ℕ × ℤ)) : Bool :=
  let m := chgOf s r.2.1
  decide (r.2.1 / 16 ^ 14 = m.k) && (decide (m.k < @@NFAM@@) && (decide (m.k' < 17) &&
@@if squares@@
  (decide (m.D = 1) && (Nat.ble (digSum 14 (m.num 14 r.2.1)) 2 &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 2 (dgt r.2.1 a) else
@@else@@
  (decide (m.D = 1) && (decide (digSum 14 (m.num 14 r.2.1) = 1) &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 1 (dgt r.2.1 a) else
@@fi@@
    Nat.ble (dgt r.2.1 a) 6) &&
  (decide (m.ls = same11) && decide ((((expn m.fs (m.num 14 r.2.1)).filter fun u =>
    decide (u.2 ≠ 0)).map fun u => (m.base 14 r.2.1 - u.1 / 16, u.1 % 16, u.2)).Perm
      (r.2.2.map fun u => (u.1, u.2.1, (-s) ^ u.2.1 * u.2.2)))))))))

/-- The changes of the loop momenta pass their check, for both signs. -/
theorem endChg_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg s,
    (probS s).chOk ((probS s).tab m.k') m = true := by
  decide +kernel

/-- The rows of the identities pass their check, for both signs. -/
theorem endRows_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ r ∈ endRows, rowOk s r = true := by
  decide +kernel

/-- The labels on the right side of a row belong to the hosts. -/
theorem endRows_host : ∀ r ∈ endRows, ∀ u ∈ r.2.2, u.1 / 16 ^ 14 < 17 := by
  decide +kernel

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
    (hF : ∀ k < @@NFAM@@, (probS s).Fine d t k) :
    (probS s).packVal 14 d t r.2.1 = (r.2.2.map fun u =>
      (u.2.2 : ℂ) * (((-s : ℤ) * t : ℝ) : ℂ) ^ u.2.1 * (probS s).packVal 14 d t u.1).sum := by
  have h := endRows_ok s hs r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
@@if squares@@
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  replace h5 := Nat.le_of_ble_eq_true h5
@@else@@
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
@@fi@@
  set m := chgOf s r.2.1 with hm
  have hmem : m ∈ endChg s := by
    have h9 : r.2.1 / 16 ^ 14 - 17 < (endChg s).length := by
      rw [h1, show (endChg s).length = @@NEW@@ from rfl]
      omega
    rw [hm, chgOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h9]
    exact List.getElem_mem h9
  have hK : ∀ k < @@NFAM@@, ((probS s).sec k).K = 14 := by
    have : ∀ k < @@NFAM@@, (probAll.sec k).K = 14 := by decide
    exact this
  have hc : (probS s).ChgOk m := Prob.good rfl (endChg_ok s hs m hmem)
  have h10 := Prob.move_pack hc h0 ht (hF _ h2) (hF _ (h3.trans (by norm_num))) (hK _ h2)
    (hK _ (h3.trans (by norm_num))) h1
    (fun a ha h9 => by
      rw [h7, mem_same11] at h9
      have := h6 a ha
      rw [show Nat.blt a 11 = true from Nat.ble_eq_true_of_le h9, Bool.cond_true] at this
@@if squares@@
      exact h5.trans (Nat.le_of_ble_eq_true this))
@@else@@
      rw [h5]
      exact Nat.le_of_ble_eq_true this)
@@fi@@
    (fun a ha h9 => by
      rw [h7, mem_same11] at h9
      have := h6 a ha
      rw [show Nat.blt a 11 = false from Bool.eq_false_iff.2 fun h => h9 (Nat.le_of_ble_eq_true h),
        Bool.cond_false] at this
      exact Nat.le_of_ble_eq_true this) (by omega)
@@if squares@@
  rw [h4, Nat.cast_one, one_pow, one_mul] at h10
@@else@@
  rw [h4, h5, Nat.cast_one, one_pow, one_mul] at h10
@@fi@@
  rw [h10, ← sum_filter_ne _ fun u hu => by rw [hu, Int.cast_zero, zero_mul, zero_mul]]
  have h11 := (h8.map fun u => (u.2.2 : ℂ) * (t : ℂ) ^ u.2.1 * (probS s).packVal 14 d t u.1).sum_eq
  rw [List.map_map, List.map_map] at h11
  refine h11.trans (congrArg List.sum (List.map_congr_left fun u _ => ?_))
  simp only [Function.comp_apply]
  push_cast
  ring

/-- Every label has a value also in the second notation. -/
theorem fine_neg {d z : ℝ} (k : Fin @@NFAM@@) (h : probAll.Fine d z k) : (probS 1).Fine d (-z) k := by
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
  have hF (k : ℕ) (hk : k < @@NFAM@@) : probAll.Fine d z k := by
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
    have h3 : r.2.1 / 16 ^ 14 < @@NFAM@@ := by
      have h := endRows_ok 1 (by simp) r hr
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact h.2.1
    rw [val_neg d z ⟨_, h3⟩ _ rfl, h2]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [val_neg d z ⟨_, (endRows_host r hr u hu).trans (by norm_num)⟩ _ rfl]
    push_cast
    simp

end @@NS@@
