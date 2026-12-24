/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordRename
public import QED.ThreeLoopE.SetEI1H8Roots
public import QED.ThreeLoopE.SetEI1IdRows
public import QED.ThreeLoopE.SetEI1Link
import Mathlib.Tactic.FieldSimp

/-!
# The values of the terms in the common table: words and constants

`i1IdL h D k m` is the increasing list of the positive roots of the kernels of the table `i1IdT`.

* `i1IdH_of_fib`: a word of another table, glued at some of these roots, is a word of `i1IdT`, if
  the fibrations agree after a renaming of the letters.
* `i1Id_log`, `i1Id_dilog`: the constants of the terms, `log c` and `dilogI (1 - c)` for a letter
  `c` of the table, are the words `-[c]` and `-[1, c]`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog QED.Polylog.MwordSum
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The positive roots of the kernels of `i1IdT`. -/
noncomputable def i1IdZ (h D k m : ℝ) : Finset ℝ :=
  ((Finset.range 21).image fun j => -i1IdKer h D k m j).filter (0 < ·)

/-- The positive roots of the kernels of `i1IdT`, as an increasing list. -/
noncomputable def i1IdL (h D k m : ℝ) : List ℝ := (i1IdZ h D k m).sort (· ≤ ·)

variable {h D k m u : ℝ}

/-- An increasing list of positive numbers. -/
theorem i1Id_sort_pair {Z : Finset ℝ} (hZ : ∀ z ∈ Z, 0 < z) :
    (0 :: Z.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.pairwise_cons.2 ⟨fun r hr => hZ r ((Finset.mem_sort _).1 hr),
    ((Finset.pairwise_sort Z _).and (Finset.sort_nodup Z _)).imp fun h => lt_of_le_of_ne h.1 h.2⟩

theorem i1IdL_pair (h D k m : ℝ) : (0 :: i1IdL h D k m).Pairwise (· < ·) :=
  i1Id_sort_pair fun _ hz => (Finset.mem_filter.1 hz).2

theorem i1IdL_mem {z : ℝ} : z ∈ i1IdL h D k m ↔ (∃ j < 21, -i1IdKer h D k m j = z) ∧ 0 < z := by
  simp [i1IdL, i1IdZ]

theorem i1IdL_let (h D k m : ℝ) (j : ℕ) : H8Let (i1IdL h D k m) (i1IdKer h D k m j) := by
  by_cases hj : j < 21
  · rcases le_or_gt 0 (i1IdKer h D k m j) with h1 | h1
    · exact .inl h1
    · exact .inr (i1IdL_mem.2 ⟨⟨j, hj, rfl⟩, neg_pos.2 h1⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hj)
    exact .inl le_rfl

/-! ### Words of other tables -/

/-- **A word of the table `T`, glued at the roots `Z`, is a word of the table `i1IdT`**, glued at
all roots. The renaming of the kernels is `ρ`, that of the limit letters is `σ`. -/
theorem i1IdH_of_fib {T : MwordTable} {R Λ : ℕ → ℝ} {Z : Finset ℝ} (ρ σ : ℕ → ℕ)
    (hR : ∀ i, i1IdKer h D k m (ρ i) = R i) (hΛ : ∀ i, i1IdLim h D k (σ i) = Λ i)
    (hZ : ∀ z ∈ Z, 0 < z ∧ ∃ j < 21, -i1IdKer h D k m j = z) (hRZ : ∀ i, R i < 0 → -R i ∈ Z)
    (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {w w' : List ℕ}
    (hw : equal (ren ρ σ (T.fib w.length w)) (i1IdT.fib w'.length w') = true) :
    (T.fib w.length w).value 0 Λ (fun v => mwordGlues 0 (Z.sort (· ≤ ·)) (v.map R) u) =
      i1IdH (i1IdL h D k m) h D k m u w' := by
  refine value_of_ren hw (fun v => ?_) hΛ
  have e : (v.map ρ).map (i1IdKer h D k m) = v.map R := by
    rw [List.map_map]; exact List.map_congr_left fun i _ => hR i
  rw [i1IdY, e]
  refine h8_glues_more (i1Id_sort_pair fun z hz => (hZ z hz).1) (i1IdL_pair h D k m)
    (fun z hz => ?_) (fun c hc => ?_) hu huL
  · obtain ⟨h1, h2⟩ := hZ z ((Finset.mem_sort _).1 hz)
    exact i1IdL_mem.2 ⟨h2, h1⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact (le_or_gt 0 (R i)).imp id fun h => (Finset.mem_sort _).2 (hRZ i h)

/-! ### Logarithms -/

@[simp] theorem i1IdY_nil : i1IdY (i1IdL h D k m) h D k m u [] = 1 := h8_glues_nil (i1IdL_pair ..) u

/-- The factor of the kernel `j`, normalized at `u = 0`. -/
noncomputable def i1IdFac (h D k m u : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then u else (u + i1IdKer h D k m j) / i1IdKer h D k m j

theorem i1Id_add_ne (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ} (hj : j < 21) :
    u + i1IdKer h D k m j ≠ 0 := fun e => huL (i1IdL_mem.2 ⟨⟨j, hj, by linarith⟩, hu⟩)

theorem i1IdFac_ne (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ} (hj : j < 21)
    (h0 : j = 0 ∨ i1IdKer h D k m j ≠ 0) : i1IdFac h D k m u j ≠ 0 := by
  unfold i1IdFac
  split_ifs with e
  · exact hu.ne'
  · exact div_ne_zero (i1Id_add_ne hu huL hj) (h0.resolve_left e)

theorem i1IdFac_log (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ}
    (h0 : j = 0 ∨ i1IdKer h D k m j ≠ 0) :
    log (i1IdFac h D k m u j) = i1IdY (i1IdL h D k m) h D k m u [j] := by
  have hL := i1IdL_pair h D k m
  unfold i1IdFac
  split_ifs with e
  · subst e
    rw [i1IdY, h8_glues_nonneg hL (by simp [i1IdKer]) hu huL]
    simp [i1IdKer, mword, mwordK, MwordZeros]
  · have h1 := h0.resolve_left e
    rw [div_eq_inv_mul]
    rcases h1.lt_or_gt with h2 | h2
    · have h3 := (i1IdL_let h D k m j).resolve_left (not_le.2 h2)
      have := h8_log_root hL h3 (inv_ne_zero h1) hu huL
      rw [sub_neg_eq_add, neg_neg, log_inv, log_neg_eq_log, neg_add_cancel, zero_add] at this
      simpa [i1IdY] using this
    · have := h8_log_pos hL (inv_ne_zero h1) h2 hu huL
      rw [log_inv, neg_add_cancel, zero_add] at this
      simpa [i1IdY] using this

/-- The fibration of the words of one letter. -/
theorem i1Id_fib_one : ((List.range 42).tail.all fun j => equal (i1IdT.fib 1 [j])
    (([[], [(i1IdT.leadOf j).2]], [1]) :: (i1IdT.gap 0 j).map fun q => ([[q.1]], [-q.2]))) =
      true := by decide +kernel

theorem i1IdH_one {j : ℕ} (hj : 0 < j) (hj' : j < 42) : i1IdH (i1IdL h D k m) h D k m u [j] =
    mwordInf [i1IdLim h D k (i1IdT.leadOf j).2] - ((i1IdT.gap 0 j).map fun q =>
      (q.2 : ℝ) * i1IdY (i1IdL h D k m) h D k m u [q.1]).sum := by
  have h1 := List.all_eq_true.1 i1Id_fib_one j (by
    rw [List.range_eq_range', List.range'_succ, List.tail_cons, List.mem_range'_1]; omega)
  rw [i1IdH, List.length_singleton, value_eq_of_equal h1, value_cons]
  generalize i1IdT.gap 0 j = l
  have h2 : value 0 (i1IdLim h D k) (i1IdY (i1IdL h D k m) h D k m u)
      (l.map fun q => ([[q.1]], [-q.2])) =
        -(l.map fun q => (q.2 : ℝ) * i1IdY (i1IdL h D k m) h D k m u [q.1]).sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons, value_cons, ih, List.map_cons, List.sum_cons]
      simp [poly, keyValue]; ring
  rw [h2]
  simp [poly, keyValue, sub_eq_add_neg]

/-- **The logarithm of a letter is a word of one letter.** -/
theorem i1Id_log_of (hu : 0 < u) (huL : u ∉ i1IdL h D k m) {j : ℕ} (hj : 0 < j) (hj' : j < 42)
    (hΛ : 0 < i1IdLim h D k (i1IdT.leadOf j).2)
    (hK : ∀ q ∈ i1IdT.gap 0 j, q.1 < 21 ∧ (q.1 = 0 ∨ i1IdKer h D k m q.1 ≠ 0))
    (hc : i1IdLet h D k u j = i1IdLim h D k (i1IdT.leadOf j).2 *
      ((i1IdT.gap 0 j).map fun q => i1IdFac h D k m u q.1 ^ q.2).prod) :
    log (i1IdLet h D k u j) = -i1IdH (i1IdL h D k m) h D k m u [j] := by
  rw [i1IdH_one hj hj', mwordInf_singleton hΛ, hc]
  generalize i1IdT.gap 0 j = l at hK
  have key : (l.map fun q => i1IdFac h D k m u q.1 ^ q.2).prod ≠ 0 ∧
      log (l.map fun q => i1IdFac h D k m u q.1 ^ q.2).prod =
        (l.map fun q => (q.2 : ℝ) * i1IdY (i1IdL h D k m) h D k m u [q.1]).sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      obtain ⟨h1, h2⟩ := ih fun q hq => hK q (List.mem_cons_of_mem _ hq)
      obtain ⟨h3, h4⟩ := hK q List.mem_cons_self
      have h5 := zpow_ne_zero q.2 (i1IdFac_ne hu huL h3 h4)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      exact ⟨mul_ne_zero h5 h1, by rw [log_mul h5 h1, h2, log_zpow, i1IdFac_log hu huL h4]⟩
  rw [log_mul hΛ.ne' key.1, key.2]
  ring

end QED.ThreeLoopE

end
