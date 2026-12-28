/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelStored

/-!
# Rows from several tables in one list of functions

Each of several tables of certificates has its own list of functions `S`, its own number `K` of
functions, and derivatives of the first `N` of them. The rows that are proved from a table are
carried to a common list `S'` of functions. The function `j` of the table is the function `s j` of
the common list, where `s` is a list of numbers.

* `across`: the number of a column in the common list, also for the columns of the derivatives;
* `Form.across`: the form in the common list;
* `onlyFirst`: the test that a form has only the first `n` functions and their derivatives;
* `Form.Vanishes.mono`: a larger set of exceptional points;
* `rows_across`: **the rows of a table tend to zero in the common list**;
* `RowsVanish.append`: the rows of two lists together.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.LoopB.NumberB (RowsVanish)

variable {bad bad' : Finset ℝ} {K N K' N' n : ℕ} {s : List ℕ}

/-- The column of the common list with `K'` functions for the column `c` of a table with `K`
functions. The columns from `K` on are the derivatives. -/
def across (K K' : ℕ) (s : List ℕ) (c : ℕ) : ℕ :=
  bif Nat.blt c K then s.getD c 0 else Nat.add K' (s.getD (Nat.sub c K) 0)

/-- The form in the columns of the common list. -/
def Form.across (K K' : ℕ) (s : List ℕ) (f : Form) : Form :=
  f.map fun q => (Passage.across K K' s q.1, q.2)

/-- **The test of the columns of a form**: only the first `n` functions and their derivatives. -/
def onlyFirst (K n : ℕ) (f : Form) : Bool :=
  f.all fun q => or (Nat.blt q.1 n) (and (Nat.ble K q.1) (Nat.blt (Nat.sub q.1 K) n))

/-- A larger set of exceptional points. -/
theorem Form.Vanishes.mono {V : ℝ → ℝ → ℕ → ℝ} {f : Form} (h : f.Vanishes bad V)
    (hb : bad ⊆ bad') : f.Vanishes bad' V :=
  fun x₀ h0 h1 => h x₀ h0 fun h2 => h1 (hb h2)

/-- The rows of two lists. -/
theorem RowsVanish.append {V : ℝ → ℝ → ℕ → ℝ} : ∀ {l l' : List (ℕ × Form)},
    RowsVanish bad V l → RowsVanish bad V l' → RowsVanish bad V (l ++ l')
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => ⟨h.1, RowsVanish.append h.2 h'⟩

section

variable {S : Fin K → Side} {S' : Fin K' → Side}

/-- The value of a function depends on the function only. -/
theorem extVal_fun_eq {j i : ℕ} (hj : j < K) (hi : i < K') (h : S ⟨j, hj⟩ = S' ⟨i, hi⟩)
    (d x : ℝ) : extVal S N d x j = extVal S' N' d x i := by
  rw [extVal_fun S d x ⟨j, hj⟩, extVal_fun S' d x ⟨i, hi⟩]
  simp only [fam, h]

/-- The value of a derivative depends on the function only. -/
theorem extVal_slope_eq (hN : N ≤ K) (hN' : N' ≤ K') {j i : ℕ} (hj : j < N) (hi : i < N')
    (h : S ⟨j, hj.trans_le hN⟩ = S' ⟨i, hi.trans_le hN'⟩) (d x : ℝ) :
    extVal S N d x (K + j) = extVal S' N' d x (K' + i) := by
  rw [extVal_slope S hN d x ⟨j, hj⟩, extVal_slope S' hN' d x ⟨i, hi⟩]
  simp only [Fin.castLE_mk, h]

/-- **The table and the common list**: the first `n` functions of the table have derivatives there,
and with the numbers `s` they are functions of the common list, which have derivatives there. -/
structure Within (S : Fin K → Side) (N : ℕ) (S' : Fin K' → Side) (N' n : ℕ) (s : List ℕ) :
    Prop where
  le : N ≤ K
  le' : N' ≤ K'
  few : n ≤ N
  lt : ∀ j : Fin n, s.getD j 0 < N'
  same : ∀ j : Fin n, S (j.castLE (few.trans le)) = S' ⟨s.getD j 0, (lt j).trans_le le'⟩

/-- The value of a column of the table is that of its column in the common list. -/
theorem Within.value_eq (h : Within S N S' N' n s) {c : ℕ}
    (hc : or (Nat.blt c n) (and (Nat.ble K c) (Nat.blt (Nat.sub c K) n)) = true) (d x : ℝ) :
    extVal S N d x c = extVal S' N' d x (across K K' s c) := by
  rcases (Bool.or_eq_true _ _).mp hc with h1 | h1
  · have h2 : c < n := Nat.le_of_ble_eq_true h1
    have h3 : c < K := h2.trans_le (h.few.trans h.le)
    have h4 : Nat.blt c K = true := Nat.ble_eq_true_of_le h3
    rw [across, h4]
    exact extVal_fun_eq h3 ((h.lt ⟨c, h2⟩).trans_le h.le') (h.same ⟨c, h2⟩) d x
  · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true h1)
    have h3 : K + j - K < n := Nat.le_of_ble_eq_true h2
    rw [Nat.add_sub_cancel_left] at h3
    have h4 : Nat.blt (K + j) K = false :=
      Bool.eq_false_iff.2 fun h5 => absurd (Nat.le_of_ble_eq_true h5) (by simp)
    have h5 : across K K' s (K + j) = K' + s.getD j 0 := by
      rw [across, h4]
      change K' + s.getD (K + j - K) 0 = _
      rw [Nat.add_sub_cancel_left]
    rw [h5]
    exact extVal_slope_eq h.le h.le' (h3.trans_le h.few) (h.lt ⟨j, h3⟩) (h.same ⟨j, h3⟩) d x

/-- A form of the table in the common list. -/
theorem Within.vanishes (h : Within S N S' N' n s) {f : Form} (hf : onlyFirst K n f = true)
    (hv : f.Vanishes bad (extVal S N)) :
    (f.across K K' s).Vanishes bad (extVal S' N') := by
  refine hv.congr fun _ _ _ => Eventually.of_forall fun p => ?_
  change Form.sum _ _ _ = Form.sum _ _ _
  rw [Form.sum, Form.sum, Form.across, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  change _ = evp q.2 p.2 * extVal S' N' p.1 p.2 (Passage.across K K' s q.1)
  rw [h.value_eq (List.all_eq_true.1 hf q hq)]

/-- The rows of a table in the common list. -/
def rowsAcross (K K' : ℕ) (s : List ℕ) (l : List (ℕ × Form)) : List (ℕ × Form) :=
  l.map fun q => (s.getD q.1 0, q.2.across K K' s)

/-- **The rows of a table tend to zero in the common list**, outside a larger set of points. -/
theorem rows_across (h : Within S N S' N' n s) (hb : bad ⊆ bad') : ∀ {l : List (ℕ × Form)},
    (l.all fun q => onlyFirst K n q.2) = true → RowsVanish bad (extVal S N) l →
      RowsVanish bad' (extVal S' N') (rowsAcross K K' s l)
  | [], _, _ => trivial
  | _ :: _, h1, h2 =>
    ⟨(h.vanishes ((Bool.and_eq_true _ _).mp h1).1 h2.1).mono hb,
      rows_across h hb ((Bool.and_eq_true _ _).mp h1).2 h2.2⟩

end

end QED.FourLoop.LoopB.Passage

end
