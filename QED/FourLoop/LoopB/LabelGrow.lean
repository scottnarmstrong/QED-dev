/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelDerived

/-!
# Forms in a longer list of functions

A list `S` has `K` functions, and the columns from `K` on are the derivatives of the first `N` of
them. Another list `S'` has `K'` functions with the derivatives of the first `N'`. The function `i`
of the first list is the function `s i` of the second list. Theorems about forms in the columns of
the first list hold in the second list.

* `grow`: the number of a column in the second list, and `Form.grow`: the form there;
* `Grows`: what the two lists have to fulfil;
* `Form.Vanishes.grow`: **a form that tends to zero does so in the second list**;
* `Grows.of_first`: the case in which the second list begins with the first list.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology
open QED.Algebra.RowCert QED.FourLoop.Passage

variable {bad : Finset ℝ} {K N K' N' : ℕ} {s : ℕ → ℕ}

/-- The number of the column `c` in the second list. The derivatives come after all functions. -/
def grow (K K' : ℕ) (s : ℕ → ℕ) (c : ℕ) : ℕ :=
  bif Nat.blt c K then s c else Nat.add K' (s (Nat.sub c K))

/-- The form in the second list. -/
def Form.grow (K K' : ℕ) (s : ℕ → ℕ) (f : Form) : Form :=
  f.map fun q => (Passage.grow K K' s q.1, q.2)

/-- **The functions of the first list are functions of the second list**, and those with a
derivative there have one here. -/
structure Grows (S : Fin K → Side) (N : ℕ) (S' : Fin K' → Side) (N' : ℕ) (s : ℕ → ℕ) : Prop where
  le : N ≤ K
  le' : N' ≤ K'
  lt : ∀ i : Fin K, s i < K'
  same : ∀ i : Fin K, S' ⟨s i, lt i⟩ = S i
  first : ∀ j : Fin N, s j < N'

variable {S : Fin K → Side} {S' : Fin K' → Side}

/-- The second list begins with the first list, and the derivatives are those of the same
functions. -/
theorem Grows.of_first (hN : N ≤ K) (hK : K ≤ K') (h : ∀ i : Fin K, S' (i.castLE hK) = S i) :
    Grows S N S' N id :=
  ⟨hN, hN.trans hK, fun i => i.2.trans_le hK, h, fun j => j.2⟩

/-- The value of a column is that of its column in the second list. -/
theorem Grows.value_eq (h : Grows S N S' N' s) {c : ℕ} (hc : c < K + N) (d x : ℝ) :
    extVal S N d x c = extVal S' N' d x (Passage.grow K K' s c) := by
  by_cases hk : c < K
  · have h1 := h.same ⟨c, hk⟩
    rw [Passage.grow, Nat.blt_eq.mpr hk, Bool.cond_true, extVal, extVal, dite_eq_left hk,
      dite_eq_left (h.lt ⟨c, hk⟩)]
    simp only [fam, h1]
  · have h2 : Nat.blt c K = false := Bool.eq_false_iff.2 fun h3 => hk (Nat.blt_eq.mp h3)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    have hj : j < N := by omega
    have h3 : Passage.grow K K' s (K + j) = K' + s j := by
      rw [Passage.grow, h2, Bool.cond_false]
      change K' + s (K + j - K) = _
      rw [Nat.add_sub_cancel_left]
    have h4 := h.same ⟨j, hj.trans_le h.le⟩
    have h5 := h.first ⟨j, hj⟩
    rw [h3, extVal, extVal, dite_eq_right hk,
      dite_eq_right (not_lt.2 (Nat.le_add_right K' (s j)))]
    simp only [Nat.add_sub_cancel_left]
    rw [dite_eq_left ⟨hj, hj.trans_le h.le⟩, dite_eq_left ⟨h5, h5.trans_le h.le'⟩]
    simp only [h4]

/-- The test that a form has only columns of functions and of their derivatives. -/
def columnsOk (n : ℕ) (f : Form) : Bool := f.all fun q => Nat.blt q.1 n

/-- **A form that tends to zero in a list of functions does so in the second list.** -/
theorem Form.Vanishes.grow {f : Form} (hf : f.Vanishes bad (extVal S N))
    (h : Grows S N S' N' s) (hc : columnsOk (K + N) f = true) :
    (f.grow K K' s).Vanishes bad (extVal S' N') := by
  refine hf.congr fun _ _ _ => Eventually.of_forall fun p => ?_
  change Form.sum _ _ _ = Form.sum _ _ _
  rw [Form.sum, Form.sum, Form.grow, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  change _ = evp q.2 p.2 * extVal S' N' p.1 p.2 (Passage.grow K K' s q.1)
  rw [h.value_eq (Nat.blt_eq.mp (List.all_eq_true.1 hc q hq))]

end QED.FourLoop.LoopB.Passage

end
