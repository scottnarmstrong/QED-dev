/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient

/-!
# The mass shift and the inverse of the charge as series

* `Series.eq_massSolution_iff`: the equation `m = -∑ p k * m ^ k` for the mass shift has exactly one
  solution, `Series.massSolution p`.
* `Series.mul_inv`: `Series.inv` is the inverse for series that begin with `1`. Both hold because
  there are only four photons.
-/

@[expose] public section

open scoped Classical

namespace QED.FourLoop.GroupV

noncomputable section

/-- Removing a nonempty subset strictly decreases the number of tags. -/
private theorem card_sdiff_lt {T U : Finset Photon} (hU : U ⊆ T) (hne : U ≠ ∅) :
    (T \ U).card < T.card := by
  have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  rw [Finset.card_sdiff_of_subset hU]
  exact Nat.sub_lt (hpos.trans_le (Finset.card_le_card hU)) hpos

/-- Every tag set has at most four elements. -/
private theorem card_photons_le_four (T : Finset Photon) : T.card ≤ 4 := by
  simpa using (Finset.card_le_univ T)

/-- A power with zero constant input has no coefficients below its exponent. -/
theorem pow_eq_zero_of_card_lt {a : Series} (ha : a ∅ = 0) (n : ℕ)
    (T : Finset Photon) (hT : T.card < n) : Series.pow a n T = 0 := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    rw [Series.pow, Series.mul]
    apply Finset.sum_eq_zero
    intro U hU
    by_cases hne : U = ∅
    · simp [hne, ha]
    · have hlt := card_sdiff_lt (Finset.mem_powerset.mp hU) hne
      rw [ih (T \ U) (by omega), mul_zero]

/-- Agreement on the subsets of a tag set determines the power coefficient there. -/
private theorem pow_congr_on_subsets {a b : Series} {T : Finset Photon}
    (h : ∀ U ⊆ T, a U = b U) (n : ℕ) : Series.pow a n T = Series.pow b n T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    simp only [Series.pow, Series.mul]
    apply Finset.sum_congr rfl
    intro U hU
    rw [h U (Finset.mem_powerset.mp hU)]
    rw [ih (fun V hV => h V (hV.trans Finset.sdiff_subset))]

/-- A substitution coefficient depends only on the input at smaller tag sets. -/
private theorem subst_congr_of_card_lt {p : ℕ → Series} (hp : ∀ j, p j ∅ = 0)
    {a b : Series} {T : Finset Photon} (h : ∀ U, U.card < T.card → a U = b U) :
    Series.subst p a T = Series.subst p b T := by
  simp only [Series.subst, Finset.sum_apply, Series.mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro U hU
  by_cases hne : U = ∅
  · simp [hne, hp]
  · have hlt := card_sdiff_lt (Finset.mem_powerset.mp hU) hne
    rw [pow_congr_on_subsets (fun V hV => h V
      ((Finset.card_le_card hV).trans_lt hlt))]

/-- Each iteration extends the two inputs' coefficient agreement by one cardinality. -/
private theorem iterate_subst_congr {p : ℕ → Series} (hp : ∀ j, p j ∅ = 0)
    {a b : Series} (h₀ : a ∅ = b ∅) (n : ℕ) (T : Finset Photon) (hT : T.card ≤ n) :
    (fun m => -Series.subst p m)^[n] a T = (fun m => -Series.subst p m)^[n] b T := by
  induction n generalizing T with
  | zero =>
    have hEmpty : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    simpa [hEmpty] using h₀
  | succ n ih =>
    simp only [Function.iterate_succ_apply', Pi.neg_apply]
    exact congrArg Neg.neg (subst_congr_of_card_lt hp (fun U hU => ih U (by omega)))

/-- **The mass shift is unique**: `Series.massSolution p` is the only solution of its equation. -/
theorem Series.eq_massSolution_iff {p : ℕ → Series} (hp : ∀ j, p j ∅ = 0) (m : Series) :
    m = -Series.subst p m ↔ m = Series.massSolution p := by
  let F : Series → Series := fun m => -Series.subst p m
  change m = F m ↔ m = F^[4] 0
  have hEmpty (a : Series) : F a ∅ = 0 := by
    simp [F, Series.subst, Finset.sum_apply, Series.mul, hp]
  have hLag : F^[4] (F 0) = F^[4] 0 :=
    funext fun T => iterate_subst_congr hp (hEmpty 0) 4 T (card_photons_le_four T)
  constructor
  · intro hm
    have hm₀ : m ∅ = 0 := (congrFun hm ∅).trans (hEmpty m)
    calc
      m = F^[4] m := (Function.iterate_fixed hm.symm 4).symm
      _ = F^[4] 0 := funext fun T =>
        iterate_subst_congr hp hm₀ 4 T (card_photons_le_four T)
  · rintro rfl
    rw [← Function.iterate_succ_apply' (f := F), Function.iterate_succ_apply]
    exact hLag.symm

/-- Only the empty subset contributes when the left factor is the unit series. -/
private theorem mul_one_left (b : Series) : Series.mul Series.one b = b := by
  funext T
  rw [Series.mul, Finset.sum_eq_single ∅]
  · simp [Series.one]
  · intro U _ hU
    simp [Series.one, hU]
  · simp

/-- The series product distributes over subtraction in its left argument. -/
private theorem mul_sub_left (a b c : Series) : Series.mul (a - b) c = Series.mul a c -
    Series.mul b c := by
  funext T
  simp only [Series.mul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Multiplication on the left distributes over a finite sum of series. -/
private theorem mul_sum_right {α : Type} (a : Series) (s : Finset α) (f : α → Series) :
    Series.mul a (∑ j ∈ s, f j) = ∑ j ∈ s, Series.mul a (f j) := by
  funext T
  simp only [Series.mul, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **`Series.inv` is the inverse** of a series with the value `1` at `∅`. -/
theorem Series.mul_inv {c : Series} (hc : c ∅ = 1) :
    Series.mul c (Series.inv c) = Series.one := by
  have hEmpty : (Series.one - c) ∅ = 0 := by simp [Series.one, hc]
  have hFifth : Series.pow (Series.one - c) 5 = 0 := by
    funext T
    exact pow_eq_zero_of_card_lt hEmpty 5 T (Nat.lt_succ_of_le (card_photons_le_four T))
  have hStep (n : ℕ) :
      Series.mul c (Series.pow (Series.one - c) n) = Series.pow (Series.one - c) n -
          Series.pow (Series.one - c) (n + 1) := by
    calc
      Series.mul c (Series.pow (Series.one - c) n) = Series.mul (Series.one - (Series.one -
          c)) (Series.pow (Series.one - c) n) := by
        rw [sub_sub_cancel]
      _ = _ := by simp only [mul_sub_left, mul_one_left, Series.pow]
  rw [Series.inv, mul_sum_right]
  simp_rw [hStep]
  rw [Finset.sum_range_sub', hFifth, Series.pow, sub_zero]

end

end QED.FourLoop.GroupV

end
