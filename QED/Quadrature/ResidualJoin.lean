/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualRate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The passage from one panel to the next

Two packed approximate solutions on neighbouring panels are compared at the common end point, and
the weights of the first panel are replaced by those of the second.
-/

@[expose] public section
namespace QED.Quadrature.Residual

noncomputable section

/-- The value of a list of integers at an integer. -/
def ival (u : ℤ) (l : List ℤ) : ℤ := List.rec 0 (fun c _ ih => Int.add c (Int.mul u ih)) l

theorem ival_eq (u : ℤ) (l : List ℤ) : (ival u l : ℝ) = lval l u := by
  induction l with
  | nil => simp [ival, lval_nil]
  | cons c l ih =>
    have h : ival u (c :: l) = c + u * ival u l := rfl
    rw [h, lval_cons, ← ih]; push_cast; ring

/-- The value of a packed polynomial at an integer, without the scale. -/
def codeVal (a : ℕ) (u : ℤ) (c : Code) : ℤ := ival u (coefs a c.code c.len 0)

theorem val_int (a p : ℕ) (c : Code) (u : ℤ) : val a p c u = codeVal a u c / 2 ^ p := by
  have h : val a p c u = val a 0 c u / 2 ^ p := by simp [val]
  rw [h, val_eq_lval, codeVal, ival_eq]

/-- **The test at the common end point.** The jump of each function is at most `w' * η` in units of
`2 ^ (-p)`, and `y * w ≤ x * w'`. -/
def joinAll (a a' η x y : ℕ) (P P' : List Code) (w w' : List ℕ) : Bool :=
  List.rec (fun _ _ _ => true) (fun v _ ih P P' w => List.rec false (fun c P _ =>
    List.rec false (fun c' P' _ => List.rec false (fun u w _ =>
      and (and (Nat.ble (Int.sub (codeVal a 1 c) (codeVal a' (-1) c')).natAbs (Nat.mul v η))
        (Nat.ble (Nat.mul y u) (Nat.mul x v))) (ih P P' w)) w) P') P) w' P P' w

theorem joinAll_get {a a' η x y : ℕ} : ∀ {w' : List ℕ} {P P' : List Code} {w : List ℕ},
    joinAll a a' η x y P P' w w' = true → ∀ i < w'.length,
      (codeVal a 1 (P.getD i nil) - codeVal a' (-1) (P'.getD i nil)).natAbs ≤ w'.getD i 0 * η ∧
        y * w.getD i 0 ≤ x * w'.getD i 0
  | [], _, _, _, _, _, hi => absurd hi (by simp)
  | _ :: _, [], _, _, h, _, _ => absurd (show false = true from h) (by simp)
  | _ :: _, _ :: _, [], _, h, _, _ => absurd (show false = true from h) (by simp)
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)
  | v :: w', c :: P, c' :: P', u :: w, h, i, hi => by
    have h' : ((Nat.ble (codeVal a 1 c - codeVal a' (-1) c').natAbs (v * η) &&
      Nat.ble (y * u) (x * v)) && joinAll a a' η x y P P' w w') = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact ⟨Nat.le_of_ble_eq_true h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · simpa using joinAll_get h'.2 i (by simpa using hi)

/-- **The passage to the next panel.** -/
theorem panel_join {a a' p η x y : ℕ} {P P' : List Code} {w w' : List ℕ} {Y : ℕ → ℝ} {e : ℝ}
    (hy : 0 < y) (he0 : 0 ≤ e) (h : joinAll a a' η x y P P' w w' = true)
    (he : ∀ i < w'.length, |Y i - val a p (P.getD i nil) 1| ≤ (w.getD i 0 : ℝ) * e) (i : ℕ)
    (hi : i < w'.length) :
    |Y i - val a' p (P'.getD i nil) (-1)| ≤ (w'.getD i 0 : ℝ) * (x / y * e + η / 2 ^ p) := by
  obtain ⟨h1, h2⟩ := joinAll_get h i hi
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h1' : |(codeVal a 1 (P.getD i nil) : ℝ) - codeVal a' (-1) (P'.getD i nil)| ≤
      w'.getD i 0 * η := by
    have h3 : (((codeVal a 1 (P.getD i nil) - codeVal a' (-1) (P'.getD i nil)).natAbs : ℕ) : ℝ) ≤
        ((w'.getD i 0 * η : ℕ) : ℝ) := Nat.cast_le.mpr h1
    rw [Nat.cast_natAbs, Int.cast_abs] at h3
    push_cast at h3; exact h3
  have h2' : (y : ℝ) * w.getD i 0 ≤ x * w'.getD i 0 := by exact_mod_cast h2
  have e1 := val_int a p (P.getD i nil) 1
  have e2 := val_int a' p (P'.getD i nil) (-1)
  rw [Int.cast_one] at e1
  rw [Int.cast_neg, Int.cast_one] at e2
  have h4 : |val a p (P.getD i nil) 1 - val a' p (P'.getD i nil) (-1)| ≤
      w'.getD i 0 * (η / 2 ^ p) := by
    rw [e1, e2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p), ← mul_div_assoc]
    gcongr
  have h5 : (w.getD i 0 : ℝ) * e ≤ w'.getD i 0 * (x / y * e) := by
    have h6 : (w.getD i 0 : ℝ) ≤ x * w'.getD i 0 / y := by
      rw [le_div_iff₀ hy']; linarith
    calc (w.getD i 0 : ℝ) * e ≤ x * w'.getD i 0 / y * e := mul_le_mul_of_nonneg_right h6 he0
      _ = _ := by ring
  have h7 := abs_sub_le (Y i) (val a p (P.getD i nil) 1) (val a' p (P'.getD i nil) (-1))
  have h8 := he i hi
  rw [mul_add]; linarith

end

end QED.Quadrature.Residual

end
