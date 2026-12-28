/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MatrixTest
public import QED.FourLoop.LoopB.RelOne
public import QED.FourLoop.Passage.RowStored
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The stored system and the target of a stored row

* `leadTests`, `leadTests_sound`: the leading coefficients of a stored system vanish at no `x > 0`
  outside a list of fractions, from their factors;
* `ordRow_target`: the row of the target for the lowest order, from the sums of the coefficients;
* `relCond_ofFn`: the relations at `x = 1`, as rows.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Matrix
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.Passage.Leg (allBelow allBelow_sound eqLead)
open QED.FourLoop.Passage.Leg.Stored (badSet mem_badSet)

noncomputable section

/-! ### The leading coefficients -/

/-- No coefficient is negative, and one is positive. -/
def posL (l : List ℤ) : Bool := l.all (fun c => decide (0 ≤ c)) && l.any fun c => decide (0 < c)

theorem evp_pos {l : List ℤ} (h : posL l = true) {x : ℝ} (hx : 0 < x) : 0 < evp l x := by
  have h0 : ∀ l : List ℤ, l.all (fun c => decide (0 ≤ c)) = true → 0 ≤ evp l x := by
    intro l
    induction l with
    | nil => intro _; exact le_rfl
    | cons c l ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true, decide_eq_true_iff] at h
      rw [evp_cons]
      have h1 : (0 : ℝ) ≤ c := by exact_mod_cast h.1
      have h2 := ih h.2
      positivity
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
  clear h
  induction l with
  | nil => simp at h2
  | cons c l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_iff] at h1
    rw [List.any_cons, Bool.or_eq_true, decide_eq_true_iff] at h2
    rw [evp_cons]
    have h3 : (0 : ℝ) ≤ c := by exact_mod_cast h1.1
    rcases h2 with h2 | h2
    · have h4 : (0 : ℝ) < c := by exact_mod_cast h2
      have h5 := h0 l h1.2
      positivity
    · have h5 := ih h1.2 h2
      positivity

/-- A factor vanishes at no `x > 0` outside the points `bad`: its coefficients are not negative, or
it is linear and its zero is one of the points, or it is quadratic without a real zero. -/
def facOk (bad : List (ℕ × ℕ)) (f : List ℤ) : Bool :=
  posL f || match f with
  | [b, a] => decide (a ≠ 0) && bad.any fun q => decide (0 < q.2) && decide (b * q.2 + a * q.1 = 0)
  | [c, b, a] => decide (b * b < 4 * a * c)
  | _ => false

theorem facOk_sound {bad : List (ℕ × ℕ)} {f : List ℤ} (h : facOk bad f = true) {x : ℝ} (hx : 0 < x)
    (hb : x ∉ badSet bad) : evp f x ≠ 0 := by
  rcases (Bool.or_eq_true _ _).to_iff.1 h with h | h
  · exact (evp_pos h hx).ne'
  · match f, h with
    | [b, a], h =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
      obtain ⟨q, hq, h3⟩ := List.any_eq_true.1 h2
      obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).to_iff.1 h3
      have h4 : (0 : ℝ) < q.2 := by exact_mod_cast of_decide_eq_true h4
      have h5 : (b * q.2 + a * q.1 : ℝ) = 0 := by exact_mod_cast of_decide_eq_true h5
      have h1 : (a : ℝ) ≠ 0 := by exact_mod_cast of_decide_eq_true h1
      intro h6
      rw [evp_cons, evp_cons, show evp [] x = 0 by simp [evp], mul_zero, add_zero] at h6
      refine hb (mem_badSet.2 ⟨q, hq, ?_⟩)
      rw [div_eq_iff h4.ne']
      refine mul_left_cancel₀ h1 ?_
      linear_combination h5 - (q.2 : ℝ) * h6
    | [c, b, a], h =>
      have h1 : (b * b : ℝ) < 4 * a * c := by exact_mod_cast of_decide_eq_true h
      intro h6
      rw [evp_cons, evp_cons, evp_cons, show evp [] x = 0 by simp [evp], mul_zero, add_zero] at h6
      have h7 : (2 * a * x + b) ^ 2 = b * b - 4 * a * c := by linear_combination 4 * (a : ℝ) * h6
      linarith [sq_nonneg (2 * a * x + b)]

/-- The test of the leading coefficients of all functions, from their factors `F`. -/
def leadTests (N : ℕ) (S : List Col) (bad : List (ℕ × ℕ)) (F : List (ℤ × List (List ℤ))) :
    Bool :=
  allBelow (fun j => factorTest (eqLead S j) (F.getD j (0, [])).1 (F.getD j (0, [])).2 &&
    (F.getD j (0, [])).2.all (facOk bad)) N

/-- **The leading coefficients vanish only at the points `bad`.** -/
theorem leadTests_sound {N : ℕ} {cs : List ℕ} {bad : List (ℕ × ℕ)} {F : List (ℤ × List (List ℤ))}
    (h : withCols 1 cs (fun S => leadTests N S bad F) = true) (i : Fin N) (x : ℝ) (hx : 0 < x)
    (hb : x ∉ badSet bad) : evp (eqLead (cols 1 cs) i) x ≠ 0 := by
  rw [withCols_eq] at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 (allBelow_sound h i i.2)
  exact evp_ne_zero_of_factors h1 fun f hf => facOk_sound (List.all_eq_true.1 h2 f hf) hx hb

/-! ### The target and the relations -/

theorem evp_one (l : List ℤ) : evp l 1 = ((l.sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp [evp]
  | cons c l ih => rw [evp_cons, ih, List.sum_cons]; push_cast; ring

/-- The value at `x = 1` of a quotient of polynomials. -/
def quotOne (q : List ℤ × List ℤ) : ℚ := (q.1.sum : ℤ) / (q.2.sum : ℤ)

theorem cast_quotOne (q : List ℤ × List ℤ) : (quotOne q : ℝ) = evp q.1 1 / evp q.2 1 := by
  rw [quotOne, evp_one, evp_one, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]

variable {N : ℕ}

/-- A row for the lowest order. -/
theorem ordRow_zero (τ : ℕ → Fin N → ℝ) (s : Ord fun _ : Fin N => 0) :
    ordRow (fun _ => 0) τ 0 s = τ 0 s.1 := by
  obtain ⟨i, a, ha⟩ := s
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  rfl

/-- **The row of the target**, a quotient of polynomials at `x = 1` times a factor. -/
theorem ordRow_target {num den : Fin N → List ℤ} {f : ℚ} {f' : ℝ} (hf : f' = f)
    (s : Ord fun _ : Fin N => 0) :
    ordRow (fun _ => 0) (fun (l : ℕ) (i : Fin N) => QED.FourLoop.Passage.conv
      (fun l => evp ([num i].getD l []) 1 / evp (den i) 1)
      (fun l => if l = 0 then f' else 0) l) 0 s =
        ((quotOne (num s.1, den s.1) * f : ℚ) : ℝ) := by
  rw [ordRow_zero, Rat.cast_mul, cast_quotOne, hf]
  simp [QED.FourLoop.Passage.conv]

/-- **The relations** at `x = 1`, as rows. -/
theorem relCond_ofFn {n : ℕ} {C : Fin n → Cert N} {b : Fin n → Side} {τ : Fin n → Fin N → ℝ}
    {y : Ord (fun _ : Fin N => 0) → ℝ}
    (h : relCond (fun _ => 0) (List.ofFn fun j => relAt (C j) (b j) (τ j)) y) (j : Fin n) :
    (fun s : Ord fun _ : Fin N => 0 => τ j s.1) ⬝ᵥ y = 0 := by
  have h1 := h _ (List.mem_ofFn.2 ⟨j, rfl⟩)
  rw [← h1]
  congr 1
  funext s
  exact (ordRow_zero (fun _ => τ j) s).symm

end

end QED.FourLoop.LoopB.Passage
