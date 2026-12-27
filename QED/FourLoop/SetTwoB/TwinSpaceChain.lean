/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetTwoB.TwinSpaceValue
public import QED.Quadrature.ResidualJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite tests for the joins of the regular panels

The values of the approximate functions at the end points of a panel are integers over a power of
two, and at `X = u / v` they are integers over `2 ^ p * v ^ n`. So the joins of two panels and the
comparison with the start values are tests of integers.

* `joinTest`, `Passage.join`: two passages one after the other.
* `startTest`, `Passage.start`: the start values against the first panel.
-/

@[expose] public section

open QED.Quadrature.Residual (Code nil val val_int val_eq_lval codeVal coefs lval lval_nil
  lval_cons)
namespace QED.ChainPilot.Twin.Space.Value
noncomputable section

/-! ### Values at the end points -/

theorem valueAt_int (a p : ℕ) (c : Code) (u : ℤ) :
    valueAt a p c u = (codeVal a u c : ℚ) / 2 ^ p := by
  have h := valueAt_cast a p c u
  rw [Rat.cast_intCast, val_int] at h
  have h' : ((valueAt a p c u : ℚ) : ℝ) = (((codeVal a u c : ℚ) / 2 ^ p : ℚ) : ℝ) := by
    rw [h]; push_cast; rfl
  exact_mod_cast h'

/-- The errors are `E / 2 ^ q` and `E' / 2 ^ q`, the scales of the values `2 ^ p`. The point is
`X = u` on the first panel and `X = u'` on the second one. -/
def joinTest (a a' p q : ℕ) (u u' : ℤ) (E E' : ℕ) (P P' : List Code) (w w' : List ℕ) : Bool :=
  and (Nat.ble p q) ((List.range 54).all fun i => Nat.ble
    (Nat.add (Nat.mul (w.getD i 0) E) (Nat.mul (Int.sub (codeVal a u (P.getD i nil))
      (codeVal a' u' (P'.getD i nil))).natAbs (Nat.pow 2 (Nat.sub q p))))
        (Nat.mul (w'.getD i 0) E'))

theorem joinTest_get {a a' p q : ℕ} {u u' : ℤ} {E E' : ℕ} {P P' : List Code} {w w' : List ℕ}
    (h : joinTest a a' p q u u' E E' P P' w w' = true) (i : Fin 54) :
    (w.getD i 0 : ℚ) * (E / 2 ^ q) +
      |valueAt a p (P.getD i nil) u - valueAt a' p (P'.getD i nil) u'| ≤
        (w'.getD i 0 : ℚ) * (E' / 2 ^ q) := by
  rw [joinTest, Bool.and_eq_true, List.all_eq_true] at h
  have hq : p ≤ q := Nat.le_of_ble_eq_true h.1
  have h1 : w.getD i 0 * E + (codeVal a u (P.getD i nil) -
      codeVal a' u' (P'.getD i nil)).natAbs * 2 ^ (q - p) ≤ w'.getD i 0 * E' :=
    Nat.le_of_ble_eq_true (h.2 i (List.mem_range.mpr i.2))
  have h2 : (w.getD i 0 : ℚ) * E + |(codeVal a u (P.getD i nil) : ℚ) -
      codeVal a' u' (P'.getD i nil)| * 2 ^ (q - p) ≤ w'.getD i 0 * E' := by
    have h3 := (Nat.cast_le (α := ℚ)).mpr h1
    push_cast [Nat.cast_natAbs] at h3
    exact h3
  have e : (2 : ℚ) ^ q = 2 ^ p * 2 ^ (q - p) := by rw [← pow_add, Nat.add_sub_cancel' hq]
  rw [valueAt_int, valueAt_int, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ p)]
  have h4 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℚ) ≤ 2 ^ q)
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · rw [e]; field_simp
  · ring

/-- **Two passages one after the other**, with the finite test at the common point. -/
theorem Passage.join {a a' p q : ℕ} {s s' : ℤ} {E E' : ℕ} {P P' : List Code} {w w' : List ℕ}
    {u v v' x : ℚ} {A w₀ A' w₁ : Fin 54 → ℚ} {e e' J J' ε ε' : ℚ}
    (h : Passage u v A w₀ e (fun i => valueAt a p (P.getD i nil) s) (fun i => (w.getD i 0 : ℚ))
      (E / 2 ^ q) J ε)
    (h' : Passage v' x (fun i => valueAt a' p (P'.getD i nil) s') (fun i => (w'.getD i 0 : ℚ))
      (E' / 2 ^ q) A' w₁ e' J' ε')
    (t : joinTest a a' p q s s' E E' P P' w w' = true) (hv : v' = v)
    (hx : (0 < u ∧ u < 1) ∧ (0 < v ∧ v < 1) ∧ 0 < x ∧ x < 1) :
    Passage u x A w₀ e A' w₁ e' (J + J') (ε + ε') := by
  subst hv
  exact h.trans h' (joinTest_get t) hx.1 hx.2.1 hx.2.2

/-! ### The start point -/

/-- The value of a list at `u / v`, times `v ^ n` for the length `n`. -/
def fracVal (u : ℤ) (v : ℕ) (l : List ℤ) : ℤ :=
  List.rec 0 (fun c l ih => Int.add (Int.mul c (Int.ofNat (Nat.pow v (Nat.succ l.length))))
    (Int.mul u ih)) l

theorem fracVal_eq (u : ℤ) {v : ℕ} (hv : 0 < v) : ∀ l : List ℤ,
    (fracVal u v l : ℝ) = v ^ l.length * lval l (u / v)
  | [] => by simp [fracVal, lval_nil]
  | c :: l => by
    have h : fracVal u v (c :: l) = c * ((v ^ (l.length + 1) : ℕ) : ℤ) + u * fracVal u v l := rfl
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    rw [h, lval_cons, List.length_cons]
    push_cast
    rw [fracVal_eq u hv l]
    field_simp
    ring

theorem coefs_length (b X : ℕ) : ∀ n k : ℕ, (coefs b X n k).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg Nat.succ (coefs_length b X n (k + 1))

theorem valueAt_frac (a p : ℕ) (c : Code) (u : ℤ) {v : ℕ} (hv : 0 < v) :
    valueAt a p c (u / v) = (fracVal u v (coefs a c.code c.len 0) : ℚ) / (2 ^ p * v ^ c.len) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have h1 := fracVal_eq u hv (coefs a c.code c.len 0)
  rw [coefs_length] at h1
  have h := valueAt_cast a p c (u / v)
  have e : val a p c ((u : ℝ) / v) = val a 0 c (u / v) / 2 ^ p := by simp [val]
  push_cast at h
  rw [e, val_eq_lval] at h
  have h' : ((valueAt a p c (u / v) : ℚ) : ℝ) =
      (((fracVal u v (coefs a c.code c.len 0) : ℚ) / (2 ^ p * v ^ c.len) : ℚ) : ℝ) := by
    rw [h]; push_cast; rw [h1]; field_simp
  exact_mod_cast h'

/-- The start values are `c / 2 ^ q` up to `η / 2 ^ q`, in the order of the data, and the error on
the first panel is `E / 2 ^ q`. The point is `X = u / v`. -/
def startTest (a p q : ℕ) (u : ℤ) (v E : ℕ) (P : List Code) (w : List ℕ) (c : List ℤ)
    (η : List ℕ) : Bool :=
  and (Nat.ble 1 v) (and (Nat.ble p q) ((List.range 54).all fun i =>
    Nat.ble (Nat.add (Nat.mul (η.getD i 0) (Nat.pow v (P.getD i nil).len))
      (Int.sub (Int.mul (c.getD i 0) (Int.ofNat (Nat.pow v (P.getD i nil).len)))
        (Int.mul (fracVal u v (coefs a (P.getD i nil).code (P.getD i nil).len 0))
          (Int.ofNat (Nat.pow 2 (Nat.sub q p))))).natAbs)
      (Nat.mul (Nat.mul (w.getD i 0) E) (Nat.pow v (P.getD i nil).len))))

theorem startTest_get {a p q : ℕ} {u : ℤ} {v E : ℕ} {P : List Code} {w : List ℕ} {c : List ℤ}
    {η : List ℕ} (h : startTest a p q u v E P w c η = true) (i : Fin 54) :
    (η.getD i 0 : ℚ) / 2 ^ q + |(c.getD i 0 : ℚ) / 2 ^ q - valueAt a p (P.getD i nil) (u / v)| ≤
      (w.getD i 0 : ℚ) * (E / 2 ^ q) := by
  rw [startTest, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have hv : 0 < v := Nat.le_of_ble_eq_true h.1
  have hq : p ≤ q := Nat.le_of_ble_eq_true h.2.1
  have hv' : (0 : ℚ) < v := by exact_mod_cast hv
  set n := (P.getD i nil).len with hn
  set F := fracVal u v (coefs a (P.getD i nil).code n 0) with hF
  have h1 : η.getD i 0 * v ^ n + (c.getD i 0 * ((v ^ n : ℕ) : ℤ) -
      F * ((2 ^ (q - p) : ℕ) : ℤ)).natAbs ≤ w.getD i 0 * E * v ^ n :=
    Nat.le_of_ble_eq_true (h.2.2 i (List.mem_range.mpr i.2))
  have h2 : (η.getD i 0 : ℚ) * v ^ n + |(c.getD i 0 : ℚ) * v ^ n - F * 2 ^ (q - p)| ≤
      w.getD i 0 * E * v ^ n := by
    have h3 := (Nat.cast_le (α := ℚ)).mpr h1
    push_cast [Nat.cast_natAbs] at h3
    exact h3
  have e : (2 : ℚ) ^ q = 2 ^ p * 2 ^ (q - p) := by rw [← pow_add, Nat.add_sub_cancel' hq]
  have e1 : (c.getD i 0 : ℚ) / 2 ^ q - F / (2 ^ p * v ^ n) =
      (c.getD i 0 * v ^ n - F * 2 ^ (q - p)) / (2 ^ q * v ^ n) := by
    rw [e]; field_simp
  rw [valueAt_frac a p _ u hv, ← hn, ← hF, e1, abs_div,
    abs_of_pos (by positivity : (0 : ℚ) < 2 ^ q * v ^ n)]
  have h4 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℚ) ≤ 2 ^ q * v ^ n)
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> field_simp

/-- **The start values against the first panel.** The result is the hypothesis `t₁` of
`value_enclosure`, for start values given by lists in the order of the data. -/
theorem start_compare {a p q : ℕ} {u : ℤ} {v E : ℕ} {P : List Code} {w : List ℕ} {c : List ℤ}
    {η : List ℕ} (h : startTest a p q u v E P w c η = true) {c' η' : Fin 54 → ℚ}
    (hc : ∀ i : Fin 54, c' (Path.order i) = (c.getD i 0 : ℚ) / 2 ^ q)
    (hη : ∀ i : Fin 54, η' (Path.order i) = (η.getD i 0 : ℚ) / 2 ^ q) (i : Fin 54) :
    η' (Path.order i) + |c' (Path.order i) - valueAt a p (P.getD i nil) (u / v)| ≤
      (w.getD i 0 : ℚ) * (E / 2 ^ q) := by
  rw [hc, hη]
  exact startTest_get h i

end
end QED.ChainPilot.Twin.Space.Value
end
