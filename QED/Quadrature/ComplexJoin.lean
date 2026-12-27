/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexPanel
public import QED.Quadrature.ResidualJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From one complex panel to the next

* `Near P Z x E`: at the point `x` of the panel the functions `Z` are the approximate functions, up
  to `E / 2 ^ p` times the weights.
* `Passed`: all tests of a panel; `Near.step`: from its start to its end.
* `Near.next`: from the end of a panel to the start of the next one, from a comparison of the values
  of the approximate functions.
-/

@[expose] public section

open QED.Quadrature.Residual (Code codeVal val_int val)

namespace QED.Quadrature.ComplexPanel

/-- At the point `x` of the panel the functions are the approximate functions, up to `E / 2 ^ p`
times the weights. -/
def Near (P : Panel) (Z : ℕ → ℂ → ℂ) (x : ℝ) (E : ℕ) : Prop :=
  ∀ i < P.sol.length, ‖Z i (P.pt x) - P.fn i x‖ ≤ (P.wt.getD i 0 : ℝ) * (E / 2 ^ P.p)

/-- `Z` solves the system at the points of the segment where all denominators are not zero. -/
def Solves (P : Panel) (S : List RowD) (Z : ℕ → ℂ → ℂ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, (∀ i < P.sol.length, pev (S.getD i ⟨[], []⟩).den (P.pt x) ≠ 0) →
    ∀ i < P.sol.length,
      HasDerivAt (Z i) ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.pt x)) (P.pt x)) (P.pt x)

/-- The numbers of the tests of a panel. -/
structure Sizes where
  /-- The width of the digits of the products. -/
  w : ℕ
  /-- The bound for the number of the coefficients of the approximate functions. -/
  n : ℕ
  /-- The bound for the number of the coefficients of the residuals. -/
  k : ℕ
  /-- The number of the pieces. -/
  s : ℕ
  /-- The unit of the growth. -/
  Y : ℕ
  /-- The numerator of the bound of the residuals. -/
  dn : ℕ
  /-- The denominator of the bound of the residuals. -/
  dd : ℕ
  /-- The bounds of the residuals of the equations, as powers of `2`. -/
  E : List ℕ
  /-- The growth on the pieces. -/
  G : List ℕ

/-- **The tests of a panel.** -/
structure Passed (P : Panel) (S : List RowD) (z : Sizes) : Prop where
  side : and (and (Nat.ble 1 P.m) (Nat.ble 1 z.s)) (and (Nat.ble 1 z.Y) (and (Nat.ble 1 z.dd)
    (Nat.beq z.G.length z.s))) = true
  sol : solTest P.a z.n P.sol = true
  rows : ∀ i < P.sol.length, rowTest P z.w z.n z.k (z.E.getD i 0)
    ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 z.w))),
      Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 z.w)))⟩ (P.sol.map (kval z.w))
    (kslope z.w (P.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true
  rate : rateTest P S z.s z.Y z.k z.dn z.dd z.E z.G = true

/-- **From the start of a panel to its end.** -/
theorem Near.step {P : Panel} {S : List RowD} {z : Sizes} (H : Passed P S z) {Z : ℕ → ℂ → ℂ}
    (hZ : Solves P S Z) {E E' : ℕ} (h : Near P Z (-1) E) (c : ℕ)
    (t : stepTest P.p z.s z.Y z.dn z.dd E E' c z.G = true) : Near P Z 1 E' :=
  panel_step H.side H.sol H.rows H.rate t hZ h

/-- The value of a polynomial in pieces at an integer. -/
def stairVal (u : ℤ) (l : Stair) : ℤ := List.rec 0 (fun c _ ih =>
  Int.add (codeVal c.1 u c.2) (Int.mul (Int.pow u c.2.len) ih)) l

theorem stairVal_eq (u : ℤ) : ∀ l : Stair, (stairVal u l : ℝ) = atR u (spoly l)
  | [] => by simp [stairVal, spoly]
  | c :: l => by
    have h : stairVal u (c :: l) = codeVal c.1 u c.2 + u ^ c.2.len * stairVal u l := rfl
    have h1 := val_int c.1 0 c.2 u
    rw [val, pow_zero, div_one, div_one] at h1
    rw [h, spoly_cons, _root_.map_add, _root_.map_mul, _root_.map_pow]
    push_cast
    rw [stairVal_eq u l, ← h1]
    simp [atR]

/-- **The test at a common end point.** The jump of each function is at most `w' * η`, and
`y * w ≤ x * w'`. -/
def joinTest (η x y : ℕ) (P P' : List (Stair × Stair)) (w w' : List ℕ) : Bool :=
  List.rec (fun _ _ _ => true) (fun v _ ih P P' w => List.rec false (fun c P _ =>
    List.rec false (fun c' P' _ => List.rec false (fun u w _ =>
      and (and (Nat.ble (Nat.add (Int.sub (stairVal 1 c.1) (stairVal (-1) c'.1)).natAbs
        (Int.sub (stairVal 1 c.2) (stairVal (-1) c'.2)).natAbs) (Nat.mul v η))
          (Nat.ble (Nat.mul y u) (Nat.mul x v))) (ih P P' w)) w) P') P) w' P P' w

theorem joinTest_get {η x y : ℕ} : ∀ {w' : List ℕ} {P P' : List (Stair × Stair)} {w : List ℕ},
    joinTest η x y P P' w w' = true → ∀ i < w'.length,
      (stairVal 1 (P.getD i ([], [])).1 - stairVal (-1) (P'.getD i ([], [])).1).natAbs +
        (stairVal 1 (P.getD i ([], [])).2 - stairVal (-1) (P'.getD i ([], [])).2).natAbs ≤
          w'.getD i 0 * η ∧ y * w.getD i 0 ≤ x * w'.getD i 0
  | [], _, _, _, _, _, hi => absurd hi (by simp)
  | _ :: _, [], _, _, h, _, _ => absurd (show false = true from h) (by simp)
  | _ :: _, _ :: _, [], _, h, _, _ => absurd (show false = true from h) (by simp)
  | _ :: _, _ :: _, _ :: _, [], h, _, _ => absurd (show false = true from h) (by simp)
  | v :: w', c :: P, c' :: P', u :: w, h, i, hi => by
    have h' : ((Nat.ble ((stairVal 1 c.1 - stairVal (-1) c'.1).natAbs +
      (stairVal 1 c.2 - stairVal (-1) c'.2).natAbs) (v * η) &&
        Nat.ble (y * u) (x * v)) && joinTest η x y P P' w w') = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases i with _ | i
    · exact ⟨Nat.le_of_ble_eq_true h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · simpa using joinTest_get h'.2 i (by simpa using hi)

/-- The end of the first segment is the start of the second one. -/
def meetTest (P P' : Panel) : Bool :=
  and (and (Nat.ble 1 P.m) (Nat.ble 1 P'.m)) (and
    (decide ((P.α.re + P.η.re) * P'.m = (P'.α.re - P'.η.re) * P.m))
    (decide ((P.α.im + P.η.im) * P'.m = (P'.α.im - P'.η.im) * P.m)))

theorem meet {P P' : Panel} (h : meetTest P P' = true) : P.pt 1 = P'.pt (-1) := by
  simp only [meetTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have m1 : (P.m : ℂ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true h1)
  have m2 : (P'.m : ℂ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 (Nat.le_of_ble_eq_true h2)
  have h3' : ((P.α.re : ℂ) + P.η.re) * P'.m = (P'.α.re - P'.η.re) * P.m := by exact_mod_cast h3
  have h4' : ((P.α.im : ℂ) + P.η.im) * P'.m = (P'.α.im - P'.η.im) * P.m := by exact_mod_cast h4
  rw [Panel.pt, Panel.pt, div_eq_div_iff m1 m2]
  push_cast
  linear_combination h3' + Complex.I * h4'

/-- **From the end of a panel to the start of the next one.** The numbers `η`, `x`, `y` are those of
`joinTest`; the new error is `x / y E + η`. -/
theorem Near.next {P P' : Panel} {Z : ℕ → ℂ → ℂ} {E E' : ℕ} (h : Near P Z 1 E) (η x y : ℕ)
    (hm : meetTest P P' = true) (hj : joinTest η x y P.sol P'.sol P.wt P'.wt = true)
    (hs : and (and (Nat.beq P.sol.length P'.sol.length) (Nat.beq P'.wt.length P'.sol.length))
      (and (Nat.beq P.p P'.p) (and (Nat.ble 1 y)
        (Nat.ble (Nat.add (Nat.mul x E) (Nat.mul η y)) (Nat.mul E' y)))) = true) :
    Near P' Z (-1) E' := by
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hs
  replace h1 := Nat.eq_of_beq_eq_true h1
  replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3
  have hy : (0 : ℝ) < y := by exact_mod_cast Nat.le_of_ble_eq_true h4
  have h5' : (x : ℝ) * E + η * y ≤ E' * y := by exact_mod_cast Nat.le_of_ble_eq_true h5
  intro i hi
  obtain ⟨g1, g2⟩ := joinTest_get hj i (h2 ▸ hi)
  have k1 := h i (h1 ▸ hi)
  rw [meet hm, h3] at k1
  have h2p : (0 : ℝ) < 2 ^ P'.p := by positivity
  have k2 : ‖P.fn i 1 - P'.fn i (-1)‖ ≤ (P'.wt.getD i 0 : ℝ) * (η / 2 ^ P'.p) := by
    have e1 (s : Stair) : atR 1 (spoly s) = (stairVal 1 s : ℝ) := by
      rw [stairVal_eq]; simp
    have e2 (s : Stair) : atR (-1) (spoly s) = (stairVal (-1) s : ℝ) := by
      rw [stairVal_eq]; simp
    have e3 : P.fn i 1 - P'.fn i (-1) = (P2.toC
        ⟨((stairVal 1 (P.sol.getD i ([], [])).1 -
            stairVal (-1) (P'.sol.getD i ([], [])).1 : ℤ) : ℝ),
        ((stairVal 1 (P.sol.getD i ([], [])).2 -
            stairVal (-1) (P'.sol.getD i ([], [])).2 : ℤ) : ℝ)⟩)
          / 2 ^ P'.p := by
      rw [Panel.fn, Panel.fn, h3, ← sub_div]
      simp only [P2.map, solP, P2.toC, e1, e2]
      push_cast; ring
    rw [e3, norm_div, norm_pow, Complex.norm_ofNat, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((P2.norm_toC _).trans ?_) h2p.le
    simp only
    rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
    exact_mod_cast g1
  have k3 : (P.wt.getD i 0 : ℝ) * y ≤ P'.wt.getD i 0 * x := by
    have : (y : ℝ) * P.wt.getD i 0 ≤ x * P'.wt.getD i 0 := by exact_mod_cast g2
    linarith
  have k4 : (P.wt.getD i 0 : ℝ) * (E / 2 ^ P'.p) ≤ P'.wt.getD i 0 * (x * E / y / 2 ^ P'.p) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ h2p.le
    rw [← mul_div_assoc, le_div_iff₀ hy]
    have := mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg (α := ℝ) E)
    linarith
  have k5 : x * E / y + η ≤ (E' : ℝ) := by
    rw [div_add' _ _ _ hy.ne', div_le_iff₀ hy]; exact h5'
  have k6 := norm_sub_le_norm_sub_add_norm_sub (Z i (P'.pt (-1))) (P.fn i 1) (P'.fn i (-1))
  calc ‖Z i (P'.pt (-1)) - P'.fn i (-1)‖ ≤
      P'.wt.getD i 0 * (x * E / y / 2 ^ P'.p) + P'.wt.getD i 0 * (η / 2 ^ P'.p) :=
        k6.trans (add_le_add (k1.trans k4) k2)
    _ = P'.wt.getD i 0 * ((x * E / y + η) / 2 ^ P'.p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k5 h2p.le) (Nat.cast_nonneg _)

/-! ### The values at the ends of the path -/

/-- The value of an approximate function at an end of the panel. -/
theorem fn_int (P : Panel) (i : ℕ) (u : ℤ) : P.fn i u = (P2.toC
    ⟨(stairVal u (P.sol.getD i ([], [])).1 : ℝ), (stairVal u (P.sol.getD i ([], [])).2 : ℝ)⟩) /
      2 ^ P.p := by
  rw [Panel.fn]
  simp only [P2.map, solP, stairVal_eq]

/-- The centres `c`, in units of `2 ^ (-p)`, are the values of the approximate functions at the
start, up to `E` times the weights. -/
def startTest (c : List ℤ) (P : Panel) (E : ℕ) : Bool :=
  Nat.rec true (fun i ih => and (Nat.ble (Nat.add
    (Int.sub (c.getD i 0) (stairVal (-1) (P.sol.getD i ([], [])).1)).natAbs
      (stairVal (-1) (P.sol.getD i ([], [])).2).natAbs) (Nat.mul (P.wt.getD i 0) E)) ih)
    P.sol.length

/-- **The start of a path** from enclosures of the functions. -/
theorem Near.start {P : Panel} {Z : ℕ → ℂ → ℂ} {c : List ℤ} {E₀ E₁ : ℕ}
    (h : ∀ i < P.sol.length, ‖Z i (P.pt (-1)) - ((c.getD i 0 : ℤ) : ℂ) / 2 ^ P.p‖ ≤
      (P.wt.getD i 0 : ℝ) * (E₀ / 2 ^ P.p)) (t : startTest c P E₁ = true) :
    Near P Z (-1) (E₀ + E₁) := by
  intro i hi
  have h1 := Nat.le_of_ble_eq_true (all_get (f := fun i => Nat.ble (Nat.add
    (Int.sub (c.getD i 0) (stairVal (-1) (P.sol.getD i ([], [])).1)).natAbs
      (stairVal (-1) (P.sol.getD i ([], [])).2).natAbs) (Nat.mul (P.wt.getD i 0) E₁)) t i hi)
  have h2p : (0 : ℝ) < 2 ^ P.p := by positivity
  have h2 : ‖((c.getD i 0 : ℤ) : ℂ) / 2 ^ P.p - P.fn i (-1)‖ ≤
      (P.wt.getD i 0 : ℝ) * (E₁ / 2 ^ P.p) := by
    have e1 := fn_int P i (-1)
    rw [Int.cast_neg, Int.cast_one] at e1
    have e2 : ((c.getD i 0 : ℤ) : ℂ) / 2 ^ P.p - P.fn i (-1) = (P2.toC
        ⟨((c.getD i 0 - stairVal (-1) (P.sol.getD i ([], [])).1 : ℤ) : ℝ),
          ((-stairVal (-1) (P.sol.getD i ([], [])).2 : ℤ) : ℝ)⟩) / 2 ^ P.p := by
      rw [e1, ← sub_div]
      simp only [P2.toC]
      push_cast; ring
    rw [e2, norm_div, norm_pow, Complex.norm_ofNat, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((P2.norm_toC _).trans ?_) h2p.le
    simp only
    rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs, Int.natAbs_neg]
    exact_mod_cast h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h i hi) h2).trans_eq ?_)
  push_cast; ring

/-- **The end of a path**: the real part of a function. -/
theorem Near.re {P : Panel} {Z : ℕ → ℂ → ℂ} {E : ℕ} (h : Near P Z 1 E) {i : ℕ}
    (hi : i < P.sol.length) :
    |(Z i (P.pt 1)).re - (stairVal 1 (P.sol.getD i ([], [])).1 : ℝ) / 2 ^ P.p| ≤
      (P.wt.getD i 0 : ℝ) * (E / 2 ^ P.p) := by
  have e1 := fn_int P i 1
  rw [Int.cast_one] at e1
  have h1 := (Complex.abs_re_le_norm _).trans (h i hi)
  have e2 : (P.fn i 1).re = (stairVal 1 (P.sol.getD i ([], [])).1 : ℝ) / 2 ^ P.p := by
    rw [e1, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    simp [P2.toC]
  rwa [Complex.sub_re, e2] at h1

end QED.Quadrature.ComplexPanel
end
