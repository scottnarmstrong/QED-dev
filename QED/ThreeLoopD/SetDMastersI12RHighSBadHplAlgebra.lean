/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadHplRat
public import QED.Polylog.HPLShuffle

/-!
# Set (d), master I₁₂: products of rational HPL expressions

Multiplication combines the scalar monomials and uses the shuffle
product for the words. Evaluating the resulting list gives the
pointwise product on the open unit interval.
-/

public section

open Real Set QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- A rational constant term. -/
@[expose] def i12HSBadHplRational (c : ℚ) : I12HSBadHplTerm :=
  ⟨c, 0, 0, 0, 0, 0, 0, []⟩

/-- Multiply the scalar parts and put the result on a particular shuffled word. -/
@[expose] def I12HSBadHplTerm.productWord (u v : I12HSBadHplTerm) (w : List Letter) :
    I12HSBadHplTerm :=
  ⟨u.coeff * v.coeff, u.logTwoPower + v.logTwoPower,
    u.piSquarePower + v.piSquarePower, u.zetaThreePower + v.zetaThreePower,
    u.xPower + v.xPower, u.oneSubPower + v.oneSubPower, u.oneAddPower + v.oneAddPower, w⟩

/-- Shuffle product of two individual terms. -/
@[expose] def I12HSBadHplTerm.product (u v : I12HSBadHplTerm) : List I12HSBadHplTerm :=
  (shuffle u.word v.word).map (u.productWord v)

/-- Distribute the shuffle product over the two lists. -/
@[expose] def i12HSBadHplProduct (us vs : List I12HSBadHplTerm) : List I12HSBadHplTerm :=
  us.flatMap fun u => vs.flatMap u.product

/-- Repeated shuffle product. -/
@[expose] def i12HSBadHplPower (us : List I12HSBadHplTerm) : ℕ → List I12HSBadHplTerm
  | 0 => [i12HSBadHplRational 1]
  | n + 1 => i12HSBadHplProduct (i12HSBadHplPower us n) us

theorem i12HSBadHplEval_single (m : I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplEval [m] x = m.eval x := by
  simp [i12HSBadHplEval]

theorem i12HSBadHplRational_eval (c : ℚ) (x : ℝ) :
    (i12HSBadHplRational c).eval x = (c : ℝ) := by
  simp [i12HSBadHplRational, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant]

private theorem I12HSBadHplTerm.product_eval (u v : I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (u.product v) x = u.eval x * v.eval x := by
  have hp := sub_pos.mpr hx.2
  have hq : 0 < 1 + x := by linarith [hx.1]
  let a (m : I12HSBadHplTerm) :=
    m.constant * (x ^ m.xPower * (1 - x) ^ m.oneSubPower * (1 + x) ^ m.oneAddPower)
  have he (w : List Letter) : (u.productWord v w).eval x = (a u * a v) * hpl w x := by
    simp only [I12HSBadHplTerm.productWord, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant,
      Rat.cast_mul, pow_add, zpow_add₀ hx.1.ne', zpow_add₀ hp.ne', zpow_add₀ hq.ne', a]
    ring
  unfold i12HSBadHplEval I12HSBadHplTerm.product
  rw [List.map_map]
  change ((shuffle u.word v.word).map fun w => (u.productWord v w).eval x).sum = _
  simp only [he]
  suffices hh : ∀ ws : List (List Letter),
      (ws.map fun w => a u * a v * hpl w x).sum =
        a u * a v * (ws.map fun w => hpl w x).sum by
    rw [hh, ← hpl_mul_hpl _ _ hx]
    change a u * a v * (hpl u.word x * hpl v.word x) =
      (a u * hpl u.word x) * (a v * hpl v.word x)
    ring
  intro ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- Evaluation turns the list shuffle product into multiplication. -/
theorem i12HSBadHplEval_product (us vs : List I12HSBadHplTerm) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadHplProduct us vs) x =
      i12HSBadHplEval us x * i12HSBadHplEval vs x := by
  have hr (m : I12HSBadHplTerm) (ls : List I12HSBadHplTerm) :
      i12HSBadHplEval (ls.flatMap m.product) x = m.eval x * i12HSBadHplEval ls x := by
    induction ls with
    | nil => simp [i12HSBadHplEval]
    | cons l ls ih =>
      rw [List.flatMap_cons, i12HSBadHplEval_append, m.product_eval l hx, ih]
      simp only [i12HSBadHplEval, List.map_cons, List.sum_cons, mul_add]
  induction us with
  | nil => simp [i12HSBadHplProduct, i12HSBadHplEval]
  | cons u us ih =>
    rw [i12HSBadHplProduct, List.flatMap_cons, i12HSBadHplEval_append, hr]
    change u.eval x * i12HSBadHplEval vs x +
      i12HSBadHplEval (i12HSBadHplProduct us vs) x = _
    rw [ih]
    simp only [i12HSBadHplEval, List.map_cons, List.sum_cons, add_mul]

theorem i12HSBadHplEval_power (us : List I12HSBadHplTerm) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadHplPower us n) x = i12HSBadHplEval us x ^ n := by
  induction n with
  | zero => simp [i12HSBadHplPower, i12HSBadHplEval_single, i12HSBadHplRational_eval]
  | succ n ih =>
    rw [i12HSBadHplPower, i12HSBadHplEval_product _ _ hx, ih, pow_succ]

/-- Concatenate a range of lists to represent a finite sum. -/
@[expose] def i12HSBadHplSumTerms (n : ℕ) (f : ℕ → List I12HSBadHplTerm) :
    List I12HSBadHplTerm :=
  (List.range n).flatMap f

theorem i12HSBadHplEval_sumTerms (n : ℕ) (f : ℕ → List I12HSBadHplTerm) (x : ℝ) :
    i12HSBadHplEval (i12HSBadHplSumTerms n f) x =
      ∑ i ∈ Finset.range n, i12HSBadHplEval (f i) x := by
  induction n with
  | zero => simp [i12HSBadHplSumTerms, i12HSBadHplEval]
  | succ n ih =>
    rw [i12HSBadHplSumTerms, List.range_succ, List.flatMap_append, i12HSBadHplEval_append,
      ← i12HSBadHplSumTerms, ih, Finset.sum_range_succ]
    simp

end QED.ThreeLoopD
