/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterTwoRootModel
public import QED.ThreeLoopE.SetEMastersI4OuterHarmonicReg
public import QED.Polylog.Basic
import QED.Polylog.HPLValues
import QED.Polylog.HPLValues4

/-!
# Set (e), master I₄: endpoint constants of the two-root alphabet to weight four

Logarithmic polynomials with rational coefficients in `π ^ 2` and `ζ(3)`
are finite lists of monomials with computable sums and products. The
regularized endpoint words of length at most four are single monomials.
-/

@[expose] public section

open Set Real Polynomial
open QED.Polylog QED.Polylog.HPL
open QED.Polylog.HPL.Letter

namespace QED.ThreeLoopE

/-- A logarithmic polynomial. The term `(q, k, a, b)` is `q * log ^ k * (π ^ 2) ^ a * ζ(3) ^ b`. -/
structure I4RayLogPoly where
  /-- The monomials. -/
  terms : List (ℚ × ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

namespace I4RayLogPoly

/-- The real polynomial in the logarithm of one monomial. -/
noncomputable def termPoly (t : ℚ × ℕ × ℕ × ℕ) : Polynomial ℝ :=
  C ((t.1 : ℝ) * (π ^ 2) ^ t.2.2.1 * zeta3 ^ t.2.2.2) * X ^ t.2.1

/-- The real polynomial in the logarithm. -/
noncomputable def toPoly (P : I4RayLogPoly) : Polynomial ℝ := (P.terms.map termPoly).sum

/-- Insert one monomial and collect equal exponents. -/
def insert (t : ℚ × ℕ × ℕ × ℕ) : List (ℚ × ℕ × ℕ × ℕ) → List (ℚ × ℕ × ℕ × ℕ)
  | [] => if t.1 = 0 then [] else [t]
  | s :: l => if t.2 = s.2 then
      if t.1 + s.1 = 0 then l else (t.1 + s.1, s.2) :: l
    else s :: insert t l

/-- Collected sum. -/
def add (P Q : I4RayLogPoly) : I4RayLogPoly := ⟨P.terms.foldr insert Q.terms⟩

/-- Product of two monomials. -/
def termMul (t s : ℚ × ℕ × ℕ × ℕ) : ℚ × ℕ × ℕ × ℕ :=
  (t.1 * s.1, t.2.1 + s.2.1, t.2.2.1 + s.2.2.1, t.2.2.2 + s.2.2.2)

/-- Collected product. -/
def mul (P Q : I4RayLogPoly) : I4RayLogPoly :=
  ⟨P.terms.foldr (fun t l => (Q.terms.map (termMul t)).foldr insert l) []⟩

/-- Opposite. -/
def neg (P : I4RayLogPoly) : I4RayLogPoly := ⟨P.terms.map fun t => (-t.1, t.2)⟩

instance : Zero I4RayLogPoly := ⟨⟨[]⟩⟩
instance : One I4RayLogPoly := ⟨⟨[(1, 0, 0, 0)]⟩⟩
instance : Add I4RayLogPoly := ⟨add⟩
instance : Mul I4RayLogPoly := ⟨mul⟩
instance : Neg I4RayLogPoly := ⟨neg⟩

theorem toPoly_zero : toPoly 0 = 0 := rfl

theorem toPoly_one : toPoly 1 = 1 := by
  change (List.map termPoly [((1 : ℚ), 0, 0, 0)]).sum = 1
  simp [termPoly]

private theorem sum_insert (t : ℚ × ℕ × ℕ × ℕ) (l : List (ℚ × ℕ × ℕ × ℕ)) :
    ((insert t l).map termPoly).sum = termPoly t + (l.map termPoly).sum := by
  induction l with
  | nil =>
    simp only [insert]
    split_ifs with h
    · simp [termPoly, h]
    · simp
  | cons s l ih =>
    simp only [insert]
    split_ifs with h h'
    · have h₁ : termPoly t + termPoly s = 0 := by
        have h₂ : ((t.1 : ℝ) + (s.1 : ℝ)) = 0 := by exact_mod_cast h'
        simp only [termPoly, h, ← add_mul, ← C_add, h₂, zero_mul, map_zero]
      rw [List.map_cons, List.sum_cons, ← add_assoc, h₁, zero_add]
    · simp only [List.map_cons, List.sum_cons, ← add_assoc]
      congr 1
      simp only [termPoly, h, ← add_mul, ← C_add, Rat.cast_add]
    · simp only [List.map_cons, List.sum_cons, ih]
      ring

private theorem sum_foldr_insert (l m : List (ℚ × ℕ × ℕ × ℕ)) :
    ((l.foldr insert m).map termPoly).sum = (l.map termPoly).sum + (m.map termPoly).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.foldr_cons, sum_insert, ih, List.map_cons, List.sum_cons]; ring

theorem toPoly_add (P Q : I4RayLogPoly) : (P + Q).toPoly = P.toPoly + Q.toPoly :=
  sum_foldr_insert P.terms Q.terms

private theorem termPoly_mul (t s : ℚ × ℕ × ℕ × ℕ) :
    termPoly (termMul t s) = termPoly t * termPoly s := by
  simp only [termPoly, termMul, Rat.cast_mul, pow_add, C_mul]
  ring

theorem toPoly_mul (P Q : I4RayLogPoly) : (P * Q).toPoly = P.toPoly * Q.toPoly := by
  have hs (t : ℚ × ℕ × ℕ × ℕ) (l : List (ℚ × ℕ × ℕ × ℕ)) :
      ((l.map (termMul t)).map termPoly).sum = termPoly t * (l.map termPoly).sum := by
    induction l with
    | nil => simp
    | cons s l ih => simp only [List.map_cons, List.sum_cons, ih, termPoly_mul, mul_add]
  change ((P.terms.foldr (fun t l => (Q.terms.map (termMul t)).foldr insert l) []).map
    termPoly).sum = (P.terms.map termPoly).sum * (Q.terms.map termPoly).sum
  induction P.terms with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons, sum_foldr_insert, hs, ih, List.map_cons, List.sum_cons, add_mul]

theorem toPoly_neg (P : I4RayLogPoly) : (-P).toPoly = -P.toPoly := by
  change ((P.terms.map fun t => (-t.1, t.2)).map termPoly).sum = -(P.terms.map termPoly).sum
  induction P.terms with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, ih, neg_add]
    congr 1
    simp only [termPoly, Rat.cast_neg, neg_mul, C_neg]

end I4RayLogPoly

/-- The endpoint words of the kernels `1 / t` and `1 / (t - 1)` to length four. -/
def i4RayEndpoint : List Letter → I4RayLogPoly
  | [] => 1
  | [zero, one] => ⟨[(-1 / 6, 0, 1, 0)]⟩
  | [one, zero] => ⟨[(1 / 6, 0, 1, 0)]⟩
  | [zero, zero, one] => ⟨[(-1, 0, 0, 1)]⟩
  | [zero, one, zero] => ⟨[(2, 0, 0, 1)]⟩
  | [zero, one, one] => ⟨[(1, 0, 0, 1)]⟩
  | [one, zero, zero] => ⟨[(-1, 0, 0, 1)]⟩
  | [one, zero, one] => ⟨[(-2, 0, 0, 1)]⟩
  | [one, one, zero] => ⟨[(1, 0, 0, 1)]⟩
  | [zero, zero, zero, one] => ⟨[(-1 / 90, 0, 2, 0)]⟩
  | [zero, zero, one, zero] => ⟨[(1 / 30, 0, 2, 0)]⟩
  | [zero, zero, one, one] => ⟨[(1 / 360, 0, 2, 0)]⟩
  | [zero, one, zero, zero] => ⟨[(-1 / 30, 0, 2, 0)]⟩
  | [zero, one, zero, one] => ⟨[(1 / 120, 0, 2, 0)]⟩
  | [zero, one, one, zero] => ⟨[(-1 / 72, 0, 2, 0)]⟩
  | [zero, one, one, one] => ⟨[(-1 / 90, 0, 2, 0)]⟩
  | [one, zero, zero, zero] => ⟨[(1 / 90, 0, 2, 0)]⟩
  | [one, zero, zero, one] => ⟨[(-1 / 72, 0, 2, 0)]⟩
  | [one, zero, one, zero] => ⟨[(7 / 360, 0, 2, 0)]⟩
  | [one, zero, one, one] => ⟨[(1 / 30, 0, 2, 0)]⟩
  | [one, one, zero, zero] => ⟨[(-1 / 360, 0, 2, 0)]⟩
  | [one, one, zero, one] => ⟨[(-1 / 30, 0, 2, 0)]⟩
  | [one, one, one, zero] => ⟨[(1 / 90, 0, 2, 0)]⟩  | _ => 0

private theorem i4_reg_z : hplReg [zero] = 0 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_at_one]

private theorem i4_reg_o : hplReg [one] = 0 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil]

private theorem i4_reg_zz : hplReg [zero, zero] = 0 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_at_one]

private theorem i4_reg_zo : hplReg [zero, one] = (1) / 6 * π ^ 2 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_at_one]
  ring

private theorem i4_reg_oz : hplReg [one, zero] = (-1) / 6 * π ^ 2 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_one_at_one]
  try ring

private theorem i4_reg_oo : hplReg [one, one] = 0 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_one_at_one]

private theorem i4_reg_zzz : hplReg [zero, zero, zero] = 0 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_zero_at_one]

private theorem i4_reg_zzo : hplReg [zero, zero, one] = (1) / 1 * zeta3 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_one_at_one]
  ring

private theorem i4_reg_zoz : hplReg [zero, one, zero] = (-2) / 1 * zeta3 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_zero_at_one]
  ring

private theorem i4_reg_zoo : hplReg [zero, one, one] = (1) / 1 * zeta3 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_one_at_one]
  ring

private theorem i4_reg_ozz : hplReg [one, zero, zero] = (1) / 1 * zeta3 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_one_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_one_at_one]
  try ring

private theorem i4_reg_ozo : hplReg [one, zero, one] = (-2) / 1 * zeta3 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_one_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_one_at_one]
  try ring

private theorem i4_reg_ooz : hplReg [one, one, zero] = (1) / 1 * zeta3 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_one_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_one_at_one]
  try ring

private theorem i4_reg_ooo : hplReg [one, one, one] = 0 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_one_at_one, hpl_zero_one_zero_at_one,
    hpl_zero_one_one_at_one]

private theorem i4_reg_zzzz : hplReg [zero, zero, zero, zero] = 0 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_zero_zero_at_one]

private theorem i4_reg_zzzo : hplReg [zero, zero, zero, one] = (1) / 90 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_zero_one_at_one]
  ring

private theorem i4_reg_zzoz : hplReg [zero, zero, one, zero] = (-1) / 30 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_one_zero_at_one]
  ring

private theorem i4_reg_zzoo : hplReg [zero, zero, one, one] = (1) / 360 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_zero_one_one_at_one]
  ring

private theorem i4_reg_zozz : hplReg [zero, one, zero, zero] = (1) / 30 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_zero_zero_at_one]
  ring

private theorem i4_reg_zozo : hplReg [zero, one, zero, one] = (1) / 120 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_zero_one_at_one]
  ring

private theorem i4_reg_zooz : hplReg [zero, one, one, zero] = (-1) / 72 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_one_zero_at_one]
  ring

private theorem i4_reg_zooo : hplReg [zero, one, one, one] = (1) / 90 * π ^ 4 := by
  rw [hplReg_eq_hpl_one (by decide), hpl_zero_one_one_one_at_one]
  ring

private theorem i4_reg_ozzz : hplReg [one, zero, zero, zero] = (-1) / 90 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_ozzo : hplReg [one, zero, zero, one] = (-1) / 72 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_ozoz : hplReg [one, zero, one, zero] = (7) / 360 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_ozoo : hplReg [one, zero, one, one] = (-1) / 30 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_oozz : hplReg [one, one, zero, zero] = (-1) / 360 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_oozo : hplReg [one, one, zero, one] = (1) / 30 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_oooz : hplReg [one, one, one, zero] = (-1) / 90 * π ^ 4 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]
  try ring

private theorem i4_reg_oooo : hplReg [one, one, one, one] = 0 := by
  norm_num [hplReg, regExpandWord, splitOnes, regExpand, insertOne, shuffle, shuffleAux, evalExp,
    hpl_nil,
    hpl_zero_zero_zero_one_at_one, hpl_zero_zero_one_zero_at_one,
    hpl_zero_one_zero_zero_at_one, hpl_zero_one_zero_one_at_one,
    hpl_zero_zero_one_one_at_one, hpl_zero_one_one_zero_at_one,
    hpl_zero_one_one_one_at_one]

private theorem i4_ray_endpoint_harmonic {w : List Letter} (hw : ∀ e ∈ w, e = zero ∨ e = one) :
    i4OuterTwoRootEndpoint zero one w = i4OuterHarmonicWordSign w * hplReg w := by
  have hm : w.map (i4OuterBinaryLabel zero) = w := by
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun e he => ?_
    rcases hw e he with rfl | rfl <;> rfl
  rw [i4_outer_two_root_endpoint_model (by decide) hw, hm, i4_outer_harmonic_endpoint_eq_reg]

private theorem i4_ray_endpoint_of_binary {w : List Letter} (hw : ∀ e ∈ w, e = zero ∨ e = one)
    {c : ℝ} (h : hplReg w = c) (hc : (i4RayEndpoint w).toPoly = C (i4OuterHarmonicWordSign w * c)) :
    (i4RayEndpoint w).toPoly = C (i4OuterTwoRootEndpoint zero one w) := by
  rw [hc, i4_ray_endpoint_harmonic hw, h]

private theorem i4_ray_endpoint_of_mem {w : List Letter} (hw : negOne ∈ w)
    (h : i4RayEndpoint w = 0) :
    (i4RayEndpoint w).toPoly = C (i4OuterTwoRootEndpoint zero one w) := by
  rw [h, I4RayLogPoly.toPoly_zero, i4_outer_two_root_endpoint_eq_zero_of_mem (by decide) (by decide)
    hw, map_zero]

local macro "ray_zero" h:ident : tactic =>
  `(tactic| exact i4_ray_endpoint_of_binary (by decide) $h (by
    rw [mul_zero, map_zero]; exact I4RayLogPoly.toPoly_zero))

local macro "ray_const" h:ident : tactic =>
  `(tactic| exact i4_ray_endpoint_of_binary (by decide) $h (by
    simp only [i4RayEndpoint, I4RayLogPoly.toPoly, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, I4RayLogPoly.termPoly, pow_zero, pow_one, mul_one, add_zero]
    congr 1
    norm_num [i4OuterHarmonicWordSign, i4OuterHarmonicSign] <;> ring))

theorem i4_ray_endpoint_value {w : List Letter} (hw : w.length ≤ 4) :
    (i4RayEndpoint w).toPoly = C (i4OuterTwoRootEndpoint zero one w) := by
  by_cases hm : negOne ∈ w
  · refine i4_ray_endpoint_of_mem hm ?_
    match w, hw with
    | [], _ => simp at hm
    | [a], _ => cases a <;> rfl
    | [a, b], _ => cases a <;> cases b <;> first | rfl | (revert hm; decide)
    | [a, b, c], _ =>
      cases a <;> cases b <;> cases c <;> first | rfl | (revert hm; decide)
    | [a, b, c, d], _ =>
      cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | (revert hm; decide)
  · match w, hw with
    | [], _ =>
      rw [i4_ray_endpoint_harmonic (by simp)]
      have h : hplReg [] = 1 := by rw [hplReg_eq_hpl_one (by decide), hpl_nil]
      simp [i4RayEndpoint, I4RayLogPoly.toPoly_one, i4OuterHarmonicWordSign, h]
    | [a], _ =>
      cases a
      · ray_zero i4_reg_z
      · ray_zero i4_reg_o
      · exact (hm (by decide)).elim
    | [a, b], _ =>
      cases a <;> cases b
      · ray_zero i4_reg_zz
      · ray_const i4_reg_zo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_oz
      · ray_zero i4_reg_oo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
    | [a, b, c], _ =>
      cases a <;> cases b <;> cases c
      · ray_zero i4_reg_zzz
      · ray_const i4_reg_zzo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_zoz
      · ray_const i4_reg_zoo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · ray_const i4_reg_ozz
      · ray_const i4_reg_ozo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_ooz
      · ray_zero i4_reg_ooo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
    | [a, b, c, d], _ =>
      cases a <;> cases b <;> cases c <;> cases d
      · ray_zero i4_reg_zzzz
      · ray_const i4_reg_zzzo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_zzoz
      · ray_const i4_reg_zzoo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · ray_const i4_reg_zozz
      · ray_const i4_reg_zozo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_zooz
      · ray_const i4_reg_zooo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · ray_const i4_reg_ozzz
      · ray_const i4_reg_ozzo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_ozoz
      · ray_const i4_reg_ozoo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · ray_const i4_reg_oozz
      · ray_const i4_reg_oozo
      · exact (hm (by decide)).elim
      · ray_const i4_reg_oooz
      · ray_zero i4_reg_oooo
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim

end QED.ThreeLoopE

end
