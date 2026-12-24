/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpRows
import QED.ThreeLoopE.SetEF3jSharpChkQ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The regrouping of `jSharp - jSub`

`jsKL d s t E l α` is the numerator `l` with the power of the three blocks at the parameters `s, t`
and a real factor `E`, a product of exponentials. The soft terms of `jSharp` and `jSub` are equal.
`jSharp_sub_eq` writes the difference of the other eight as

* the change of the damping of the lines `2, 5`, times the reduced graph with its own subtractions
  (`jsSa`, `jsSb`) and with the on-shell exponential of the lines `1, 4`;
* the change of the damping of the lines `1, 4` in the terms with `P A`;
* the terms with `P`, split into the parts with `u` (`jsQ1`) and without `u` (`jsQ0`).
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-- The exponential of the block `{2, 5}`: on shell, or sharp minus on shell. -/
@[expose] noncomputable def jsEA (i : Bool) (α : Fin 6 → ℝ) : ℝ :=
  bif i then Real.exp (-α 2) - Real.exp (-(α 5 ^ 2 / jV α)) else Real.exp (-(α 5 ^ 2 / jV α))

/-- The on-shell exponential of the block `{1, 4}`. -/
@[expose] noncomputable def jsEW (s : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  Real.exp (-(jdB s α ^ 2 / jdW s α))

/-- The exponential of the outer block. -/
@[expose] noncomputable def jsET (s t : ℝ) (α : Fin 6 → ℝ) : ℝ :=
  Real.exp (-(jdC s t α ^ 2 / jdT s t α))

/-- The common factor: the powers of the parameters and of the three blocks, and a real number. -/
@[expose] noncomputable def jsKer (d : ℂ) (s t E : ℝ) (α : Fin 6 → ℝ) : ℂ :=
  (jdPre α : ℂ) * ((jV α * jdW s α * jdT s t α : ℝ) : ℂ) ^ (-d / 2) * (E : ℂ)

/-- The common factor times a numerator. -/
@[expose] noncomputable def jsKL (d : ℂ) (s t E : ℝ) (l : LinComb) (α : Fin 6 → ℝ) : ℂ :=
  jsKer d s t E α * jpEv d s t α l

variable {d : ℂ} {s t : ℝ} {α : Fin 6 → ℝ}

theorem jsEv_sum (ls : List (Poly × LinComb)) : jpEv d s t α (jpSum ls) =
    (ls.map fun p => Poly.eval d p.1 * jpEv d s t α p.2).sum := by
  unfold jpEv jpSum
  rw [LinComb.eval_sumTree, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => LinComb.eval_smul _ _ _ _

private theorem ev_XX (h : ∀ i, 0 < α i) (l : LinComb) : jpEv d s t α (jsXX l) =
    ((α 5 / jV α : ℝ) ^ 2 - 2 * (α 5 / jV α : ℝ)) * jpEv d s t α l := by
  have hx : (α 5 / jV α : ℝ) ≠ 0 := (div_pos (h 5) (jdV_pos h)).ne'
  unfold jpEv jsXX
  rw [LinComb.eval_add]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, LinComb.eval_cons] at ih ⊢
    rw [add_add_add_comm, ih, mul_add]
    congr 1
    obtain ⟨lab, p⟩ := x
    match lab with
    | [i, j, k, a, c, b] =>
      simp only [jpJ, jdMon, Poly.int_add_eq, Poly.eval_smul, zpow_add₀ hx, zpow_ofNat]
      push_cast; ring
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ ::
        _ :: _ => simp [jpJ]

private theorem ev_Q (h : ∀ i, 0 < α i) : jpEv d s t α jsQ = jpEv d s t α jsQ1 +
    ((α 2 / jV α : ℝ) : ℂ) ^ 2 * jpEv d s t α jsQ0 := by
  have e := jsEv_sum (d := d) (s := s) (t := t) (α := α)
    [([-1], jsQ), ([1], jsQ1), ([1], jsQ0), ([1], jsXX jsQ0)]
  rw [List.isEmpty_iff.1 jsQ_split] at e
  have x := ev_XX (d := d) (s := s) (t := t) h jsQ0
  unfold jpEv at x
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, jpEv,
    LinComb.eval_nil, Poly.eval_cons, Poly.eval_nil] at e
  have hx : α 2 / jV α = 1 - α 5 / jV α := by
    have := (jdV_pos h).ne'
    rw [eq_sub_iff_add_eq, ← add_div]; exact div_self this
  rw [hx]
  unfold jpEv
  push_cast at e x ⊢
  linear_combination e + x

private theorem exp_E (a b : Bool) (s t : ℝ) (α : Fin 6 → ℝ) : Real.exp (-jsE a b s t α) =
    (bif a then Real.exp (-(α 5 ^ 2 / jV α)) else Real.exp (-α 2)) *
      (bif b then jsEW s α else Real.exp (-α 1)) * jsET s t α := by
  unfold jsE jsEW jsET
  cases a <;> cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    rw [← Real.exp_add, ← Real.exp_add] <;> congr 1 <;> ring

private theorem pre_eq (α : Fin 6 → ℝ) :
    (∏ i, (α i : ℂ) ^ (jNu i - 1)) = (jdPre α : ℂ) := by
  simp [Fin.prod_univ_succ, jNu, jdPre]; ring

/-- The factor of `C`. -/
private noncomputable def fC (S : JForest) : ℂ := bif S.hasC then 1 / 4 else 1

private theorem term_A (S : JForest) (hA : S.hasA = true) (hd : (d + 2) * (d - 1) ≠ 0) :
    2 * ((d + 2) * (d - 1)) * (jsTerm S d α - jTerm S d α) = -(d - 1) * (d - 2) * (fC S *
      (jsKL d 0 (jParT S) (jsEA false α * (bif S.hasP then Real.exp (-α 1) else jsEW 0 α) *
          jsET 0 (jParT S) α) (jsR1 S) α +
        (d + 2) * (d - 1) * jsKL d 0 (jParT S) (jsEA true α *
          (bif S.hasP then Real.exp (-α 1) else jsEW 0 α) * jsET 0 (jParT S) α) (jsPh S) α +
        jsKL d 0 (jParT S) (jsEA false α * ((bif S.hasP then Real.exp (-α 1) else jsEW 0 α) -
          jsEW 0 α) * jsET 0 (jParT S) α) (jpA2 (jsBase S)) α)) := by
  have hs : jParS S = 0 := by simp [jParS, hA]
  have hn : jNumer S = jpA2 (jsBase S) := by simp only [jNumer, jsBase, hA, Bool.cond_true]
  have hE : jForE S α = jsE true true 0 (jParT S) α := by rw [jForE, hs, jsE_true]
  have hD : (Poly.eval d jpDen : ℂ) = (d + 2) * (d - 1) := by simp [jpDen]; ring
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hd
  simp only [jsTerm, jTerm, jsNum, jScale, pre_eq, hE, exp_E, hs, hn, hA, jForU, jsKL, jsKer,
    jsR1, jsEv_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hD, fC, jsEA,
    Bool.cond_true, Bool.cond_false, Poly.eval_cons, Poly.eval_nil]
  cases S.hasP <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false] <;>
    push_cast <;> field_simp <;> ring

private theorem term_P (S : JForest) (hA : S.hasA = false) (hP : S.hasP = true)
    (hD : S.hasD = false) : jsTerm S d α - jTerm S d α = -(d - 1) * (d - 2) * (fC S *
      jsKL d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α) * jsET 1 0 α)
        (jsBase S) α) := by
  have hs : jParS S = 1 := by simp [jParS, hA, hD]
  have ht : jParT S = 0 := by simp [jParT, hP]
  have hn : jNumer S = jsBase S := by simp only [jNumer, jsBase, hA, Bool.cond_false]
  have hE : jForE S α = jsE true true 1 0 α := by rw [jForE, hs, ht, jsE_true]
  simp only [jsTerm, jTerm, jsNum, jScale, pre_eq, hE, exp_E, hs, ht, hn, hA, hP, jForU, jsKL,
    jsKer, fC, jsEA, Bool.cond_true, Bool.cond_false, Bool.not_true]
  push_cast; ring

/-- The change of the damping of the lines `2, 5`, times the subtracted reduced graph. -/
@[expose] noncomputable def jsLowDiff (i : Bool) (X : JForest → LinComb) (d : ℂ)
    (α : Fin 6 → ℝ) : ℂ :=
  jsKL d 0 1 (jsEA i α * jsEW 0 α * jsET 0 1 α) (jsSa X) α -
    jsKL d 0 0 (jsEA i α * jsEW 0 α * jsET 0 0 α) (jsSb X) α

/-- The product terms: change of the damping of the lines `1, 4`, with both blocks contracted. -/
@[expose] noncomputable def jsProdT (i : Bool) (l : LinComb) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  jsKL d 0 0 (jsEA i α * (Real.exp (-α 1) - jsEW 0 α) * jsET 0 0 α) l α

/-- The change of both dampings in the terms with `P`, for the numerator without `u`. -/
@[expose] noncomputable def jsPv (l : LinComb) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  jsKL d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α) * jsET 1 0 α *
    (α 2 / jV α) ^ 2) l α

/-- The terms with `P` of degree one in `u`, with the subtraction of the lines `2, 5`. -/
@[expose] noncomputable def jsPu (l : LinComb) (d : ℂ) (α : Fin 6 → ℝ) : ℂ :=
  jsKL d 1 0 ((Real.exp (-α 2) * Real.exp (-α 1) - jsEA false α * jsEW 1 α) * jsET 1 0 α) l α -
    jsProdT false l d α

/-- **The difference of the two densities**, for `(d + 2) (d - 1) ≠ 0`. -/
theorem jSharp_sub_eq (hd : (d + 2) * (d - 1) ≠ 0) (h : ∀ i, 0 < α i) :
    jSharp d α - jSub d α = -(d - 1) * (d - 2) / (8 * ((d + 2) * (d - 1))) *
        (jsProdT false (jsSp jsR1) d α + jsProdT false jsQM d α - jsLowDiff false jsR1 d α) +
      -(d - 1) * (d - 2) / 8 * (jsProdT true (jsSp jsPh) d α - jsLowDiff true jsPh d α) -
      -(d - 1) * (d - 2) / 4 * (jsPv jsQ0 d α + jsPu jsQ1 d α) := by
  have hD : (Poly.eval d jpDen : ℂ) = (d + 2) * (d - 1) := by simp [jpDen]; ring
  have a1 := term_A (α := α) .A rfl hd
  have a2 := term_A (α := α) .PA rfl hd
  have a3 := term_A (α := α) .AC rfl hd
  have a4 := term_A (α := α) .PAC rfl hd
  have a5 := term_A (α := α) .AD rfl hd
  have a6 := term_A (α := α) .ACD rfl hd
  have p1 := term_P (d := d) (α := α) .P rfl rfl rfl
  have p2 := term_P (d := d) (α := α) .PC rfl rfl rfl
  have s1 := jsTerm_soft (S := .one) rfl rfl d α
  have s2 := jsTerm_soft (S := .C) rfl rfl d α
  have s3 := jsTerm_soft (S := .D) rfl rfl d α
  have s4 := jsTerm_soft (S := .CD) rfl rfl d α
  have q := ev_Q (d := d) (s := 1) (t := 0) h
  rw [jsQ, jsEv_sum] at q
  have hd8 : (8 : ℂ) * ((d + 2) * (d - 1)) ≠ 0 := mul_ne_zero (by norm_num) hd
  have clear (X Y Z c : ℂ) : 8 * ((d + 2) * (d - 1)) * (c / (8 * ((d + 2) * (d - 1))) * X +
      c / 8 * Y - c / 4 * Z) = c * X + (d + 2) * (d - 1) * c * Y -
        2 * ((d + 2) * (d - 1)) * c * Z := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hd
    field_simp
    ring
  refine mul_left_cancel₀ hd8 ?_
  rw [clear]
  simp only [jSharp, jSub, JForest.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    s1, s2, s3, s4]
  simp only [JForest.card, JForest.hasA, JForest.hasC, JForest.hasD, JForest.hasP, fC, jParT,
    jsBase, Bool.or_false, Bool.or_true, Bool.cond_false, Bool.cond_true, Bool.toNat_true,
    Bool.toNat_false, sub_self, mul_zero, jsKL, jsKer] at a1 a2 a3 a4 a5 a6 p1 p2 ⊢
  simp only [jsLowDiff, jsProdT, jsPv, jsPu, jsKL, jsKer, jsSa, jsSb, jsSp, jsQM, jsQA, jsEv_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval_cons, Poly.eval_nil,
    Poly.eval_smul, hD] at q ⊢
  generalize ((jV α * jdW 1 α * jdT 1 0 α : ℝ) : ℂ) ^ (-d / 2) = U₁ at *
  generalize ((jV α * jdW 0 α * jdT 0 0 α : ℝ) : ℂ) ^ (-d / 2) = U₂ at *
  generalize ((jV α * jdW 0 α * jdT 0 1 α : ℝ) : ℂ) ^ (-d / 2) = U₃ at *
  push_cast at a1 a2 a3 a4 a5 a6 p1 p2 q ⊢
  linear_combination (-4 : ℂ) * a1 + 4 * a2 + 4 * a3 - 4 * a4 + 4 * a5 - 4 * a6 -
    8 * ((d + 2) * (d - 1)) * p1 + 8 * ((d + 2) * (d - 1)) * p2 +
    2 * ((d + 2) * (d - 1)) * (d - 1) * (d - 2) * ((jdPre α : ℂ) * U₁ * ((Complex.exp (-α 2) *
      Complex.exp (-α 1) - jsEA false α * jsEW 1 α) * jsET 1 0 α)) * q

end QED.ThreeLoopE.SetEF3j
