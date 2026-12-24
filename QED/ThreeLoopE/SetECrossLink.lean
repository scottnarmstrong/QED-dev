/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECrossConv
public import QED.ThreeLoopE.SetESplitEval
public import QED.ThreeLoopE.SetESplitSound
public import QED.ThreeLoopE.SetEThmRA2a
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The crossed two-loop graph is the first term of the subtraction `a₂` of `f2a`

`letter_a2a`: at every point the term `0` of `ThmR.A2a.data` (four times the density) is `8 crossF`.
`crossFix_eq`: its integral over the electron parameters converges and is `8 crossFix`.

The atoms of the data are the two means and twice the covariances, up to the sign of the mixed one,
so the check compares coefficients and needs no relation between the atoms.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal

namespace QED.ThreeLoopE.GaussLetter

open Engine

/-- A term of `crossP` in the variables `d / 2`, two photon and three electron parameters, two means
and three entries of the inverse matrix. The factor is `8` times the product of the lines. -/
def linkT (t : Mono × ℤ) : Mono × ℤ :=
  match t.1 with
  | [a₁, a₂, a₃, a₄, a₅, a₆] => ([a₆, 0, 0, 1, 1, 1, a₁, a₂, a₃, a₄, a₅],
      t.2 * (2 ^ a₆ * ((-1) ^ a₄ * 2 ^ (3 - (a₃ + a₄ + a₅)))))
  | _ => ([], 0)

/-- The numerator of the data. -/
def linkP : CPoly := crossP.map linkT

/-- The form of the monomials of `crossP`. -/
def linkOk (m : Mono) : Bool :=
  match m with
  | [_, _, a₃, a₄, a₅, _] => Nat.ble (a₃ + a₄ + a₅) 3
  | _ => false

theorem crossP_linkOk : crossP.all (fun t => linkOk t.1) = true := by decide +kernel

theorem eval_linkT (v : ℕ → ℝ) (t : Mono × ℤ) (h : linkOk t.1 = true) :
    ((linkT t).2 : ℝ) * (linkT t).1.eval v = 8 * (v 3 * v 4 * v 5) *
      (t.2 * t.1.eval (ptl [v 6, v 7, v 8 / 2, -v 9 / 2, v 10 / 2, 2 * v 0])) := by
  obtain ⟨m, c⟩ := t
  match m, h with
  | [a₁, a₂, a₃, a₄, a₅, a₆], h =>
    have h3 : a₃ + a₄ + a₅ ≤ 3 := Nat.le_of_ble_eq_true h
    have e : (2 : ℝ) ^ (3 - (a₃ + a₄ + a₅)) = 8 / (2 ^ a₃ * 2 ^ a₄ * 2 ^ a₅) := by
      rw [eq_div_iff (by positivity), ← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel h3]
      norm_num
    simp only [linkT, Mono.eval_cons, Mono.eval_nil, ptl, List.getD_cons_zero,
      List.getD_cons_succ]
    push_cast
    rw [e, neg_div, neg_pow (v 9 / 2), div_pow, div_pow, div_pow, mul_pow]
    have hA : (2 : ℝ) ^ a₃ ≠ 0 := by positivity
    have hB : (2 : ℝ) ^ a₄ ≠ 0 := by positivity
    have hC : (2 : ℝ) ^ a₅ ≠ 0 := by positivity
    generalize (2 : ℝ) ^ a₃ = A at hA ⊢
    generalize (2 : ℝ) ^ a₄ = B at hB ⊢
    generalize (2 : ℝ) ^ a₅ = C at hC ⊢
    rw [div_eq_mul_inv, mul_inv, mul_inv]
    simp only [div_eq_mul_inv]
    ring

theorem eval_linkP (v : ℕ → ℝ) : linkP.eval v = 8 * (v 3 * v 4 * v 5) *
    crossP.eval (ptl [v 6, v 7, v 8 / 2, -v 9 / 2, v 10 / 2, 2 * v 0]) := by
  have H : ∀ P : CPoly, P.all (fun t => linkOk t.1) = true → CPoly.eval (P.map linkT) v =
      8 * (v 3 * v 4 * v 5) *
        P.eval (ptl [v 6, v 7, v 8 / 2, -v 9 / 2, v 10 / 2, 2 * v 0]) := by
    intro P
    induction P with
    | nil => simp
    | cons t P ih =>
      intro h
      rw [List.all_cons, Bool.and_eq_true] at h
      rw [List.map_cons, CPoly.eval_cons, CPoly.eval_cons, ih h.2, eval_linkT v t h.1]
      ring
  exact H crossP crossP_linkOk

/-- The whole graph as one block. -/
def linkFac : Fac where
  lines := [2, 3, 4]
  U := ThmR.A2a.data.p 0
  F := ThmR.A2a.data.p 1
  syms := [(ThmR.A2a.data.at 0).1, (ThmR.A2a.data.at 1).1, (ThmR.A2a.data.at 4).1,
    (ThmR.A2a.data.at 3).1, (ThmR.A2a.data.at 2).1]
  atoms := (List.range 11).map CPoly.var

/-- The certificate. -/
def linkSplit : Split := ⟨2, 3, [linkFac], [[0]], [(0, CPoly.var 6), (1, CPoly.var 7),
  (4, CPoly.var 8), (3, CPoly.var 9), (2, CPoly.var 10)], [[linkP]]⟩

/-- **The kernel check**: the numerators have the same coefficients. -/
theorem link_check : linkSplit.check ThmR.A2a.data ThmR.A2a.term0 = true := by decide +kernel

/-- **Control**: with one more term in the numerator the check fails. -/
theorem link_control : Split.check { linkSplit with num := [[([], 1) :: linkP]] }
    ThmR.A2a.data ThmR.A2a.term0 = false := by decide +kernel

/-- **The first term of `a₂`** at a point. -/
theorem letter_a2a (d : ℝ) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) {y : Fin 3 → ℝ}
    (hy : ∀ i, 0 < y i) : ThmR.A2a.data.letter ThmR.A2a.term0 d (Fin.append a y) =
      ((8 * crossF d (a 0) (a 1) y : ℝ) : ℂ) := by
  have hl : linkSplit.linesOK = true := by
    have := link_check
    rw [Split.check, Bool.and_eq_true] at this
    exact this.1
  refine (Split.letter_eq (C := linkSplit) link_check d ha hy hl).trans (congrArg _ ?_)
  have hp := Split.par_eq_place (C := linkSplit) hl a y ⟨0, Nat.one_pos⟩
  have hc : linkSplit.cst ThmR.A2a.data ThmR.A2a.term0 a = 0 := by
    simp [Split.cst, linkSplit, ThmR.A2a.term0]
  rw [hc, neg_zero, Real.exp_zero, one_mul]
  change (∏ b : Fin 1, _) + 0 = _
  rw [add_zero, Fin.prod_univ_one]
  change linkP.eval (linkFac.pt 5 (d / 2) a
    (fun j => y (Split.lineOf (C := linkSplit) hl ⟨⟨0, Nat.one_pos⟩, j⟩))) *
    linkFac.w (d / 2) a (fun j => y (Split.lineOf (C := linkSplit) hl ⟨⟨0, Nat.one_pos⟩, j⟩)) = _
  generalize hz : place a linkFac.lines
    (fun j => y (Split.lineOf (C := linkSplit) hl ⟨⟨0, Nat.one_pos⟩, j⟩)) = z
  have hz' : ∀ i ∈ List.range 2 ++ [2, 3, 4], Split.par (C := linkSplit) a y i = z i :=
    fun i hi => (hp i hi).trans (congrFun hz i)
  have z0 : z 0 = a 0 :=
    (hz' 0 (by decide)).symm.trans (Split.par_photon (C := linkSplit) a y (i := 0) Nat.two_pos)
  have z1 : z 1 = a 1 :=
    (hz' 1 (by decide)).symm.trans (Split.par_photon (C := linkSplit) a y (i := 1) Nat.one_lt_two)
  have z2 : z 2 = y 0 :=
    (hz' 2 (by decide)).symm.trans (Split.par_line (C := linkSplit) a y (0 : Fin 3))
  have z3 : z 3 = y 1 :=
    (hz' 3 (by decide)).symm.trans (Split.par_line (C := linkSplit) a y (1 : Fin 3))
  have z4 : z 4 = y 2 :=
    (hz' 4 (by decide)).symm.trans (Split.par_line (C := linkSplit) a y (2 : Fin 3))
  have hU : linkFac.U.eval z = crossU (a 0) (a 1) y := by
    simp [linkFac, ThmR.A2a.data, ThmR.A2a.polys, ThmR.Data.p, CPoly.eval, Mono.eval, z0, z1, z2,
      z3, z4, crossU]
    ring
  have hE : linkFac.F.eval z = crossE (a 0) (a 1) y := by
    simp [linkFac, ThmR.A2a.data, ThmR.A2a.polys, ThmR.Data.p, CPoly.eval, Mono.eval, z0, z1, z2,
      z3, z4, crossE]
    ring
  have hU0 : crossU (a 0) (a 1) y ≠ 0 := (crossU_pos (ha 0) (ha 1) hy).ne'
  have hw : linkFac.w (d / 2) a (fun j => y (Split.lineOf (C := linkSplit) hl ⟨⟨0, Nat.one_pos⟩, j⟩)) =
      crossU (a 0) (a 1) y ^ (-(d / 2)) *
        Real.exp (-(crossE (a 0) (a 1) y / crossU (a 0) (a 1) y)) := by
    rw [Fac.w, hz, hU, hE]
  have hs (i : ℕ) (hi : i < 11) : linkFac.pt 5 (d / 2) a
      (fun j => y (Split.lineOf (C := linkSplit) hl ⟨⟨0, Nat.one_pos⟩, j⟩)) i =
        symVal 5 [linkFac] (d / 2) z i := by
    have e : linkFac.atoms.getD i [] = CPoly.var i := by
      simp [linkFac, List.getD_eq_getElem?_getD, hi]
    rw [Fac.pt, hz, e, CPoly.eval_var]
  have hl (i : ℕ) (hi : i < 6) : symVal 5 [linkFac] (d / 2) z i = vcons (d / 2) z i :=
    symVal_lt _ _ _ _ hi
  have hn (j : ℕ) (hj : j < linkFac.syms.length) : symVal 5 [linkFac] (d / 2) z (5 + 1 + j) =
      (linkFac.syms.getD j []).eval z / crossU (a 0) (a 1) y := by
    rw [symVal_own _ _ _ _ hj, hU]
  have n0 := hn 0 (by decide)
  have n1 := hn 1 (by decide)
  have n2 := hn 2 (by decide)
  have n3 := hn 3 (by decide)
  have n4 := hn 4 (by decide)
  rw [hw, eval_linkP, hs 3 (by decide), hs 4 (by decide), hs 5 (by decide), hs 0 (by decide),
    hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide), hs 10 (by decide),
    hl 3 (by decide), hl 4 (by decide), hl 5 (by decide), hl 0 (by decide), n0, n1, n2, n3, n4]
  have key : ptl [(linkFac.syms.getD 0 []).eval z / crossU (a 0) (a 1) y,
      (linkFac.syms.getD 1 []).eval z / crossU (a 0) (a 1) y,
      (linkFac.syms.getD 2 []).eval z / crossU (a 0) (a 1) y / 2,
      -((linkFac.syms.getD 3 []).eval z / crossU (a 0) (a 1) y) / 2,
      (linkFac.syms.getD 4 []).eval z / crossU (a 0) (a 1) y / 2, 2 * vcons (d / 2) z 0] =
      crossV d (a 0) (a 1) y := by
    rw [crossV]
    congr 1
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [linkFac, ThmR.A2a.data, ThmR.A2a.atms, ThmR.Data.at, CPoly.eval, Mono.eval, z0, z1,
        z2, z3, z4, vcons] <;> field_simp <;> ring
  rw [key, crossF]
  simp only [vcons, z2, z3, z4]
  ring

/-- **The two-loop factor of the letters `A`, `B` of f3a and `A` of f3d** is the electron integral of
the first term of `a₂`, divided by `8`. -/
theorem crossFix_eq {d : ℝ} (hd : 0 ≤ d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin 3 → ℝ => ThmR.A2a.data.letter ThmR.A2a.term0 d (Fin.append a y))
        (orth (Fin 3)) ∧
      ∫ y in orth (Fin 3), ThmR.A2a.data.letter ThmR.A2a.term0 d (Fin.append a y) =
        ((8 * crossFix d (a 0) (a 1) : ℝ) : ℂ) := by
  have e : EqOn (fun y : Fin 3 → ℝ => ThmR.A2a.data.letter ThmR.A2a.term0 d (Fin.append a y))
      (fun y => ((8 * crossF d (a 0) (a 1) y : ℝ) : ℂ)) (orth (Fin 3)) :=
    fun y hy => letter_a2a d ha (mem_orth.1 hy)
  have i : IntegrableOn (fun y => ((8 * crossF d (a 0) (a 1) y : ℝ) : ℂ)) (orth (Fin 3)) :=
    ((integrableOn_crossF hd (ha 0) (ha 1)).const_mul 8).ofReal
  refine ⟨i.congr_fun (fun y hy => (e hy).symm) measurableSet_orth, ?_⟩
  rw [setIntegral_congr_fun measurableSet_orth e, integral_complex_ofReal, integral_const_mul,
    crossFix]

end QED.ThreeLoopE.GaussLetter
