/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The rows of the final system as data

* `sysRows`: the `51` rows of `pathRows` for the final system, computed from the lists of `FinalA`.
  `rhs_sysRows` and `den_sysRows` compare them with `pathRows`.
* `freeRow i`: the row `i` without the factors `T - 4` of the denominator; their number is
  `poleAt i`.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)

namespace QED.FourLoop.SetThree.Num.Final

/-- The row `i` of the matrix with the exponents `e` of the denominator. -/
def rowOf (i : ℕ) (e : List ℕ) : RowD :=
  ⟨[(ak.getD i 0 : ℤ)] :: SysData.one (((am.getD i []).map List.length).foldr max 0 - 1 -
    deg (facRow fac e)) :: facRow fac e, rowEnt (am.getD i []) 50⟩

/-- The entries of the row of the integral. -/
def lastEnt : List (ℕ × List ℤ) := [(0, [-8, -2, 1]), (50, [0, -6])]

/-- **The rows of the final system**: the `50` functions and the integral. -/
def sysRows : List RowD := (List.range 50).map (fun i => rowOf i (ae.getD i [])) ++
  [⟨[[3], [0, 1], [0, 1], [-4, 1]], lastEnt⟩]

/-- The row `i` without the factors `T - 4`. -/
def freeRow (i : ℕ) : RowD :=
  if i = 50 then ⟨[[3], [0, 1], [0, 1]], lastEnt⟩ else rowOf i ((ae.getD i []).set 3 0)

/-- The order of the pole of the row `i` at `T = 4`. -/
def poleAt (i : ℕ) : ℕ := if i = 50 then 1 else expo i 3

theorem sysRows_lt {i : ℕ} (hi : i < 50) :
    sysRows.getD i ⟨[], []⟩ = rowOf i (ae.getD i []) := by
  rw [sysRows, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem sysRows_last : sysRows.getD 50 ⟨[], []⟩ =
    ⟨[[3], [0, 1], [0, 1], [-4, 1]], lastEnt⟩ := by
  simp [sysRows]

theorem pev_rowOf (i : ℕ) (e : List ℕ) (T : ℂ) :
    pev (rowOf i e).den T = ak.getD i 0 * pev (facRow fac e) T := by
  rw [rowOf, pev_cons, pev_cons, SysData.cev_one, one_mul, cev_cons]; simp [cev]

theorem rhs_rowOf (i : ℕ) (e : List ℕ) (Z : ℕ → ℂ) (T : ℂ) : (rowOf i e).rhs Z T =
    ∑ j ∈ Finset.range 50, cev (entry i j) T / (ak.getD i 0 * pev (facRow fac e) T) * Z j := by
  rw [Finset.sum_range (fun j => cev (entry i j) T / _ * Z j), ← pev_rowOf]
  exact SysData.sum_rowEnt _ _ _ _ _

theorem eq_fifty {i : ℕ} (hi : i < 51) (h : ¬i < 50) : i = 50 := by omega

theorem pathRows_fifty {S : SysData} (h : IsFinal S) : S.pathRows.getD 50 ⟨[], []⟩ =
    ⟨[[3], [0, 1], [0, 1], [-4, 1]], lastEnt⟩ := by
  have h1 := S.pathRows_last
  rw [h.n] at h1
  rw [h1, SysData.rowK, h.i₀, h.n, lastEnt]

/-- The rows have the right sides of `pathRows`. -/
theorem rhs_sysRows {S : SysData} (h : IsFinal S) {i : ℕ} (hi : i < 51) (Z : ℕ → ℂ) (T : ℂ) :
    (S.pathRows.getD i ⟨[], []⟩).rhs Z T = (sysRows.getD i ⟨[], []⟩).rhs Z T := by
  by_cases h1 : i < 50
  · rw [rhs_row h h1, sysRows_lt h1, rhs_rowOf]
  · rw [eq_fifty hi h1, pathRows_fifty h, sysRows_last]

/-- The rows have the denominators of `pathRows`. -/
theorem den_sysRows {S : SysData} (h : IsFinal S) {i : ℕ} (hi : i < 51) (T : ℂ) :
    pev (S.pathRows.getD i ⟨[], []⟩).den T = pev (sysRows.getD i ⟨[], []⟩).den T := by
  by_cases h1 : i < 50
  · rw [S.pathRows_lt (by rw [h.n]; exact h1), SysData.pev_rowA, h.F, h.ak, h.ae, sysRows_lt h1,
      pev_rowOf]
  · rw [eq_fifty hi h1, pathRows_fifty h, sysRows_last]

theorem pev_set (e : List ℕ) (T : ℂ) :
    pev (facRow fac e) T = (T - 4) ^ e.getD 3 0 * pev (facRow fac (e.set 3 0)) T := by
  rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, e⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · simp
  · rw [pev_fac, pev_fac]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, List.set_cons_succ,
      List.set_cons_zero, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pt]
    push_cast; ring

/-- The denominators of the rows without the factors `T - 4`. -/
theorem den_free {i : ℕ} (hi : i < 51) (T : ℂ) : pev (sysRows.getD i ⟨[], []⟩).den T =
    (T - 4) ^ poleAt i * pev (freeRow i).den T := by
  by_cases h1 : i < 50
  · rw [sysRows_lt h1, pev_rowOf, pev_set, freeRow, ite_eq_right h1.ne, pev_rowOf, poleAt,
      ite_eq_right h1.ne, expo]
    ring
  · rw [eq_fifty hi h1, sysRows_last]
    simp only [freeRow, poleAt, ite_eq_left, pev, cev, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.foldr_cons, List.foldr_nil]
    push_cast; ring

/-- The right sides of the rows without the factors `T - 4`. -/
theorem rhs_free {i : ℕ} (hi : i < 51) (Z : ℕ → ℂ) (T : ℂ) :
    (sysRows.getD i ⟨[], []⟩).rhs Z T = ((T - 4) ^ poleAt i)⁻¹ * (freeRow i).rhs Z T := by
  have h2 : (sysRows.getD i ⟨[], []⟩).ent = (freeRow i).ent := by
    by_cases h1 : i < 50
    · rw [sysRows_lt h1, freeRow, ite_eq_right h1.ne]; rfl
    · rw [eq_fifty hi h1, sysRows_last]; rfl
  rw [RowD.rhs, RowD.rhs, h2, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [den_free hi, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end QED.FourLoop.SetThree.Num.Final
end
