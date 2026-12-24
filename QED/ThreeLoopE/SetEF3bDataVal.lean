/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bRNum
public import QED.ThreeLoopE.SetEGaussShiftRun
import all QED.ThreeLoopE.SetEF3bSharpDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The unsubtracted density of f3b: the values of the data of Theorem R

The first term of `SetEF3b.R.data` uses the polynomials `0` (`U`) and `1` (`F`) and the atoms
`0, …, 8`. These are the means and covariances of the loop momenta `k₁, k₂, p - k₂ - k₃`
(`at_val`). `bare_of_num` reduces the identity with `bTerm .one false` to one identity for the
numerator.
-/

public section

namespace QED.ThreeLoopE.SetEF3b.R

open MvPolynomial SetEGauss ThmR SetEF3b

/-- The polynomial `U`. -/
@[expose] def pU : ThmR.Poly := [
  ([0, 0, 0, 0, 1, 1, 1], 1), ([0, 0, 0, 1, 0, 1, 1], 1), ([0, 0, 0, 1, 1, 0, 1], 1),
  ([0, 0, 1, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 1, 1, 0], 1), ([0, 0, 1, 1, 0, 0, 1], 1),
  ([0, 0, 1, 1, 0, 1, 0], 1), ([0, 0, 1, 1, 1, 0, 0], 1), ([0, 1, 0, 0, 1, 0, 1], 1),
  ([0, 1, 0, 1, 0, 0, 1], 1), ([0, 1, 1, 0, 1, 0, 0], 1), ([0, 1, 1, 1, 0, 0, 0], 1),
  ([1, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 1], 1),
  ([1, 0, 1, 0, 0, 1, 0], 1), ([1, 0, 1, 0, 1, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 1], 1),
  ([1, 1, 1, 0, 0, 0, 0], 1)]

/-- The polynomial `F`. -/
@[expose] def pF : ThmR.Poly := [
  ([0, 0, 0, 0, 1, 1, 2], 1), ([0, 0, 0, 0, 1, 2, 1], 1), ([0, 0, 0, 0, 2, 1, 1], 1),
  ([0, 0, 0, 1, 0, 1, 2], 1), ([0, 0, 0, 1, 0, 2, 1], 1), ([0, 0, 0, 1, 1, 0, 2], 1),
  ([0, 0, 0, 1, 1, 1, 1], 2), ([0, 0, 0, 1, 2, 0, 1], 1), ([0, 0, 0, 2, 0, 1, 1], 1),
  ([0, 0, 0, 2, 1, 0, 1], 1), ([0, 0, 1, 0, 1, 0, 2], 1), ([0, 0, 1, 0, 1, 1, 1], 2),
  ([0, 0, 1, 0, 1, 2, 0], 1), ([0, 0, 1, 0, 2, 0, 1], 1), ([0, 0, 1, 0, 2, 1, 0], 1),
  ([0, 0, 1, 1, 0, 0, 2], 1), ([0, 0, 1, 1, 0, 1, 1], 2), ([0, 0, 1, 1, 0, 2, 0], 1),
  ([0, 0, 1, 1, 1, 0, 1], 2), ([0, 0, 1, 1, 1, 1, 0], 2), ([0, 0, 1, 1, 2, 0, 0], 1),
  ([0, 0, 1, 2, 0, 0, 1], 1), ([0, 0, 1, 2, 0, 1, 0], 1), ([0, 0, 1, 2, 1, 0, 0], 1),
  ([0, 1, 0, 0, 1, 0, 2], 1), ([0, 1, 0, 0, 2, 0, 1], 1), ([0, 1, 0, 1, 0, 0, 2], 1),
  ([0, 1, 0, 1, 1, 0, 1], 2), ([0, 1, 0, 2, 0, 0, 1], 1), ([0, 1, 1, 0, 2, 0, 0], 1),
  ([0, 1, 1, 1, 1, 0, 0], 2), ([0, 1, 1, 2, 0, 0, 0], 1), ([1, 0, 0, 0, 0, 1, 2], 1),
  ([1, 0, 0, 0, 0, 2, 1], 1), ([1, 0, 0, 0, 1, 0, 2], 1), ([1, 0, 0, 0, 1, 1, 1], 2),
  ([1, 0, 0, 0, 2, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 2], 1), ([1, 0, 1, 0, 0, 1, 1], 2),
  ([1, 0, 1, 0, 0, 2, 0], 1), ([1, 0, 1, 0, 1, 0, 1], 2), ([1, 0, 1, 0, 1, 1, 0], 2),
  ([1, 0, 1, 0, 2, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 2], 1)]

/-- The numerators of the atoms `0, …, 8`; the denominator is `U`. -/
@[expose] def pA : List ThmR.Poly := [
  [
    ([0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 0, 0, 1], 1),
    ([0, 0, 1, 0, 0, 1, 0], 1), ([0, 0, 1, 0, 1, 0, 0], 1), ([0, 1, 0, 0, 0, 0, 1], 1),
    ([0, 1, 1, 0, 0, 0, 0], 1)],
  [
    ([0, 0, 0, 0, 1, 0, 1], 1), ([0, 0, 1, 0, 1, 0, 0], 1)],
  [
    ([0, 0, 1, 0, 1, 0, 0], 1)],
  [
    ([0, 0, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1], 1), ([0, 0, 1, 0, 1, 0, 0], 1),
    ([0, 0, 1, 1, 0, 0, 0], 1), ([1, 0, 0, 0, 0, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 0], 1)],
  [
    ([0, 0, 1, 0, 1, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 0], 1), ([1, 0, 1, 0, 0, 0, 0], 1)],
  [
    ([0, 0, 0, 0, 1, 1, 0], 1), ([0, 0, 0, 1, 0, 1, 0], 1), ([0, 0, 0, 1, 1, 0, 0], 1),
    ([0, 0, 1, 0, 1, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 0], 1), ([0, 1, 0, 0, 1, 0, 0], 1),
    ([0, 1, 0, 1, 0, 0, 0], 1), ([1, 0, 0, 0, 0, 1, 0], 1), ([1, 0, 0, 0, 1, 0, 0], 1),
    ([1, 0, 1, 0, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 0], 1)],
  [
    ([0, 0, 0, 1, 0, 1, 1], 1), ([0, 0, 0, 1, 1, 0, 1], 1), ([0, 0, 1, 1, 0, 0, 1], 1),
    ([0, 0, 1, 1, 0, 1, 0], 1), ([0, 0, 1, 1, 1, 0, 0], 1), ([0, 1, 0, 0, 1, 0, 1], 1),
    ([0, 1, 0, 1, 0, 0, 1], 1), ([0, 1, 1, 0, 1, 0, 0], 1), ([0, 1, 1, 1, 0, 0, 0], 1)],
  [
    ([0, 0, 0, 0, 1, 1, 1], 1), ([0, 0, 0, 1, 0, 1, 1], 1), ([0, 0, 1, 0, 1, 0, 1], 1),
    ([0, 0, 1, 0, 1, 1, 0], 1), ([0, 0, 1, 1, 0, 0, 1], 1), ([0, 0, 1, 1, 0, 1, 0], 1),
    ([1, 0, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 0, 1, 0, 1], 1), ([1, 0, 1, 0, 0, 0, 1], 1),
    ([1, 0, 1, 0, 0, 1, 0], 1), ([1, 0, 1, 0, 1, 0, 0], 1)],
  [
    ([0, 0, 1, 1, 1, 0, 0], 1), ([0, 1, 1, 0, 1, 0, 0], 1), ([0, 1, 1, 1, 0, 0, 0], 1),
    ([1, 1, 1, 0, 0, 0, 0], 1)]]

theorem geoU : data.p 0 = pU := by decide +kernel
theorem geoF : data.p 1 = pF := by decide +kernel
theorem geoA : (List.range 9).map data.at = pA.map fun p => (p, 0) := by decide +kernel

variable {α : Fin 7 → ℝ}

theorem ev_pU (α : Fin 7 → ℝ) : ev pU (ext α) = (gU bLine (bPad α) : ℝ) := by
  simp only [gU, mat_eq, Matrix.det_fin_three]
  simp [pU, ev, evM, ThmR.ext]; ring

theorem ev_pF (α : Fin 7 → ℝ) : ev pF (ext α) = (gF bLine bExt (bPad α) : ℝ) := by
  simp only [gF, mat_eq, vec_eq, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp [pF, ev, evM, ThmR.ext]; ring

/-- The means and half covariances of `k₁, k₂, p - k₂ - k₃` from those of `k₁, k₂, k₃`. -/
@[expose] def zS (x : Fin 10 → ℂ) : Fin 10 → ℂ :=
  ![x 0, x 1, 1 - x 1 - x 2, x 3, x 4, -(x 4 + x 5), x 6, -(x 6 + x 7), x 6 + 2 * x 7 + x 8, x 9]

/-- The point of the loop momenta `k₁, k₂, p - k₂ - k₃`. -/
@[expose] noncomputable def zD (d : ℂ) (α : Fin 7 → ℝ) : Fin 10 → ℂ :=
  zS (gPt bLine bExt d (bPad α))

/-- The new loop momenta: `k₃ = -k₂ - k'₃ + p`. -/
@[expose] def bA : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, -1, -1]]

/-- The shift by the external momentum. -/
@[expose] def bw : Fin 3 → ℤ := ![0, 0, -1]

theorem zS_shift (x : Fin 10 → ℂ) (v : Fin 10) :
    x v = aeval (zS x) (gShS bw (gPhi bA (X v))) := by
  rw [gPhi_X]
  revert v
  refine (gTen_forall (p := fun v y => x v = aeval (zS x) (gShS bw y))).2 ?_
  simp only [gShS_gSv, gShS_gCv, gShS_d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gSv, gCv, gVarS, gVarC, gShV, bA, bw, zS, Fin.sum_univ_three] <;> ring

/-- The variable and the factor of the atoms `0, …, 8`. -/
@[expose] def bTab : List (Fin 10 × ℤ) :=
  [(3, 2), (4, -2), (5, 2), (6, 2), (7, -2), (8, 2), (0, 1), (1, 1), (2, 1)]

theorem at_val (h : ∀ i, 0 < α i) (d : ℂ) {a : ℕ} (ha : a < 9) :
    ev (data.at a).1 (ext α) / ev (data.p (data.at a).2) (ext α) =
      (bTab.getD a 0).2 * zD d α (bTab.getD a 0).1 := by
  have h0 : data.at a = (pA.getD a [], 0) := by
    have := congrArg (·.getD a ([], 0)) geoA
    simpa [List.getD, ha, show a < pA.length from ha] using this
  have hU : (gU bLine (bPad α) : ℂ) ≠ 0 := mod_cast (gU_bLine_pos h).ne'
  rw [h0, geoU, ev_pU, div_eq_iff hU]
  interval_cases a <;>
    simp only [zD, zS, gPt, gS, gC, bTab, List.getD_cons_zero, List.getD_cons_succ,
      Matrix.cons_val] <;>
    push_cast <;> field_simp <;>
    simp only [gU, mat_eq, vec_eq, Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;>
    simp [pA, ev, evM, ThmR.ext] <;> ring

/-- **The unsubtracted term, from the identity of the numerators.** -/
theorem bare_of_num (d : ℂ) (h : ∀ i, 0 < α i)
    (hn : (n0.map fun m => evC m.1 d * data.evA m.2 (ext α)).sum =
      4 * aeval (zD d α) (gE (gShE bw (gPhi bA (gScal bLine bExt bLiftSign (gPow bNuL)
        bLabels))))) :
    (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) * data.tval (data.tm 0) d (ext α) =
      4 * bTerm .one false d α := by
  have e1 : (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) = bPre α := by
    simp [data, bPre, bNu, Fin.prod_univ_succ]
  have e2 : data.tm 0 = ⟨0, [(1, 0)], n0⟩ := rfl
  have e3 : gE (gScal bLine bExt bLiftSign (gPow bNuL) bLabels) = bNum := gE_gScal _ _ _ _ _
  rw [zD, ← aeval_gE_shift (zS_shift _), e3] at hn
  rw [e1, e2, Data.tval, hn, bTerm_one d h, bBare, bLiftNum_eq d h, gGauss]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, geoU, geoF,
    ev_pU, ev_pF]
  push_cast
  ring

end QED.ThreeLoopE.SetEF3b.R
