/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatM
import QED.ThreeLoopE.SetEF3iSharpLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The first term of the f3i data is the unsubtracted density

`bare_eq`: for positive parameters and every `d`, the first term of `data`, with the powers of the
parameters, is twice `iTerm .one false d`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i.R

open MvPolynomial ThmR SetEGauss SetEF3i

variable {α : Fin 7 → ℝ}

/-- The value of an atom. -/
noncomputable def atV (α : Fin 7 → ℝ) (a : ℕ) : ℂ :=
  ev (data.at a).1 (ext α) / ev (data.p (data.at a).2) (ext α)

theorem ev_U (α : Fin 7 → ℝ) : ev (data.p 0) (ext α) = (gU iLine (iPad α) : ℂ) := by
  have h := iUX_one α
  rw [iUX, iLineX] at h
  rw [h]
  simp [Data.p, data, dP, ev, evM, ext]
  ring

theorem ev_F (α : Fin 7 → ℝ) : ev (data.p 1) (ext α) = (gF iLine iExt (iPad α) : ℂ) := by
  simp [Data.p, data, dP, ev, evM, ext, gF, gVec, gMat, iLine, iExt, iPad, Fin.sum_univ_succ,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct]
  ring

/-- The atoms of the first term. -/
theorem atV_eq (d : ℂ) (h : ∀ i, 0 < α i) : ∀ a t, tab.lookup a = some t →
    atV α a = t.2 * gPt iLine iExt d (iPad α) (Fin.ofNat 10 t.1) := by
  have hU : (gU iLine (iPad α) : ℂ) ≠ 0 := mod_cast (iUX_one_pos h).ne'
  have key : ∀ q ∈ tab, atV α q.1 = q.2.2 * gPt iLine iExt d (iPad α) (Fin.ofNat 10 q.2.1) := by
    simp only [tab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [atV] <;>
      rw [show (data.at _).2 = 0 from rfl, ev_U, div_eq_iff hU] <;>
      simp [gPt, gS, gC] <;> field_simp <;>
      simp [Data.at, data, dA, ev, evM, ext, gVec, gMat, iLine, iExt, iPad, Fin.sum_univ_succ,
        Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct] <;> ring
  intro a t hat
  obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 hat
  exact key (a, t) (by rw [e]; simp)

/-- **The first term of the f3i data is twice the unsubtracted density**, for every dimension. -/
theorem bare_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) * data.tval (data.tm 0) d (ext α) =
      2 * iTerm .one false d α := by
  obtain ⟨hP, hN⟩ := gE_gScalP (sg := iLiftSign) (ν := iNuL) (T := iLabels) iLine iExt
  have h1 := lit_sound (x := gPt iLine iExt d (iPad α)) hP (atV_eq d h) (R := intg) (n := n0)
    (Rs := parts) rfl rfl deg (vs := vs) (fun j hj => by
      interval_cases j
      exacts [e_0, e_1, e_2, e_3, e_4, e_5]) m_all
  rw [hN] at h1
  have h2 : data.tval (data.tm 0) d (ext α) = lVal (atV α) d n0 *
      ev (data.p 0) (ext α) ^ (-d / 2) *
        Complex.exp (-(ev (data.p 1) (ext α) / ev (data.p 0) (ext α) + 0)) := rfl
  have h3 : (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) =
      ∏ i, (α i : ℂ) ^ (iNu i - 1) := by
    simp [data, iNu, Fin.prod_univ_succ]
  have h4 : iEX .one false α = gF iLine iExt (iPad α) / gU iLine (iPad α) := by
    simp [iEX, iDamp, iUX, iLineX, iExtE]
  have h5 : iNumer .one false d α = aeval (gPt iLine iExt d (iPad α)) (lNum iLine iExt iLiftSign
    iNuL iLabels) := rfl
  rw [h2, show lVal (atV α) d n0 = _ from h1.symm, h3, iTerm, h4, h5, ev_U, ev_F, iUX, iLineX]
  push_cast
  ring_nf

end QED.ThreeLoopE.SetEF3i.R
