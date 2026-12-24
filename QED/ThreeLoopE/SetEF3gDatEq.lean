/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gDatM
public import QED.ThreeLoopE.SetEF3gRNum
import QED.ThreeLoopE.SetEF3gSharpLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The first term of the f3g data is the unsubtracted density

`bare_eq`: for positive parameters and every `d`, the first term of `data`, with the powers of the
parameters, is four times `fgTerm .one d`.
-/

public section

namespace QED.ThreeLoopE.SetEF3g.R

open MvPolynomial ThmR SetEGauss SetEF3g SetEF3h

namespace Bare

variable {α : Fin 7 → ℝ}

/-- The rows of the first numerator are those of the parts. -/
theorem n0_eq : n0 = (mrgT 6 ((parts.map Prod.snd).map (keys tab))).map Prod.snd ++ nS := by
  decide +kernel

/-- The value of an atom. -/
noncomputable def atV (α : Fin 7 → ℝ) (a : ℕ) : ℂ :=
  ev (data.at a).1 (ext α) / ev (data.p (data.at a).2) (ext α)

/-- The variables in the new loop momenta, by the atoms. -/
noncomputable def pt (d : ℂ) (α : Fin 7 → ℝ) : Fin 10 → ℂ :=
  ![-atV α 12, atV α 13, -atV α 14, atV α 6 / 2, -atV α 7 / 2, -atV α 8 / 2, atV α 9 / 2,
    -atV α 10 / 2, atV α 11 / 2, d]

theorem ev_U (α : Fin 7 → ℝ) : ev (data.p 0) (ext α) = (gU fgLine (fgPad α) : ℂ) := by
  have h := fgUX_one α
  rw [fgUX, fgLineX] at h
  rw [h]
  simp [Data.p, data, dP, ev, evM, ThmR.ext]
  ring

theorem ev_U' (α : Fin 7 → ℝ) : ev (data.p 2) (ext α) = (gU fgLine (fgPad α) : ℂ) := ev_U α

theorem ev_F (α : Fin 7 → ℝ) : ev (data.p 1) (ext α) = (gF fgLine fgExt (fgPad α) : ℂ) := by
  simp [Data.p, data, dP, ev, evM, ThmR.ext, gF, gVec, gMat, fgLine, fgExt, fgPad, Fin.sum_univ_succ,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct]
  ring

theorem tab_eq (d : ℂ) (α : Fin 7 → ℝ) : ∀ a t, tab.lookup a = some t →
    atV α a = t.2 * pt d α (Fin.ofNat 10 t.1) := by
  have key : ∀ q ∈ tab, atV α q.1 = q.2.2 * pt d α (Fin.ofNat 10 q.2.1) := by
    simp only [tab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change atV α 12 = ((-1 : ℤ) : ℂ) * -atV α 12; push_cast; ring
    · change atV α 13 = ((1 : ℤ) : ℂ) * atV α 13; push_cast; ring
    · change atV α 14 = ((-1 : ℤ) : ℂ) * -atV α 14; push_cast; ring
    · change atV α 6 = ((2 : ℤ) : ℂ) * (atV α 6 / 2); push_cast; ring
    · change atV α 7 = ((-2 : ℤ) : ℂ) * (-atV α 7 / 2); push_cast; ring
    · change atV α 8 = ((-2 : ℤ) : ℂ) * (-atV α 8 / 2); push_cast; ring
    · change atV α 9 = ((2 : ℤ) : ℂ) * (atV α 9 / 2); push_cast; ring
    · change atV α 10 = ((-2 : ℤ) : ℂ) * (-atV α 10 / 2); push_cast; ring
    · change atV α 11 = ((2 : ℤ) : ℂ) * (atV α 11 / 2); push_cast; ring
  intro a t hat
  obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 hat
  exact key (a, t) (by rw [e]; simp)

/-- The two differences of covariances. -/
theorem at_dif (h : ∀ i, 0 < α i) : atV α 15 = atV α 6 - atV α 7 ∧
    atV α 16 = atV α 9 - atV α 7 := by
  have hU : (gU fgLine (fgPad α) : ℂ) ≠ 0 := mod_cast (fgUX_one_pos h).ne'
  constructor <;> simp only [atV] <;>
    rw [show (data.at _).2 = 2 from rfl, show (data.at _).2 = 2 from rfl,
      show (data.at _).2 = 2 from rfl, ev_U', ← sub_div, div_left_inj' hU] <;>
    simp [Data.at, data, dA, ev, evM, ThmR.ext] <;> ring

theorem tabP_eq (d : ℂ) (h : ∀ i, 0 < α i) : ∀ a D, tabP.lookup a = some D →
    atV α a = hVal (pt d α) (eVal D) := by
  have key : ∀ q ∈ tabP, atV α q.1 = hVal (pt d α) (eVal q.2) := by
    simp only [tabP, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      eVal_cons, eVal_nil, map_add, map_mul, map_intCast, map_zero, hVal_var (show 3 < 9 by decide),
      hVal_var (show 4 < 9 by decide), hVal_var (show 6 < 9 by decide), at_dif h]
    refine ⟨?_, ?_, ?_⟩ <;> simp [pt] <;> ring
  intro a t hat
  obtain ⟨l, r, e, -⟩ := List.lookup_eq_some_iff.1 hat
  exact key (a, t) (by rw [e]; simp)

/-- The numerator of an atom. -/
noncomputable def nuV (α : Fin 7 → ℝ) (a : ℕ) : ℂ := ev (data.at a).1 (ext α)

/-- The means in the atoms. -/
theorem mean_eq (α : Fin 7 → ℝ) :
    let v := (gMat fgLine (fgPad α)).adjugate.mulVec (gVec fgLine fgExt (fgPad α))
    (v 0 : ℂ) = -nuV α 12 ∧ (v 1 : ℂ) = nuV α 13 ∧
      (v 2 : ℂ) = gU fgLine (fgPad α) + nuV α 12 - nuV α 13 - nuV α 14 := by
  rw [← ev_U]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [nuV, Data.at, Data.p, data, dA, dP, ev, evM, ThmR.ext, gVec, gMat, fgLine, fgExt, fgPad,
      Fin.sum_univ_succ, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct] <;> ring

/-- The covariances in the atoms. -/
theorem cov_eq (α : Fin 7 → ℝ) : let c := (gMat fgLine (fgPad α)).adjugate
    (c 0 0 : ℂ) = nuV α 6 ∧ (c 0 1 : ℂ) = -nuV α 7 ∧
      (c 0 2 : ℂ) = -(nuV α 8 + nuV α 6 - nuV α 7) ∧ (c 1 1 : ℂ) = nuV α 9 ∧
      (c 1 2 : ℂ) = -(nuV α 10 + nuV α 9 - nuV α 7) ∧
      (c 2 2 : ℂ) = nuV α 11 + nuV α 6 + nuV α 9 - 2 * nuV α 7 + 2 * nuV α 8 + 2 * nuV α 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [nuV, Data.at, data, dA, ev, evM, ThmR.ext, gMat, fgLine, fgPad,
      Fin.sum_univ_succ, Matrix.adjugate_fin_three] <;> ring

/-- The old means and covariances in the new variables. -/
theorem sub_poly : (∀ v, gShS shi (gPhi bas (X v)) = (![X 0, X 1, 1 - X 0 - X 1 + X 2, X 3, X 4,
    X 5 - X 3 - X 4, X 6, X 7 - X 4 - X 6,
    X 3 + X 6 + X 8 + 2 * X 4 - 2 * X 5 - 2 * X 7, X 9] :
      Fin 10 → MvPolynomial (Fin 10) ℤ) v) := by
  simp only [gPhi, aeval_X]
  rw [gTen_forall (p := fun v P => gShS shi P = _)]
  simp only [gShS_gSv, gShS_gCv, gShS_d]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    simp [gSv, gCv, gShV, gVarS, gVarC, bas, shi, Fin.sum_univ_succ] <;> ring

/-- The old variables in the atoms. -/
theorem sub_eq (d : ℂ) (α : Fin 7 → ℝ) (v : Fin 10) :
    aeval (pt d α) (gShS shi (gPhi bas (X v))) = (![-atV α 12, atV α 13,
      1 + atV α 12 - atV α 13 - atV α 14, atV α 6 / 2, -atV α 7 / 2,
      -(atV α 8 + atV α 6 - atV α 7) / 2, atV α 9 / 2, -(atV α 10 + atV α 9 - atV α 7) / 2,
      (atV α 11 + atV α 6 + atV α 9 - 2 * atV α 7 + 2 * atV α 8 + 2 * atV α 10) / 2, d] :
      Fin 10 → ℂ) v := by
  rw [sub_poly, pt]
  generalize atV α 6 = a6, atV α 7 = a7, atV α 8 = a8, atV α 9 = a9, atV α 10 = a10,
    atV α 11 = a11, atV α 12 = a12, atV α 13 = a13, atV α 14 = a14
  fin_cases v <;> simp <;> ring

/-- The point of the density in the new loop momenta. -/
theorem pt_eq (d : ℂ) (h : ∀ i, 0 < α i) (v : Fin 10) : gPt fgLine fgExt d (fgPad α) v =
    aeval (pt d α) (gShS shi (gPhi bas (X v))) := by
  have hU : (gU fgLine (fgPad α) : ℂ) ≠ 0 := mod_cast (fgUX_one_pos h).ne'
  have hd : ∀ a, (data.at a).2 = 2 → atV α a = nuV α a / (gU fgLine (fgPad α) : ℂ) :=
    fun a ha => by rw [atV, ha, ev_U', nuV]
  obtain ⟨m0, m1, m2⟩ := mean_eq α
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cov_eq α
  rw [sub_eq, hd 6 rfl, hd 7 rfl, hd 8 rfl, hd 9 rfl, hd 10 rfl, hd 11 rfl, hd 12 rfl, hd 13 rfl,
    hd 14 rfl]
  revert v
  simp only [Fin.forall_fin_succ, gPt, gS, gC, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, m0, m1, m2, c0, c1, c2, c3, c4, c5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, fun i => i.elim0⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> field_simp

end Bare

open Bare in
/-- **The first term of the f3g data is four times the unsubtracted density**, for every
dimension. -/
theorem bare_eq {α : Fin 7 → ℝ} (d : ℂ) (h : ∀ i, 0 < α i) :
    (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) * data.tval (data.tm 0) d (ext α) =
      4 * fgTerm .one d α := by
  have h1 := lit_soundP (x := pt d α) (A := atV α) (z := 4) (vs := evs) (sg := fgLiftSign)
    (ν := fgNuL) (T := fgLabels) (R := intg) (Rs := partsO ++ [(lastI, lastN ++ nS)])
    (eDensS_getD fgLine fgExt bas shi) rfl deg (fun j hj => by
      interval_cases j
      exacts [e_0, e_1, e_2, e_3, e_4, e_5]) (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · exact mOK_sound (tab_eq d α) (m_all p hp)
      · rw [List.mem_singleton.1 hp]; exact mOKP_sound (tab_eq d α) (tabP_eq d h) m_last)
  have h9 : pt d α 9 = d := rfl
  rw [← gShE_gScal, ← aeval_gE_shift (pt_eq d h), gE_gScal, h9] at h1
  have h6 : lVal (atV α) d n0 = 4 * aeval (gPt fgLine fgExt d (fgPad α)) fgNum := by
    rw [n0_eq, lVal_append, lVal_mrgT]
    refine Eq.trans ?_ h1.symm
    simp [parts, lVal_append, add_assoc, Function.comp_def]
  have h2 : data.tval (data.tm 0) d (ext α) = lVal (atV α) d n0 *
      ev (data.p 0) (ext α) ^ (-d / 2) *
        Complex.exp (-(ev (data.p 1) (ext α) / ev (data.p 2) (ext α) + 0)) := rfl
  have h3 : (∏ i : Fin 7, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) =
      ∏ i, (α i : ℂ) ^ (fgNu i - 1) := by
    simp [data, fgNu, Fin.prod_univ_succ]
  have h4 : fgEX .one α = gF fgLine fgExt (fgPad α) / gU fgLine (fgPad α) := by
    simp [fgEX, fgDamp, fgUX, fgLineX, fgExtX]
  have h5 : fgNumX .one d α = (Real.exp (-fgEX .one α) : ℂ) *
    aeval (gPt fgLine fgExt d (fgPad α)) fgNum := rfl
  rw [h2, h6, h3, fgTerm, h5, h4, ev_U, ev_U', ev_F, fgUX, fgLineX]
  push_cast
  ring_nf

end QED.ThreeLoopE.SetEF3g.R
