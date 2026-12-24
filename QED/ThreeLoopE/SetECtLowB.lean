/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtLowChk
import all QED.ThreeLoopE.SetEF3hNum
import QED.ThreeLoopE.SetEThmRVan
public import QED.ThreeLoopE.SetEThmRA2Glue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The two-loop factors of f2b in the counterterm density

As `SetECtLowA`, for the factors `ctTwoB`: `ctB`, `intB` for `a₂`; `ctJB` for `j₂`, where the first
term of `J2b.data` contains the two-soft letter too, `F2bBare.softD`. The proofs do not use
`SetEF2bDens`, which cannot be imported together with `SetECtDens` (two modules declare
`f2bSplit`).
-/

public section

open QED.Algebra.IBPCert QED.DimReg.LineCont QED.DimReg.F3cJet QED.ThreeLoopE.SetEGauss MvPolynomial
open QED.ChainProof.SetEThree
open QED.ThreeLoopE.F2bBare (pad pad9 sgn)
open QED.ThreeLoopE.SetECert QED.ChainProof.SetECrossDom QED.DimReg.DilVal MeasureTheory

namespace QED.ThreeLoopE.CtLowB

open CtLow LabelNum
open F2aBare (mulN numB)

variable {α : Fin 4 → ℝ}

/-- The first Symanzik polynomial of f2b. -/
@[expose] def U4 (α : Fin 4 → ℝ) : ℝ := (α 0 + α 2) * (α 1 + α 3) + α 1 * α 3

/-- The variables `y, x, r/2, w/2, 1/2` and `d`. -/
@[expose] noncomputable def zpt (d : ℂ) (α : Fin 4 → ℝ) : Fin 10 → ℂ :=
  ![1 - α 0 * ((α 1 + α 3) / U4 α), α 3 / (α 1 + α 3), (α 1 + α 3) / U4 α / 2,
    (α 1 + α 3 : ℂ)⁻¹ / 2, 1 / 2, 0, 0, 0, 0, d]

/-- The parameters on the lines of `ctLine2b`. -/
@[expose] def par (α : Fin 4 → ℝ) : Fin 5 → ℝ := ![α 0, α 1, 1, α 2, α 3]

theorem U4_pos (h : ∀ i, 0 < α i) : 0 < U4 α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  unfold U4; positivity

theorem gU_par (α : Fin 4 → ℝ) : gU ctLine2b (extT (par α)) = U4 α := by
  simp [gU, gMat, ctLine2b, extT, par, U4, Matrix.det_fin_three, Fin.sum_univ_succ]; ring

/-- The means and half covariances in block variables. -/
theorem gPt_par (d : ℂ) (h : ∀ i, 0 < α i) (v : Fin 9) :
    gPt ctLine2b ctExt2b d (extT (par α)) v.castSucc =
    SetEF3h.hVal (zpt d α) (eVal (F2bBare.blk.getD v [])) := by
  have h1 : (α 1 + α 3 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 3)).ne'
  have h2 : (U4 α : ℂ) ≠ 0 := mod_cast (U4_pos h).ne'
  have h3 : (U4 α : ℂ) = (α 0 + α 2) * (α 1 + α 3) + α 1 * α 3 := by simp [U4]
  simp only [SetEF3h.hLit, gPt, gS, gC, gU_par, zpt]
  fin_cases v <;> simp [F2bBare.blk, Fin.prod_univ_succ, gMat, gVec, ctLine2b, ctExt2b, extT, par,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    ChainProof.SetDModel.domVar] <;> field_simp <;> (try rw [h3]) <;> ring

/-- The values of the atoms `y, x, r, w`. -/
@[expose] noncomputable def atv (d : ℂ) (α : Fin 4 → ℝ) (j : ℕ) : ℂ :=
  ((F2bBare.atm.getD j (0, 0)).2 : ℂ) * zpt d α (Fin.ofNat 10 (F2bBare.atm.getD j (0, 0)).1)

/-- Evaluation of the polynomials and the atoms of the data. -/
local macro "evs" : tactic => `(tactic| simp [atv, F2bBare.atm, zpt, ThmR.ev, ThmR.evM,
  ThmR.Data.at, ThmR.Data.p, ThmR.Y2b.data, ThmR.ext, gF, gVec, gMat,
  ctLine2b, ctExt2b, extT, par, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
  Fin.sum_univ_succ])

/-- **An integrand of `ctTwoB` is a term of data**, if the numerator passes the check and the atoms
and polynomials are those of `Y2b.data`. -/
theorem ct_eq (h : ∀ i, 0 < α i) (d : ℂ) {S : ThmR.Data} {X : ThmR.Term} {T : LinComb} {s : ℤ}
    (hc : nChk ctLine2b ctExt2b sgT [1, 1, 0, 3, 2, 0, 0, 0, 0] (ctPad2 T) F2bBare.blk F2bBare.atm s
      X.num = true) (hU : S.p X.u = ThmR.Y2b.data.p 0)
    (hE : (X.ex.map fun e => (S.p e.1, S.p e.2)) = [(ThmR.Y2b.data.p 1, ThmR.Y2b.data.p 0)])
    (hA : ∀ j < 4, (S.at j).1 = (ThmR.Y2b.data.at j).1 ∧
      S.p (S.at j).2 = ThmR.Y2b.data.p (ThmR.Y2b.data.at j).2)
    (hX : (X.num.all fun t => t.2.all fun p => Nat.blt p.1 4) = true) :
    (α 2 : ℂ) ^ 2 * α 3 * S.tval X d (ThmR.ext α) =
      s * ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 T) d (par α) := by
  have hz : zpt d α 9 = d := rfl
  have h9 : gPt ctLine2b ctExt2b d (extT (par α)) 9 = d := rfl
  have h1 := nChk_sound hc (h9.trans hz.symm) (gPt_par d h)
  have h4 (t : List ℤ) : gPow [1, 1, 0, 3, 2] t = gPow [1, 1, 0, 3, 2, 0, 0, 0, 0] t :=
    funext fun i => by rw [gPow, gPow]; fin_cases i <;> rfl
  have u0 : (U4 α : ℂ) ≠ 0 := mod_cast (U4_pos h).ne'
  have e0 : ThmR.ev (ThmR.Y2b.data.p 0) (ThmR.ext α) = U4 α := by evs; simp [U4]; ring
  have e1 : ThmR.ev (ThmR.Y2b.data.p 1) (ThmR.ext α) = gF ctLine2b ctExt2b (extT (par α)) := by
    evs; ring
  have e2 (j : ℕ) (hj : j < 4) : ThmR.ev (S.at j).1 (ThmR.ext α) /
      ThmR.ev (S.p (S.at j).2) (ThmR.ext α) = atv d α j := by
    rw [(hA j hj).1, (hA j hj).2]
    interval_cases j
    · refine (congrArg _ e0).trans ((div_eq_iff u0).2 ?_)
      evs; field_simp; simp [U4]; ring
    · evs; exact congrArg _ (add_comm _ _)
    · refine (congrArg _ e0).trans ?_
      evs; ring
    · evs; ring
  have e3 : (X.num.map fun m => ThmR.evC m.1 d * S.evA m.2 (ThmR.ext α)) =
      X.num.map fun t => ThmR.evC t.1 d * (t.2.map fun p => atv d α p.1 ^ p.2).prod :=
    List.map_congr_left fun t ht => congrArg _ (congrArg _ (List.map_congr_left fun p hp => by
      rw [e2 p.1 (Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hX t ht) p hp))]))
  have e4 : (X.ex.map fun e => ThmR.ev (S.p e.1) (ThmR.ext α) / ThmR.ev (S.p e.2) (ThmR.ext α)) =
      [(gF ctLine2b ctExt2b (extT (par α)) / U4 α : ℂ)] := by
    rw [← e0, ← e1]
    exact List.map_map.symm.trans (congrArg (List.map fun q => ThmR.ev q.1 _ / ThmR.ev q.2 _) hE)
  have e5 : (∏ i, (par α i : ℂ) ^ (([1, 1, 0, 3, 2] : List ℤ).getD i 0 - 1).toNat) =
      (α 2 : ℂ) ^ 2 * α 3 := by simp [Fin.prod_univ_succ, par]
  simp only [← h4] at h1
  rw [hz] at h1
  rw [ThmR.Data.tval, e3, hU, e0, e4, ctInt, ctNum, e5, mul_left_comm (s : ℂ), h1]
  simp only [atv, gGauss, gU_par, List.sum_singleton]
  push_cast
  ring

/-- The data of f2b with the atoms in the order `y, x, r, w`. -/
@[expose] def dataB : ThmR.Data := { ThmR.A2b.data with
  atoms := [ThmR.A2b.data.at 0, ThmR.A2b.data.at 2, ThmR.A2b.data.at 1, ThmR.A2b.data.at 3] }

/-- **The factor of `a₂`**: the unsubtracted term of `A2b.data`. The factor is `4 / Γ(3)`. -/
theorem ctB (h : ∀ i, 0 < α i) (d : ℂ) :
    8 * (d - 1) * (d - 2) * ((α 2 : ℂ) ^ 2 * α 3 *
      ThmR.A2b.data.tval (ThmR.A2b.data.tm 0) d (ThmR.ext α)) =
      2 * ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 (f2bV0pTarget ++ ctF2bV0pRem)) d
        (par α) := by
  have hX : ∀ m ∈ (ThmR.A2b.data.tm 0).num, ∀ p ∈ m.2, p.1 < 4 := by decide +kernel
  have h1 := ct_eq h d (S := dataB) (s := 2) (X := { ThmR.A2b.data.tm 0 with num := numB }) chkB
    rfl rfl (by decide +kernel) (by decide +kernel)
  have h2 := ThmR.tval_ren (S := ThmR.A2b.data) (S' := dataB) (x := ThmR.ext α) (x' := ThmR.ext α)
    (X := ThmR.A2b.data.tm 0) (X' := { ThmR.A2b.data.tm 0 with num := numB }) (d := d) (c := 1)
    mulN (fun m => m.map fun p => ([0, 2, 1, 3].getD p.1 4, p.2)) rfl
    (fun a => F2aBare.evC_mulN a d)
    (fun m hm => by
      rw [ThmR.Data.evA, List.map_map, one_mul]
      refine congrArg _ (List.map_congr_left fun p hp => ?_)
      have h3 := hX m hm p hp
      obtain ⟨j, k⟩ := p
      simp only at h3
      interval_cases j <;> rfl) rfl rfl
  rw [h2] at h1
  push_cast at h1
  linear_combination h1

/-- **The factor of `j₂` and the two-soft letter**: the first term of `J2b.data`. -/
theorem ctJB (h : ∀ i, 0 < α i) (d : ℂ) : (α 2 : ℂ) ^ 2 * α 3 *
    ThmR.J2b.data.tval (ThmR.J2b.data.terms.getD 0 ⟨0, [], []⟩) d (ThmR.ext α) =
      ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 (f2bV0tTarget ++ F2bBare.v0tCompletion)) d
        (par α) +
      ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 F2bBare.softD) d (par α) := by
  have h1 : ∀ (T T' : LinComb) (β : Fin 5 → ℝ),
      ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 T) d β +
        ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 T') d β =
      ctInt ctLine2b ctExt2b [1, 1, 0, 3, 2] (ctPad2 (T ++ T')) d β := fun T T' β => by
    simp only [ctInt, ctNum, ctPad2, List.map_append, List.sum_append, map_add, mul_add]
  rw [h1, ct_eq h d (S := ThmR.J2b.data) chkJB rfl rfl (by decide) (by decide +kernel),
    Int.cast_one, one_mul]

/-- `ctB` integrated over the electrons. -/
theorem intB (d : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    8 * (d - 1) * (d - 2) * ∫ w in orth (Fin 2), (w 0 : ℂ) ^ 2 * w 1 *
      ThmR.A2b.data.tval (ThmR.A2b.data.tm 0) d (ThmR.ext ![x, y, w 0, w 1]) =
      4 * ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem) d x y := by
  have h1 : (4 : ℂ) * ctFac [3, 2] = 2 := by simp [ctFac]; norm_num
  rw [ctTwoB, ← mul_assoc, h1, eInt, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_orth fun w hw => ?_
  have hw := mem_orth.1 hw
  have h2 : (Fin.append ![x, y, 1] w : Fin (3 + 2) → ℝ) = ![x, y, 1, w 0, w 1] := by
    funext i; fin_cases i <;> rfl
  have h3 : ∀ i, 0 < (![x, y, w 0, w 1] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;> [exact hx; exact hy; exact hw 0; exact hw 1]
  simp only [h2]
  exact ctB h3 d

end QED.ThreeLoopE.CtLowB
