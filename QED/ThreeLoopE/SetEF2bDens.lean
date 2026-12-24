/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF2bBare
public import QED.ThreeLoopE.SetEF2bSplit5
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The bare terms of the two-loop densities of f2b as densities of labels

`trm0`: the bare term of `Y2b.data` is a combination of the densities of the labels of the
certificate `f2bS0Target` and two scaleless labels, at every point. `trmJ0`: the first term of
`J2b.data` is a combination of the labels of `f2bV0tTarget`, five scaleless labels, and the two
labels of the two-soft letter.
-/

public section

open QED.Algebra.IBPCert QED.DimReg QED.DimReg.LineCont QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum MvPolynomial

namespace QED.ThreeLoopE.F2bBare

theorem gU_pad (β : Fin 5 → ℝ) : ZPoly.eval f2bU5 β = gU line (pad β) := by
  simp [gU, gMat, line, pad, Matrix.det_fin_three, Fin.sum_univ_succ, f2bU5, Sector.mono,
    Fin.prod_univ_succ]
  ring

theorem gF_pad (β : Fin 5 → ℝ) : ZPoly.eval f2bΦ5 β = gF line lineExt (pad β) := by
  simp [gF, gVec, gMat, line, lineExt, pad, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f2bΦ5,
    Sector.mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- The four parameters among the nine. -/
@[expose] def pad4 (α : Fin 4 → ℝ) : Fin 9 → ℝ := ![α 0, α 1, α 2, α 3, 0, 1, 0, 0, 0]

theorem extend_g {M : Type*} [Zero M] (f : Fin 4 → M) :
    Function.extend f2bSplit5.g f 0 = ![f 0, f 1, f 2, f 3, 0] := by
  have h (i : Fin 4) : Function.extend f2bSplit5.g f 0 (Fin.castLE (by decide) i) = f i :=
    f2bSplit5.g.injective.extend_apply f 0 i
  have h4 : Function.extend f2bSplit5.g f 0 4 = 0 := Function.extend_apply' _ _ _ (by
    rintro ⟨i, hi⟩; revert i; decide)
  funext i
  fin_cases i <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h4

/-- The first Symanzik polynomial of f2b. -/
@[expose] def U4 (α : Fin 4 → ℝ) : ℝ := (α 0 + α 2) * (α 1 + α 3) + α 1 * α 3

/-- The variables `y, x, r/2, w/2, 1/2` and `d`. -/
@[expose] noncomputable def zpt (d : ℂ) (α : Fin 4 → ℝ) : Fin 10 → ℂ :=
  ![1 - α 0 * ((α 1 + α 3) / U4 α), α 3 / (α 1 + α 3), (α 1 + α 3) / U4 α / 2,
    (α 1 + α 3 : ℂ)⁻¹ / 2, 1 / 2, 0, 0, 0, 0, d]

variable {α : Fin 4 → ℝ}

theorem gU_pad4 (α : Fin 4 → ℝ) : gU line (pad4 α) = U4 α := by
  simp [gU, gMat, line, pad4, U4, Matrix.det_fin_three, Fin.sum_univ_succ]; ring

theorem U4_pos (h : ∀ i, 0 < α i) : 0 < U4 α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  unfold U4; positivity

/-- The means and half covariances in block variables. -/
theorem gPt_pad4 (d : ℂ) (h : ∀ i, 0 < α i) (v : Fin 9) : gPt line lineExt d (pad4 α) v.castSucc =
    SetEF3h.hVal (zpt d α) (eVal (blk.getD v [])) := by
  have h1 : (α 1 + α 3 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 3)).ne'
  have h2 : (U4 α : ℂ) ≠ 0 := mod_cast (U4_pos h).ne'
  have h3 : (U4 α : ℂ) = (α 0 + α 2) * (α 1 + α 3) + α 1 * α 3 := by simp [U4]
  simp only [SetEF3h.hLit, gPt, gS, gC, gU_pad4, zpt]
  fin_cases v <;> simp [blk, Fin.prod_univ_succ, gMat, gVec, line, lineExt, pad4,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    ChainProof.SetDModel.domVar] <;> field_simp <;> (try rw [h3]) <;> ring

/-- The powers of the nine lines. -/
@[expose] def pw (ν : Fin 4 → ℤ) : List ℤ := [ν 0, ν 1, ν 2, ν 3, 0, 0, 0, 0, 0]

/-- **The density of a label**: a Gaussian factor times a polynomial in means and covariances. -/
theorem dens_eq (h : ∀ i, 0 < α i) (d : ℝ) (ν : Fin 4 → ℤ) {t : List ℤ} (ht : t.length = 5) :
    f2bSplit5.dens (toVec 5 t) ν d α =
    (∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * (gGauss line lineExt d (pad4 α) *
  aeval (gPt line lineExt d (pad4 α)) (gOpPow line lineExt (gPow (pw ν) (t ++ [0, 0, 0, 0])))) := by
  have hg : f2bSplit5.gauss d = fun β => gGauss line lineExt d (pad β) := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, ← gU_pad, ← gF_pad]; rfl
  have hp : pad (mellinZeroExtend f2bSplit5.g α) = pad4 α :=
    (congrArg pad (extend_g α)).trans (by funext i; fin_cases i <;> rfl)
  match t, ht with
  | [a, b, c, e, f], _ =>
    rw [FacetFamily.Split.Jet.dens, hg, insPow_pad (k' := gPow (pw ν) [a, b, c, e, f, 0, 0, 0, 0])
      _ (fun i => ?_) (fun i hi => ?_), hp, gInsPow_gGauss d _ _ (gU_pad4 α ▸ U4_pos h)]
    · rfl
    · rw [FacetFamily.Split.Jet.ord, FacetFamily.Split.Jet.pow, extend_g]
      fin_cases i <;> rfl
    · fin_cases i <;> first | rfl | (exfalso; revert hi; decide)

/-- The values of the atoms `y, x, r, w`. -/
@[expose] noncomputable def atv (d : ℂ) (α : Fin 4 → ℝ) (j : ℕ) : ℂ :=
  ((atm.getD j (0, 0)).2 : ℂ) * zpt d α (Fin.ofNat 10 (atm.getD j (0, 0)).1)

/-- Evaluation of the polynomials and the atoms of the data. -/
local macro "evs" : tactic => `(tactic| simp [atv, atm, zpt, ThmR.ev, ThmR.evM, ThmR.Data.at,
  ThmR.Data.p, ThmR.Y2b.data, ThmR.ext, gF, gVec, gMat, line, lineExt, pad4,
  Matrix.adjugate_fin_three, Fin.sum_univ_succ, dotProduct, Matrix.mulVec])

/-- **A bare term is a combination of densities of labels**, if its numerator passes the check and
its atoms and polynomials are those of `Y2b.data`. -/
theorem bare_eq (h : ∀ i, 0 < α i) (d : ℝ) {S : ThmR.Data} {X : ThmR.Term} {ν : Fin 4 → ℤ}
    {T : LinComb} {s : ℤ} (hc : nChk line lineExt sgn (pw ν) (pad9 T) blk atm s X.num = true)
    (hT : ∀ t ∈ T, t.1.length = 5) (hU : S.p X.u = ThmR.Y2b.data.p 0)
    (hE : (X.ex.map fun e => (S.p e.1, S.p e.2)) = [(ThmR.Y2b.data.p 1, ThmR.Y2b.data.p 0)])
    (hA : ∀ j < 4, (S.at j).1 = (ThmR.Y2b.data.at j).1 ∧
      S.p (S.at j).2 = ThmR.Y2b.data.p (ThmR.Y2b.data.at j).2)
    (hX : (X.num.all fun t => t.2.all fun p => Nat.blt p.1 4) = true) :
    (∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * S.tval X d (ThmR.ext α) =
      s * (T.map fun t => Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) *
        f2bSplit5.dens (toVec 5 t.1) ν d α).sum := by
  have hz : zpt d α 9 = d := rfl
  have h9 : gPt line lineExt d (pad4 α) 9 = d := rfl
  have h1 := nChk_sound hc (h9.trans hz.symm) (gPt_pad4 d h)
  have h2 (t : List ℤ × Poly) (ht : t ∈ T) :
      Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) * f2bSplit5.dens (toVec 5 t.1) ν d α =
      ((∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * gGauss line lineExt d (pad4 α)) *
        aeval (gPt line lineExt d (pad4 α)) (C (sgn (t.1 ++ [0, 0, 0, 0])) * gDim t.2 *
          gOpPow line lineExt (gPow (pw ν) (t.1 ++ [0, 0, 0, 0]))) := by
    have h3 : sgn (t.1 ++ [0, 0, 0, 0]) = sgn t.1 := by simp [sgn]
    rw [dens_eq h d ν (hT t ht), h3, map_mul, map_mul, aeval_gDim, h9, aeval_C,
      algebraMap_int_eq, eq_intCast]
    ring
  have u0 : (U4 α : ℂ) ≠ 0 := mod_cast (U4_pos h).ne'
  have e0 : ThmR.ev (ThmR.Y2b.data.p 0) (ThmR.ext α) = U4 α := by evs; simp [U4]; ring
  have e1 : ThmR.ev (ThmR.Y2b.data.p 1) (ThmR.ext α) = gF line lineExt (pad4 α) := by evs; ring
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
  have e3 : (X.num.map fun m => ThmR.evC m.1 (d : ℂ) * S.evA m.2 (ThmR.ext α)) =
      X.num.map fun t => ThmR.evC t.1 d * (t.2.map fun p => atv d α p.1 ^ p.2).prod :=
    List.map_congr_left fun t ht => congrArg _ (congrArg _ (List.map_congr_left fun p hp => by
      rw [e2 p.1 (Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hX t ht) p hp))]))
  have e4 : (X.ex.map fun e => ThmR.ev (S.p e.1) (ThmR.ext α) / ThmR.ev (S.p e.2) (ThmR.ext α)) =
      [(gF line lineExt (pad4 α) / U4 α : ℂ)] := by
    rw [← e0, ← e1]
    exact List.map_map.symm.trans (congrArg (List.map fun q => ThmR.ev q.1 _ / ThmR.ev q.2 _) hE)
  rw [map_list_sum, pad9, List.map_map, List.map_map, hz] at h1
  rw [ThmR.Data.tval, e3, hU, e0, e4, List.map_congr_left h2, List.sum_map_mul_left]
  refine Eq.trans ?_ ((congrArg (_ * ·) h1.symm).trans (mul_left_comm _ _ _))
  simp only [atv, gGauss, gU_pad4, List.sum_singleton]
  push_cast
  ring

/-- **The bare term of the mass function `Y2b.data`** as densities of labels. -/
theorem trm0 (h : ∀ i, 0 < α i) (d : ℝ) : Y2bFix.trm 0 d α = -2 *
    ((SetECert.f2bS0Target ++ s0Completion).map fun t => Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) *
      f2bSplit5.dens (toVec 5 t.1) ![1, 1, 2, 2] d α).sum := by
  have h1 := bare_eq h d (S := ThmR.Y2b.data) (ν := ![1, 1, 2, 2]) chk0 (by decide) rfl rfl
    (fun _ _ => ⟨rfl, rfl⟩) (by decide +kernel)
  simpa [Fin.prod_univ_succ, Y2bFix.trm] using h1

/-- **The bare term and the two-soft letter of `J2b.data`** as densities of labels. -/
theorem trmJ0 (h : ∀ i, 0 < α i) (d : ℝ) :
    (α 2 : ℂ) ^ 2 * α 3 * ThmR.J2b.data.tval (ThmR.J2b.data.terms.getD 0 ⟨0, [], []⟩) d
      (ThmR.ext α) = 2 * ((SetECert.f2bV0tTarget ++ v0tCompletion ++ softD).map fun t =>
        Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) * f2bSplit5.dens (toVec 5 t.1) ![1, 1, 3, 2] d α).sum
    := by
  have h1 := bare_eq h d (S := ThmR.J2b.data) (ν := ![1, 1, 3, 2]) chkJ0 (by decide) rfl rfl
    (by decide) (by decide +kernel)
  simp [Fin.prod_univ_succ] at h1 ⊢
  linear_combination 2 * h1

end QED.ThreeLoopE.F2bBare
