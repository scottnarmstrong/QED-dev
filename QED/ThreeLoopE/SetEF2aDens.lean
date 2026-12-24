/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtFacets
public import QED.ThreeLoopE.SetEF2aBare
import QED.ThreeLoopE.SetEThmRVan
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The unsubtracted terms of the two-loop densities as densities of labels

For the data of Theorem R, at every point with positive parameters and every real `d`:

* `bareY`: slope of the self-energy, f2a, is `-2` times the table `f2aS0Target`;
* `bareJ`: form factor, f2a, is `2` times the table `f2aV0tTarget`; `softJ`: its two-soft letter;
* `bareA`: the density of `a₂` of f2a is `4 / (8 (d - 1) (d - 2))` times the table `f2aV0pTarget`.

Every table is completed by scaleless labels. `f2aJet.dens` is the density of a label in the family
whose values `f2aVal` enter the counterterm.
-/

public section

open QED.Algebra.IBPCert QED.DimReg QED.DimReg.LineCont QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.LabelNum MvPolynomial
open QED.ThreeLoopE.F2bBare (pad pad9 sgn insPow_pad)

namespace QED.ThreeLoopE.F2aBare

theorem gU_pad (β : Fin 5 → ℝ) : ZPoly.eval f2aJet.U β = gU line (pad β) := by
  simp [gU, gMat, line, pad, Matrix.det_fin_three, Fin.sum_univ_succ, f2aJet, ZPoly.ofN, f2aU,
    Sector.mono, Fin.prod_univ_succ]
  ring

theorem gF_pad (β : Fin 5 → ℝ) : ZPoly.eval f2aJet.Φ β = gF line lineExt (pad β) := by
  simp [gF, gVec, gMat, line, lineExt, pad, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f2aJet,
    ZPoly.ofN, f2aΦ, Sector.mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- The first Symanzik polynomial of f2a. -/
@[expose] def U5 (α : Fin 5 → ℝ) : ℝ :=
  (α 0 + α 2) * (α 1 + α 3 + α 4) + α 3 * (α 1 + α 4)

/-- The variables `y₀, y₁, r₀₀/2, -r₀₁/2, r₁₁/2, 1/2` and `d`. -/
@[expose] noncomputable def zpt (d : ℂ) (α : Fin 5 → ℝ) : Fin 10 → ℂ :=
  ![(α 2 * (α 1 + α 3 + α 4) + α 1 * α 3) / U5 α, (α 4 * (α 0 + α 2 + α 3) + α 0 * α 3) / U5 α,
    (α 1 + α 3 + α 4) / U5 α / 2, α 3 / U5 α / 2, (α 0 + α 2 + α 3) / U5 α / 2, 1 / 2, 0, 0, 0, d]

variable {α : Fin 5 → ℝ}

theorem gU_pad5 (α : Fin 5 → ℝ) : gU line (pad α) = U5 α := by
  simp [gU, gMat, line, pad, U5, Matrix.det_fin_three, Fin.sum_univ_succ]; ring

theorem U5_pos (h : ∀ i, 0 < α i) : 0 < U5 α := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  unfold U5; positivity

/-- The means and half covariances in block variables. -/
theorem gPt_pad5 (d : ℂ) (h : ∀ i, 0 < α i) (v : Fin 9) : gPt line lineExt d (pad α) v.castSucc =
    SetEF3h.hVal (zpt d α) (eVal (blk.getD v [])) := by
  have h2 : (U5 α : ℂ) ≠ 0 := mod_cast (U5_pos h).ne'
  simp only [SetEF3h.hLit, gPt, gS, gC, gU_pad5, zpt]
  fin_cases v <;> simp [blk, Fin.prod_univ_succ, gMat, gVec, line, lineExt, pad,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    ChainProof.SetDModel.domVar] <;> field_simp <;> (try simp [U5]) <;> ring

/-- The powers of the nine lines. -/
@[expose] def pw (ν : Fin 5 → ℤ) : List ℤ := [ν 0, ν 1, ν 2, ν 3, ν 4, 0, 0, 0, 0]

theorem extend_refl {M : Type*} [Zero M] (f : Fin 5 → M) :
    Function.extend f2aJet.g f 0 = f := funext fun i => f2aJet.g.injective.extend_apply f 0 i

/-- **The density of a label**: a Gaussian factor times a polynomial in means and covariances. -/
theorem dens_eq (h : ∀ i, 0 < α i) (d : ℝ) (ν : Fin 5 → ℤ) {t : List ℤ} (ht : t.length = 5) :
    f2aJet.dens (toVec 5 t) ν d α =
    (∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * (gGauss line lineExt d (pad α) *
  aeval (gPt line lineExt d (pad α)) (gOpPow line lineExt (gPow (pw ν) (t ++ [0, 0, 0, 0])))) := by
  have hg : f2aJet.gauss d = fun β => gGauss line lineExt d (pad β) := funext fun β => by
    rw [FacetFamily.Split.Jet.gauss, gGauss, ← gU_pad, ← gF_pad]
  have hp : mellinZeroExtend f2aJet.g α = α := extend_refl α
  match t, ht with
  | [a, b, c, e, f], _ =>
    rw [FacetFamily.Split.Jet.dens, hg, insPow_pad (k' := gPow (pw ν) [a, b, c, e, f, 0, 0, 0, 0])
      _ (fun i => ?_) (fun i hi => ?_), hp, gInsPow_gGauss d _ _ (gU_pad5 α ▸ U5_pos h)]
    · rfl
    · rw [FacetFamily.Split.Jet.ord, FacetFamily.Split.Jet.pow, extend_refl]
      fin_cases i <;> rfl
    · fin_cases i <;> first | rfl | (exfalso; revert hi; decide)

/-- The values of the atoms `y₀, y₁, r₀₀, -r₀₁, r₁₁`. -/
@[expose] noncomputable def atv (d : ℂ) (α : Fin 5 → ℝ) (j : ℕ) : ℂ :=
  ((atm.getD j (0, 0)).2 : ℂ) * zpt d α (Fin.ofNat 10 (atm.getD j (0, 0)).1)

/-- Evaluation of the polynomials and the atoms of the data. -/
local macro "evs" : tactic => `(tactic| simp [ThmR.ev, ThmR.evM, ThmR.Data.at, ThmR.Data.p,
  ThmR.Y2a.data, ThmR.Y2a.polys, ThmR.Y2a.atms, ThmR.ext])

/-- **An unsubtracted term is a combination of densities of labels**, if its numerator passes the
check and its atoms and polynomials are those of `Y2a.data`; the atom `j` is there the atom
`q j`. -/
theorem bare_eq (h : ∀ i, 0 < α i) (d : ℝ) {S : ThmR.Data} {X : ThmR.Term} {ν : Fin 5 → ℤ}
    {T : LinComb} {s : ℤ} {q : List ℕ} {γ : ℂ} (g : List ℤ → List ℤ)
    (hg : ∀ a, ThmR.evC (g a) d = γ * ThmR.evC a d)
    (hc : nChk line lineExt sgn (pw ν) (pad9 T) blk (tab (q.map fun j => ordJ.getD j 0)) s
      (X.num.map fun m => (g m.1, m.2)) = true)
    (hT : ∀ t ∈ T, t.1.length = 5) (hU : S.p X.u = ThmR.Y2a.data.p 0)
    (hE : (X.ex.map fun e => (S.p e.1, S.p e.2)) = [(ThmR.Y2a.data.p 1, ThmR.Y2a.data.p 0)])
    (hq : q.length = 5 ∧ ∀ j < 5, q.getD j 0 < 5)
    (hA : ∀ j < 5, (S.at j).1 = (ThmR.Y2a.data.at (q.getD j 0)).1 ∧
      S.p (S.at j).2 = ThmR.Y2a.data.p 0)
    (hX : (X.num.all fun t => t.2.all fun p => Nat.blt p.1 5) = true) :
    γ * ((∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * S.tval X d (ThmR.ext α)) =
      s * (T.map fun t => Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) *
        f2aJet.dens (toVec 5 t.1) ν d α).sum := by
  have hz : zpt d α 9 = d := rfl
  have h9 : gPt line lineExt d (pad α) 9 = d := rfl
  have h1 := nChk_sound hc (h9.trans hz.symm) (gPt_pad5 d h)
  have h2 (t : List ℤ × Poly) (ht : t ∈ T) :
      Poly.eval (d : ℂ) t.2 * (sgn t.1 : ℂ) * f2aJet.dens (toVec 5 t.1) ν d α =
      ((∏ i, (α i : ℂ) ^ (ν i - 1) * (Complex.Gamma (ν i))⁻¹) * gGauss line lineExt d (pad α)) *
        aeval (gPt line lineExt d (pad α)) (C (sgn (t.1 ++ [0, 0, 0, 0])) * gDim t.2 *
          gOpPow line lineExt (gPow (pw ν) (t.1 ++ [0, 0, 0, 0]))) := by
    have h3 : sgn (t.1 ++ [0, 0, 0, 0]) = sgn t.1 := by simp [sgn]
    rw [dens_eq h d ν (hT t ht), h3, map_mul, map_mul, aeval_gDim, h9, aeval_C,
      algebraMap_int_eq, eq_intCast]
    ring
  have u0 : (U5 α : ℂ) ≠ 0 := mod_cast (U5_pos h).ne'
  have e0 : ThmR.ev (ThmR.Y2a.data.p 0) (ThmR.ext α) = U5 α := by evs; simp [U5]; ring
  have e1 : ThmR.ev (ThmR.Y2a.data.p 1) (ThmR.ext α) = gF line lineExt (pad α) := by
    evs
    simp [gF, gVec, gMat, line, lineExt, pad, Matrix.adjugate_fin_three, Fin.sum_univ_succ,
      dotProduct, Matrix.mulVec]
    ring
  have e5 (j : ℕ) (hj : j < 5) : ThmR.ev (ThmR.Y2a.data.at j).1 (ThmR.ext α) / U5 α =
      atv d α (ordJ.getD j 0) := by
    have a1 : atv d α 1 = (α 4 * (α 0 + α 2 + α 3) + α 0 * α 3) / U5 α :=
      (congrArg (· * _) Int.cast_one).trans (one_mul _)
    interval_cases j
    case «4» => rw [show ordJ.getD 4 0 = 1 from rfl, a1]; evs; ring
    all_goals evs; simp [ordJ, atv, atm, zpt]; try ring
  have e2 (j : ℕ) (hj : j < 5) : ThmR.ev (S.at j).1 (ThmR.ext α) /
      ThmR.ev (S.p (S.at j).2) (ThmR.ext α) = atv d α (ordJ.getD (q.getD j 0) 0) := by
    rw [(hA j hj).1, (hA j hj).2, e0, e5 _ (hq.2 j hj)]
  have e6 (j : ℕ) (hj : j < 5) : (tab (q.map fun j => ordJ.getD j 0)).getD j (0, 0) =
      atm.getD (ordJ.getD (q.getD j 0) 0) (0, 0) := by
    have := hq.1
    simp [tab, List.getD, List.getElem?_eq_getElem (this ▸ hj)]
  have e3 : ((X.num.map fun m => (g m.1, m.2)).map fun t => ThmR.evC t.1 (zpt d α 9) *
      (t.2.map fun p => (((tab (q.map fun j => ordJ.getD j 0)).getD p.1 (0, 0)).2 * zpt d α
        (Fin.ofNat 10 ((tab (q.map fun j => ordJ.getD j 0)).getD p.1 (0, 0)).1) : ℂ) ^ p.2).prod) =
      X.num.map fun m => γ * (ThmR.evC m.1 d * S.evA m.2 (ThmR.ext α)) := by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    rw [Function.comp_apply, hz, hg, mul_assoc]
    refine congrArg _ (congrArg _ (congrArg _ (List.map_congr_left fun p hp => ?_)))
    have h4 := Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 hX t ht) p hp)
    rw [e2 p.1 h4, e6 p.1 h4, atv]
  have e4 : (X.ex.map fun e => ThmR.ev (S.p e.1) (ThmR.ext α) / ThmR.ev (S.p e.2) (ThmR.ext α)) =
      [(gF line lineExt (pad α) / U5 α : ℂ)] := by
    rw [← e0, ← e1]
    exact List.map_map.symm.trans (congrArg (List.map fun q => ThmR.ev q.1 _ / ThmR.ev q.2 _) hE)
  rw [e3, List.sum_map_mul_left, map_list_sum, pad9, List.map_map, List.map_map] at h1
  rw [ThmR.Data.tval, hU, e0, e4, List.map_congr_left h2, List.sum_map_mul_left]
  refine Eq.trans ?_ ((congrArg (_ * ·) h1.symm).trans (mul_left_comm _ _ _))
  simp only [gGauss, gU_pad5, List.sum_singleton]
  push_cast
  ring

/-- A check for the numerator itself, in the form of `bare_eq`. -/
theorem num_id {L ν B τ s} {l : List (List ℤ × List (ℕ × ℕ))}
    (h : nChk line lineExt sgn ν L B τ s l = true) :
    nChk line lineExt sgn ν L B τ s (l.map fun m => (id m.1, m.2)) = true :=
  (congrArg (nChk line lineExt sgn ν L B τ s) (List.map_id l)).trans h

/-- **The unsubtracted term of the slope of the self-energy**, f2a, as densities of labels. -/
theorem bareY (h : ∀ i, 0 < α i) (d : ℝ) : ThmR.Y2a.data.tval (ThmR.Y2a.data.tm 0) d (ThmR.ext α) =
    -2 * ((SetECert.f2aS0Target ++ s0Completion).map fun t => Poly.eval (d : ℂ) t.2 *
      (sgn t.1 : ℂ) * f2aJet.dens (toVec 5 t.1) ![1, 1, 1, 1, 1] d α).sum := by
  have h1 := bare_eq h d (S := ThmR.Y2a.data) (ν := ![1, 1, 1, 1, 1]) (q := [0, 1, 2, 3, 4])
    (γ := 1) (X := ThmR.Y2a.data.tm 0) (s := -2) id (by simp) (num_id chkY) len_ok.1 rfl rfl
    (by decide) (by decide +kernel) (by decide +kernel)
  simpa [Fin.prod_univ_succ] using h1

/-- **The unsubtracted term of `j₂`**, f2a, as densities of labels. -/
theorem bareJ (h : ∀ i, 0 < α i) (d : ℝ) : (α 2 * α 3 * α 4 : ℂ) *
    ThmR.J2a.data.tval (ThmR.J2a.data.tm 0) d (ThmR.ext α) =
    2 * ((SetECert.f2aV0tTarget ++ v0tCompletion).map fun t => Poly.eval (d : ℂ) t.2 *
      (sgn t.1 : ℂ) * f2aJet.dens (toVec 5 t.1) ![1, 1, 2, 2, 2] d α).sum := by
  have h1 := bare_eq h d (S := ThmR.J2a.data) (ν := ![1, 1, 2, 2, 2]) (q := [0, 1, 2, 3, 4])
    (γ := 1) (X := ThmR.J2a.data.tm 0) (s := 2) id (by simp) (num_id chkJ) len_ok.2.1 rfl rfl
    (by decide) (by decide +kernel) (by decide +kernel)
  simpa [Fin.prod_univ_succ, mul_assoc] using h1

/-- **The two-soft letter of `j₂`**, f2a: `-256` times three labels. -/
theorem softJ (h : ∀ i, 0 < α i) (d : ℝ) : (α 2 * α 3 * α 4 : ℂ) *
    ThmR.J2a.data.tval (ThmR.J2a.data.tm 6) d (ThmR.ext α) =
    -256 * (softD.map fun t => f2aJet.dens (toVec 5 t.1) ![1, 1, 2, 2, 2] d α).sum := by
  have h1 := bare_eq h d (S := ThmR.J2a.data) (ν := ![1, 1, 2, 2, 2]) (q := [0, 1, 2, 3, 4])
    (γ := 1) (X := ThmR.J2a.data.tm 6) (s := -256) id (by simp) (num_id chkD) (by decide)
    rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
  simpa [Fin.prod_univ_succ, mul_assoc, softD, sgn] using h1

/-- **The unsubtracted term of `a₂`**, f2a, as densities of labels. -/
theorem bareA (h : ∀ i, 0 < α i) (d : ℝ) : 8 * (d - 1 : ℂ) * (d - 2) * ((α 2 * α 3 * α 4 : ℂ) *
    ThmR.A2a.data.tval (ThmR.A2a.data.tm 0) d (ThmR.ext α)) =
    4 * ((SetECert.f2aV0pTarget ++ v0pCompletion).map fun t => Poly.eval (d : ℂ) t.2 *
      (sgn t.1 : ℂ) * f2aJet.dens (toVec 5 t.1) ![1, 1, 2, 2, 2] d α).sum := by
  have h1 := bare_eq h d (S := ThmR.A2a.data) (ν := ![1, 1, 2, 2, 2]) (q := [3, 4, 2, 1, 0])
    (X := ThmR.A2a.data.tm 0) (s := 4) mulN (fun a => evC_mulN a d) chkA len_ok.2.2.1 rfl rfl
    (by decide) (by decide +kernel) (by decide +kernel)
  simpa [Fin.prod_univ_succ, mul_assoc] using h1

end QED.ThreeLoopE.F2aBare
