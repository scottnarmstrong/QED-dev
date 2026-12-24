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

theorem pad_extend (α : Fin 4 → ℝ) : pad (mellinZeroExtend f2bSplit5.g α) = pad4 α := by
  have h (i : Fin 4) : mellinZeroExtend f2bSplit5.g α (Fin.castLE (by decide) i) = α i :=
    mellinZeroExtend_apply f2bSplit5.g α i
  have h4 : mellinZeroExtend f2bSplit5.g α 4 = 0 := mellinZeroExtend_off _ _ (by
    rintro ⟨i, hi⟩; revert i; decide)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Fin.castLE] at h0 h1 h2 h3
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | rfl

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

end QED.ThreeLoopE.F2bBare
