/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF2aBare
public import QED.ThreeLoopE.SetEF2bDens
public import QED.ThreeLoopE.SetEThmRA2Glue
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The unsubtracted term of `a₂` of f2b as densities of labels

`bareB`: the first term of `A2b.data` is `4 / (8 (d - 1) (d - 2))` times the table `f2bV0pTarget`,
completed by scaleless labels, at every point with positive parameters and every real `d`.
-/

public section

open QED.Algebra.IBPCert QED.DimReg.LineCont
open QED.ThreeLoopE.F2bBare (sgn)

namespace QED.ThreeLoopE.F2aBare

/-- The data of f2b with the atoms in the order `y, x, r, w`. -/
@[expose] def dataB : ThmR.Data := { ThmR.A2b.data with
  atoms := [ThmR.A2b.data.at 0, ThmR.A2b.data.at 2, ThmR.A2b.data.at 1, ThmR.A2b.data.at 3] }

/-- **The unsubtracted term of `a₂`**, f2b, as densities of labels. -/
theorem bareB {α : Fin 4 → ℝ} (h : ∀ i, 0 < α i) (d : ℝ) :
    8 * (d - 1 : ℂ) * (d - 2) * ((α 2 : ℂ) ^ 2 * α 3 *
      ThmR.A2b.data.tval (ThmR.A2b.data.tm 0) d (ThmR.ext α)) =
    4 * ((SetECert.f2bV0pTarget ++ v0pCompletionB).map fun t => Poly.eval (d : ℂ) t.2 *
      (sgn t.1 : ℂ) * f2bSplit5.dens (toVec 5 t.1) ![1, 1, 3, 2] d α).sum := by
  have hX : ∀ m ∈ (ThmR.A2b.data.tm 0).num, ∀ p ∈ m.2, p.1 < 4 := by decide +kernel
  have h1 := F2bBare.bare_eq h d (S := dataB) (ν := ![1, 1, 3, 2]) (s := 2)
    (X := { ThmR.A2b.data.tm 0 with num := numB }) chkB len_ok.2.2.2 rfl rfl
    (by decide +kernel) (by decide +kernel)
  have h2 := ThmR.tval_ren (S := ThmR.A2b.data) (S' := dataB) (x := ThmR.ext α) (x' := ThmR.ext α)
    (X := ThmR.A2b.data.tm 0) (X' := { ThmR.A2b.data.tm 0 with num := numB }) (d := d) (c := 1)
    mulN (fun m => m.map fun p => ([0, 2, 1, 3].getD p.1 4, p.2)) rfl (fun a => evC_mulN a d)
    (fun m hm => by
      rw [ThmR.Data.evA, List.map_map, one_mul]
      refine congrArg _ (List.map_congr_left fun p hp => ?_)
      have h3 := hX m hm p hp
      obtain ⟨j, k⟩ := p
      simp only at h3
      interval_cases j <;> rfl) rfl rfl
  rw [h2] at h1
  simp [Fin.prod_univ_succ] at h1 ⊢
  linear_combination 2 * h1

end QED.ThreeLoopE.F2aBare
