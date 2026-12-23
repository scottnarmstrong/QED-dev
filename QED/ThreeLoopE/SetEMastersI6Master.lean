/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MasterSector
public import QED.ThreeLoopE.SetEMastersI6Wire

/-!
# The set (e) master I₆

In the pinned Laporta–Remiddi (1996) source (`sources/manifest.json`, eq. (9) and the list before
eq. (14)), `I₆ = ∫ 1 / (D₁ D₃ D₅ D₆ D₇ D₈)`. It has poles up to `ε⁻³`, and its parametric integral
diverges at `ε = 0`. As for `I₃` of set (d) (`QED/ThreeLoopD/SetDMastersI3Def.lean`), it is defined
as the sector continuation of its Lee–Pomeransky integral
(`QED/ThreeLoopE/SetEMastersPhysicalSector.lean`):

  `I₆ = π^(3ε) Γ(d/2) / Γ(2d - 6) · ∫_{(0,∞)⁶} (U + F)^(-d/2)`,  `d = 4 - 2ε`,

where `U` and `F` are the Symanzik polynomials `i6U`, `i6F` of the dotted integral `setEI6F`
(`i6LPPoly_eval`). The integral converges for `0 < re ε < 1/40` and equals the definition there
(`lr96I6_eq_integral`); the definition is analytic for `0 < ‖ε‖ < 1/40`
(`analyticAt_setEMasterI6`). No integration-by-parts relation enters.
-/

@[expose] public section

open Complex QED.DimReg QED.DimReg.Sector QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of I₆ is `U + F`, with the Symanzik polynomials of the dotted
integral. -/
theorem i6LPPoly_eval (x : Fin 6 → ℝ) :
    i6LPPoly.eval x = i6U (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
      i6F (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  simp only [i6LPPoly, NPoly.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    mono, Fin.prod_univ_six, i6U, i6F]
  simp
  ring

/-- `I₆` in the LR96 normalization, `1 / (D₁ D₃ D₅ D₆ D₇ D₈)`. -/
noncomputable def lr96I6 (ε : ℂ) : ℂ := i6SixLine.lr96 false ε

/-- The set (e) master `I₆ C⁻¹`. -/
noncomputable def setEMasterI6 (ε : ℂ) : ℂ := lr96I6 ε / lr96C ε

/-- On `0 < re ε < 1/40`, `I₆` is its absolutely convergent parametric integral. -/
theorem lr96I6_eq_integral {ε : ℂ} (h0 : 0 < ε.re) (hε : ε.re < 1 / 40) :
    lr96I6 ε = lr96LoopFactor (4 - 2 * ε) ^ 3 *
      (Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - 6) *
        lpIntegral (fun x : Fin 6 → ℝ => i6LPPoly.eval x) (fun _ => 1) (4 - 2 * ε)) := by
  have h : i6SixLine.nu false = fun _ => 1 := by funext i; simp [SetESixLine.nu]
  rw [lr96I6, SetESixLine.lr96,
    i6SixLine.lp_eq_integral false (abs_lt.mpr ⟨by linarith, hε⟩) (Or.inr h0), h]
  rfl

theorem analyticAt_setEMasterI6 {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (h0 : ε ≠ 0) :
    AnalyticAt ℂ setEMasterI6 ε :=
  i6SixLine.analyticAt_master false hε (Or.inr h0)

end QED.ThreeLoopE
