/-
Portions adapted for the moving marked line from QED/ChainProof/
SetCRegXEngine.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineEstimate
public import QED.FourLoop.SetOne.CubicCross
public import QED.ChainProof.SetCKRegX
public import QED.ChainProof.SetCRegXEngine
import all QED.ChainProof.SetCRegXEngine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The crossed majorant for every line of square-root growth
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
open QED.ChainPilot.Cubic
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitXClose QED.ChainProof.SetCUnitM
open QED.Integration.TwoLoop QED.ChainProof.SetCUnit


theorem cross_bound {R : ℝ → ℝ} {C μ : ℝ} (hr : Mild C R) (hμ : 0 ≤ μ)
    {z : Fin 5 → ℝ} (hz : ∀ i, 0 < z i) (hsum : ∑ i, z i = 1) :
    |crossAt R μ z| ≤
      C * (((15 * absSum domTerms₁ + 5 * absSum domTerms₂) / 2) *
        mono z (fun _ => -(9 / 10 : ℝ))) := by
  obtain ⟨A, M, c, a, b, rfl⟩ : ∃ A M c a b, z = gz A M c a b :=
    ⟨z 0, z 1, z 2, z 3, z 4, (gz_eq z).symm⟩
  let z := gz A M c a b
  have hA : 0 < A := hz 0
  have hM : 0 < M := hz 1
  have hc : 0 < c := hz 2
  have ha : 0 < a := hz 3
  have hb : 0 < b := hz 4
  have hz1 (i : Fin 5) : z i ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun j _ => (hz j).le) (Finset.mem_univ i)
  let U := gXU A M c a b
  let E := gXE A M c a b
  let En := gXEn A M c a b
  let K := E + μ * a
  let F := M * gPsi1 A (M / 2) M c a b / (2 * U ^ 6)
  let G := M * gPsi2 A (M / 2) M c a b / (2 * U ^ 5)
  have hU : 0 < U := gXU_pos hA hM hc ha hb
  have hE : 0 < E := gXE_pos hA hM hc ha hb
  have hK : E ≤ K := le_add_of_nonneg_right (mul_nonneg hμ ha.le)
  have hmono₂ := spectralListBound hA hM hc ha hb hz1 hsum (by decide)
    (by decide +kernel) spectralDom₁
  have hmono₁ := spectralListBound hA hM hc ha hb hz1 hsum (by decide)
    (by decide +kernel) spectralDom₂
  have hN : En = U * E := by change En = U * (En / U); field_simp
  have hEn : 0 < En := by rw [hN]; exact mul_pos hU hE
  have hS : Real.sqrt (U * En * b) = U * Real.sqrt (E * b) := by
    rw [hN, show U * (U * E) * b = U ^ 2 * (E * b) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hU.le]
  have hf : |F| / (E * Real.sqrt (E * b)) ≤
      5 * absSum domTerms₁ * mono z (fun _ => -(9 / 10 : ℝ)) / 2 := by
    dsimp only [F]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * U ^ 6), mul_gPsi1_eq]
    have he : (2 * U ^ 6) * (E * Real.sqrt (E * b)) =
        spectralDen 2 U En b * 2 := by
      rw [spectralDen, hS, hN]
      norm_num only [Nat.reduceSub, pow_one]
      ring
    rw [div_div, he, ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (abs_evalTerms_le (fun j => (hz j).le) _)
        (by unfold spectralDen; positivity))
        |>.trans hmono₂) (by norm_num)
  have hg : |G| / Real.sqrt (E * b) ≤
      5 * absSum domTerms₂ * mono z (fun _ => -(9 / 10 : ℝ)) / 2 := by
    dsimp only [G]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * U ^ 5), mul_gPsi2_eq]
    have he : (2 * U ^ 5) * Real.sqrt (E * b) = spectralDen 1 U En b * 2 := by
      simp only [spectralDen, Nat.sub_self, pow_zero, mul_one, hS]
      ring
    rw [div_div, he, ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (abs_evalTerms_le (fun j => (hz j).le) _)
        (by unfold spectralDen; positivity))
        |>.trans hmono₁) (by norm_num)

  refine (hr.estimate (F := F) (G := G) hb hE hK).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [hf,hg]) hr.sign
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
