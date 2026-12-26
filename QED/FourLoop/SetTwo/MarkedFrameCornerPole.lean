/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameCornerChart
import all QED.ChainProof.SetCRegBndCornerRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Normalize the four corner placements using the double Cheng-Wu section
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

open Cubic.Sample (single)
variable {T : ℝ}
open QED.TwoLoop.UnitXGraph QED.TwoLoop.UnitSCLimit

theorem poleC (hp : Physical P) (mirror o : Bool) (ht : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    readC P o (Single.signal P T) =
      Cubic.Sample.single P (if mirror then (if o then 4 else 5) else (if o then 9 else 8))
        P.mγ P.Λ T := by
  let R := vpPhotonT 1 (lo P) (hi P) T
  let F := corner o (lo P ^ 2) (hi P ^ 2) R
  have hs (w : Fin 5 → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) (hst : 0 < t) :
      F (t • w) = (t^(4+1:ℕ))⁻¹ • F w := by
    simp only [F,corner,termC,cornerTermDressed_smul _ _ _ hw hst,smul_eq_mul,mul_sub]
  have h := chartC P (sq_pos_of_pos (lo_pos hp.toRegulated)) (ordered hp) o
  rw [readC,h.signal hp.toRegulated]
  change (∫ y in simplexSet 4, F (simplexPoint y)) = _
  rw [integral_simplex_chengWuSet (by decide) innerSet F hs]
  simp only [sum_innerSet]
  exact (uBDT_corner_eq_integral_cornerDressedFrame P hp.he hp.hm mirror o hp.hγ hp.hL ht ha hb).2.symm
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
