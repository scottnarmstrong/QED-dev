/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameCharts
import all QED.ChainProof.SetCRegBndLadderFrame
import all QED.ChainProof.SetCRegBndSelfRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Return the normalized simplex readings to the photon formulas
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

theorem poleL (hp : Physical P) (o : Bool) (ht : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    readL P o (Single.signal P T) =
      Cubic.Sample.single P (if o then 0 else 1) P.mγ P.Λ T := by
  let R := vpPhotonT 1 (lo P) (hi P) T
  let F := ladder o (lo P ^ 2) (hi P ^ 2) R
  have hs (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) (hst : 0 < t) :
      F (t • w) = (t^(3+1:ℕ))⁻¹ • F w := by
    simp only [F,ladder,ladderDressedTerm_smul _ _ _ hw hst,smul_eq_mul,mul_sub]
  have h := chartL P (sq_pos_of_pos (lo_pos hp.toRegulated)) (ordered hp) o
  rw [readL,h.signal hp.toRegulated]
  change (∫ y in simplexSet 3, F (simplexPoint y)) = _
  rw [integral_simplex_chengWu (1 : Fin 3) F hs]
  exact (uBDT_ladder_eq_integral_ladderDressedFrame P hp.he hp.hm o hp.hγ hp.hL ht ha hb).2.symm

theorem poleS (hp : Physical P) (mirror o : Bool) (ht : 0 < T)
    (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    readS P o (Single.signal P T) =
      Cubic.Sample.single P (if mirror then (if o then 6 else 7) else (if o then 10 else 11)) P.mγ P.Λ T := by
  let R := vpPhotonT 1 (lo P) (hi P) T
  let F := self o (lo P ^ 2) (hi P ^ 2) R
  have hs (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) (t : ℝ) (hst : 0 < t) :
      F (t • w) = (t^(3+1:ℕ))⁻¹ • F w := by
    simp only [F,self,selfDressedTerm_smul _ _ _ hw hst,smul_eq_mul,mul_sub]
  have h := chartS P (sq_pos_of_pos (lo_pos hp.toRegulated)) (ordered hp) o
  rw [readS,h.signal hp.toRegulated]
  change (∫ y in simplexSet 3, F (simplexPoint y)) = _
  rw [integral_simplex_chengWu (1 : Fin 3) F hs]
  exact (uBDT_self_eq_integral_selfDressedFrame P hp.he hp.hm mirror o hp.hγ hp.hL ht ha hb).2.symm
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
