/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFramePoles
public import QED.FourLoop.SetTwo.MarkedFrameCornerPole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Assemble all twelve normalized placements with their multiplicities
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

def main (P : Params) (f : ℂ → ℂ) :=
  readL P true f + readL P false f +
    2 * (readC P true f + readC P false f + readS P true f + readS P false f)

def formula (P : Params) (f : ℂ → ℂ) := main P f + remainder P f

theorem closed (hp : Physical P) : Resolvent.Rule P (formula P) :=
  TraceLine.sum (TraceLine.sum (TraceLine.sum (ruleL hp true) (ruleL hp false))
    (times (TraceLine.sum (TraceLine.sum (TraceLine.sum
      (ruleC hp true) (ruleC hp false)) (ruleS hp true)) (ruleS hp false)) 2))
    (remainder_rule hp.toRegulated)

theorem twelve (g : Fin 12 → ℝ) :
    (∑ i, g i) = (g 0 + g 1) + (g 2 + g 3) + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 := by
  simp only [Fin.sum_univ_succ]
  ring!

theorem main_pole (hp : Physical P) (ht : 0 < T) (ha : lo P ^ 2 ≠ T) (hb : hi P ^ 2 ≠ T) :
    Cubic.main P P.mγ P.Λ T = main P (Single.signal P T) + xKer P P.mγ P.Λ T := by
  let g := fun i => Cubic.Sample.single P i P.mγ P.Λ T
  have h0 : g 0 = readL P true (Single.signal P T) :=
    (poleL hp true ht ha hb).symm
  have h1 : g 1 = readL P false (Single.signal P T) :=
    (poleL hp false ht ha hb).symm
  have h4 : g 4 = readC P true (Single.signal P T) :=
    (poleC hp true true ht ha hb).symm
  have h5 : g 5 = readC P false (Single.signal P T) :=
    (poleC hp true false ht ha hb).symm
  have h6 : g 6 = readS P true (Single.signal P T) :=
    (poleS hp true true ht ha hb).symm
  have h7 : g 7 = readS P false (Single.signal P T) :=
    (poleS hp true false ht ha hb).symm
  have h8 : g 8 = readC P false (Single.signal P T) :=
    (poleC hp false false ht ha hb).symm
  have h9 : g 9 = readC P true (Single.signal P T) :=
    (poleC hp false true ht ha hb).symm
  have h10 : g 10 = readS P true (Single.signal P T) :=
    (poleS hp false true ht ha hb).symm
  have h11 : g 11 = readS P false (Single.signal P T) :=
    (poleS hp false false ht ha hb).symm
  have hx : g 2 + g 3 = xKer P P.mγ P.Λ T := (Cubic.kerNorm_add P _ _).symm
  change ∑ i, g i = _
  rw [twelve,hx,h0,h1,h4,h5,h6,h7,h8,h9,h10,h11,main]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
