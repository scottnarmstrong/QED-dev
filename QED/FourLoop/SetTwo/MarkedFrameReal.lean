/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A real line functional for the complete regulated II(a) contribution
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

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit

def openTerms (a b : ℝ) (Q : ℝ → ℝ) :=
  let L (o : Bool) := ∫ u, onSimplex (ladder o (a^2) (b^2)) Q u ∂Δ 3
  let F (o : Bool) := ∫ u, onSimplex (self o (a^2) (b^2)) Q u ∂Δ 3
  let D (o : Bool) := ∫ u, onSimplex (corner o (a^2) (b^2)) Q u ∂Δ 4
  L true + L false + 2 * (D true + D false + F true + F false)

def host (P : Params) (R : ℝ → ℝ) :=
  let a := lo P
  let b := hi P
  let Q := normalize P R
  let X := ∫ u, cross a b Q u ∂Δ 4
  openTerms a b Q +
    ((X+X) + ladderDeltaOne 1 a b * (∫ x, valueAt Q x ∂interval) -
       scMassCt a b * (∫ x, massAt Q x ∂interval) +
      ((oneLoopF2 P.m P.mγ - oneLoopF2 P.m P.Λ) * seShellSlope R P.m / 2 -
        dVm P.m P.mγ P.Λ * seShellVal R P.m))

theorem main_real (hp : Physical P) (hf : Valid P f) :
    main P f = openTerms (lo P) (hi P) (normalize P (line P)) := by
  have ha := sq_pos_of_pos (lo_pos hp.toRegulated)
  have hb := ordered hp
  simp only [main,openTerms,readL,readS,readC,
    transfer hp.toRegulated hf (chartL P ha hb _),
    transfer hp.toRegulated hf (chartS P ha hb _),
    transfer hp.toRegulated hf (chartC P ha hb _)]

theorem formula_real (hp : Physical P) (hf : Valid P f) :
    formula P f = host P (line P) := by
  have hx : crossed P f = read P (Δ 4) (cross (lo P) (hi P)) f := rfl
  simp only [formula,host,main_real hp hf,remainder,hx,charge,mass,share,
    transfer hp.toRegulated hf (cross_chart _ _),transfer hp.toRegulated hf value_chart,
    transfer hp.toRegulated hf mass_chart,← hf.line_eq hp.toRegulated]

theorem real_response (hp : Physical P) : full P = host P (line P) := by
  obtain ⟨f,hf⟩ := exists_valid hp
  exact (fixed hp hf).trans (formula_real hp hf)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end
