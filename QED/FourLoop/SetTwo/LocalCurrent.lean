/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalNodes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Spin and grading factors at each of the three charge sites
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}

variable (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (l : Fin 2 → Id)
  (ε : ℝ) (k : Vec)

theorem inserted_current (i : Fin 3) :
    spin P D t l (current i) p' p ε k =
      normal P * d₁ P D * chain t l (step P ε (p'+k)) (step P ε (p+k)) := by
  fin_cases i
  · change (node P D l t (left p' p k true) (.current (some 1)) *
      line P ε (left p' p k true) * node P D l t (left p' p k false) (.gauge none) *
      line P ε (left p' p k false) * node P D l t (cv p) (.gauge (some 0))) t.1 t.2.1 = _
    simp only [readRow,gauge_node,charge_node,line_real,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,ofReal_mul]
    simp only [normal,chain,Option.elim, Bool.false_eq_true, ite_false, ite_true]
    ring
  · change (node P D l t (left p' p k true) (.gauge (some 1)) *
      line P ε (left p' p k true) * node P D l t (left p' p k false) (.current none) *
      line P ε (left p' p k false) * node P D l t (cv p) (.gauge (some 0))) t.1 t.2.1 = _
    simp only [readRow,gauge_node,charge_node,line_real,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,ofReal_mul]
    simp only [normal,chain,Option.elim, Bool.false_eq_true, ite_false, ite_true]
    ring
  · change (node P D l t (left p' p k true) (.gauge (some 1)) *
      line P ε (left p' p k true) * node P D l t (left p' p k false) (.gauge none) *
      line P ε (left p' p k false) * node P D l t (cv p) (.current (some 0))) t.1 t.2.1 = _
    simp only [readRow,gauge_node,charge_node,line_real,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,ofReal_mul]
    simp only [normal,chain,Option.elim, Bool.false_eq_true, ite_false, ite_true]
    ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
