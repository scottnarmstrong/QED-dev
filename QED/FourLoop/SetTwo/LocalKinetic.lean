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
# Spin and grading factors on both internal fermion segments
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

def out (P : Params) (D : Ct) (ε : ℝ) (d : Fin 2) (q : Vec) : M4 :=
  if d = 0 then step P ε q else ins P D ε q
def inn (P : Params) (D : Ct) (ε : ℝ) (d : Fin 2) (q : Vec) : M4 :=
  if d = 0 then ins P D ε q else step P ε q

private theorem seventh : I ^ 7 = I ^ 3 := by
  rw [show 7 = 3+2*2 from rfl,pow_add,pow_mul,I_sq]
  ring

theorem inserted_mass (i : Fin 2) :
    spin P D t l (kinetic i) p' p ε k =
      normal P * 1 * chain t l (out P D ε i.rev (p'+k)) (inn P D ε i.rev (p+k)) := by
  fin_cases i
  · change (node P D l t (left p' p k true) (.gauge (some 1)) *
      line P ε (left p' p k true) * node P D l t (left p' p k true) (.kinetic) *
      line P ε (left p' p k true) * node P D l t (left p' p k false) (.gauge none) *
      line P ε (left p' p k false) * node P D l t (cv p) (.gauge (some 0))) t.1 t.2.1 = _
    simp only [readRow,gauge_node,kin_node,line_real,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
    simp [normal,chain,out,inn,ins,electronInsertion,step,Matrix.mul_assoc,Option.elim]
    ring_nf
    rw [seventh]
  · change (node P D l t (left p' p k true) (.gauge (some 1)) *
      line P ε (left p' p k true) * node P D l t (left p' p k false) (.gauge none) *
      line P ε (left p' p k false) * node P D l t (left p' p k false) (.kinetic) *
      line P ε (left p' p k false) * node P D l t (cv p) (.gauge (some 0))) t.1 t.2.1 = _
    simp only [readRow,gauge_node,kin_node,line_real,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
    simp [normal,chain,out,inn,ins,electronInsertion,step,Matrix.mul_assoc,Option.elim]
    ring_nf
    rw [seventh]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
