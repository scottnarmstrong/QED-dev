/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalRest
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Read the three charged vertices and the two fermion insertions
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

def d₁ (P : Params) (D : Ct) := P.e^2 * D.d₁ (.inl 0) 0
def d₂ (P : Params) (D : Ct) := P.e^2 * D.d₂ (.inl 0) 0
def dm (P : Params) (D : Ct) := P.e^2 * D.dm (.inl 0) 0
def step (P : Params) (ε : ℝ) (k : Vec) := QED.OneLoop.electronPropagator P.m ε k
def ins (P : Params) (D : Ct) (ε : ℝ) (k : Vec) :=
  electronInsertion P.m ε (d₂ P D) (dm P D) k

def line (P : Params) (ε : ℝ) (k : CVec) : M4 :=
  Matrix.of fun a b => 1/I * epC P.m ε k a b

def left (p' p : Vec) (k : Vec) (a : Bool) :=
  applyRow p' p (cv ∘ (fun _ : Fin 1 => k)) (basis (.inr a) + basis (.inl 0))

theorem readRow (p' p : Vec) (k : Vec) (a : Bool) :
    left p' p k a = cv ((if a then p' else p)+k) := by
  rw [left,Unity.complex_apply]
  cases a <;> simp [Mixed.realize,basis,add_comm]

variable (P : Params) (D : Ct) (t : Ends) (l : Fin 2 → Id)

theorem gauge_node (k : CVec) (a : Option (Fin 2)) :
    node P D l t k (.gauge a) = (I*P.e) • gamma (a.elim t.2.2 l) := by
  ext
  rfl

theorem charge_node (k : CVec) (a : Option (Fin 2)) :
    node P D l t k (.current a) =
      (I*(d₁ P D * (P.e:ℝ) : ℝ)) • gamma (a.elim t.2.2 l) := by
  ext
  rfl

theorem kin_node (k : Vec) :
    node P D l t (cv k) .kinetic =
      (-I) • fermionCtMatrix (d₂ P D) (dm P D) P.m k := by
  change Polarization.kinetic P D _ (cv k) = _
  rw [Polarization.kinetic,slashC_cv]
  rfl

theorem line_real (ε : ℝ) (k : Vec) : line P ε (cv k) = (1/I:ℂ) • step P ε k := by
  rw [line,Unity.seg,denC_cv,← smul_smul]
  rfl

def normal (P : Params) := (I*P.e)^3 * (1/I)^2

def chain (t : Ends) (l : Fin 2 → Id) (A B : M4) :=
  (gamma (l 1) * A * gamma t.2.2 * B * gamma (l 0)) t.1 t.2.1

def spin (C : Plate n 2 0) (p' p : Vec) (ε : ℝ) (k : Vec) :=
  C.spin P D p' p t ε (cv ∘ (fun _ => k)) l
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
