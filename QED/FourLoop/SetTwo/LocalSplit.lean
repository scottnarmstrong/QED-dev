/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalCancel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact projected densities at positive prescription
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

def g (P : Params) (T : ℝ) (p' p : Vec) :=
  solo P T p' p (pauliChain P.e P.m p' p) 2

def gd (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) :=
  double P T p' p (pauliChain P.e P.m p' p) 2 d

def u (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) :=
  solo P T p' p (undChain P.e P.m d p' p) 2

def ud (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) :=
  double P T p' p (undChain P.e P.m d p' p) 2 d

theorem current_density (hp : Regulated P) (hs : Shell P p' p) (D : Ct) (T : ℝ)
    (i : Fin 3) (he : 0 < ε) (k : Vec) :
    project (current i) P D T p' p ε k = base P * d₁ P D * g P T p' p ε k := by
  rw [current_eq P D T p' p he,step_eq,step_eq,mul_out,mul_in,g,solo_eq P T p' p k ε _ _ 0]
  change _ * (F P p' p k ε 1 * (F P p' p k ε 0 * whole P p' p k)) = _
  rw [whole_eq _ _ _ _ hp hs,show (0:Fin 2).rev = 1 from rfl]
  ring

def reduced (P : Params) (D : Ct) (T : ℝ) (p' p : Vec) (d : Fin 2) : Field :=
  fun ε k => base P *
    (w P D * (g P T p' p ε k + a ε * gd P T p' p d ε k) +
      b P D * (u P T p' p d ε k + a ε * ud P T p' p d ε k +
        (-(2*(P.m:ℂ))) * gd P T p' p d ε k + (-chainC P.e) * ward P T p' p d ε k))

theorem kinetic_density (hp : Regulated P) (hs : Shell P p' p) (D : Ct) (T : ℝ)
    (i : Fin 2) (he : 0 < ε) (k : Vec) :
    project (kinetic i) P D T p' p ε k = reduced P D T p' p i.rev ε k := by
  rw [kinetic_eq P D T p' p he,merge_at P D p' p k he,reduced]
  simp only [merged,gap_eq P p' p k hs,whole_eq P p' p k hp hs,g,gd,u,ud,
    solo_eq P T p' p k ε _ _ i.rev,double_eq,ward]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
