/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleMetric
public import QED.FourLoop.SetTwo.MarkedFrameReal
public import QED.FourLoop.SetTwo.HostSites
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A marked metric photon with a freely varying radial test
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

def pure (P : Params) (ε : ℝ) (k : CVec) (a b : Id) :=
  (1/I) * Photon.alpha P * diff P ε k ^ 2 * (dotC k k * Ports.eta a b)

def first (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (ε : ℝ) (w : CLoops (s+1)) :=
  QED.ChainPilot.Mixed.norm (s+1) * ∑ l,
    C.spin P D p' p t ε w l * (C.spectators P ε w l * pure P ε (w C.j) (l C.a) (l C.b))

def test (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends)
    (f : ℂ → ℂ) (x : E (s+1)) :=
  let w := mainLine P (s+1) x
  first C P D p' p t 0 w * Single.weight P f (w C.j)

def value (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (f : ℂ → ℂ) :=
  zeta^(s+1) * ∫ x, test C P D p' p t f x

def heavy (P : Params) (F : CVec → ℂ) (i : Fin L) (a b : Id) : Factor L :=
  {marked P i a b with
    N := fun k => (1/I) * Photon.alpha P * jump P ^ 2 * (dotC k k * Ports.eta a b) * F k
    d := 4}

theorem heavy_ok (hp : Regulated P) (hf : Growth 2 F) (i : Fin L) (a b : Id) :
    Factor.Valid P (heavy P F i a b) := by
  have h := marked_ok i a b hp
  exact ⟨h.active,h.lower,h.avoids,(by decide : 4 ≤ 8),
    ((Growth.square.mul (Growth.const _)).scalar _).mul hf⟩

theorem heavy_apply {w : CLoops L} (i : Fin L) (a b : Id) (h : Drive.Safe P ε w) (p' p : Vec) :
    (heavy P F i a b).eval p' p ε w = pure P ε (w i) a b * F (w i) := by
  simp only [Factor.eval,heavy,marked,apply_basis,dProdC,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,one_mul,pure,resolvent i h]
  ring
end
end QED.ChainPilot.Twin.Ward.Host
end
