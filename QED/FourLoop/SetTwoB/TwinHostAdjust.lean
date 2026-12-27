/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostMixed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Changing the large mass on only the marked photon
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

open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
variable {a b c : ℝ} {J : Single.Reader}

def high (P : Params) (b : ℝ) : Params := {P with Λ := b}

def size (P : Params) (b : ℝ) := (b^2-P.mγ^2)/(P.Λ^2-P.mγ^2)

def ratio (P : Params) (b : ℝ) (z : ℂ) :=
  (size P b:ℂ) * ((z+(P.Λ:ℂ)^2) / (z+(b:ℂ)^2))

def adjust (P : Params) (b T : ℝ) (z : ℂ) :=
  ratio P b z ^ 2 * signal P T z

theorem ratio_eq (hp : Regulated P) (hb : floorMass P ≤ b^2) {z : ℂ} (hz : z ∈ zone P) :
    ratio P b z = (size P b:ℂ) * (1 + (((P.Λ^2-b^2)/b^2:ℝ):ℂ) * K (b^2) z) := by
  have hb' := ofReal_ne_zero.mpr (Resolvent.pos hp hb).ne'
  have hh := nz hp hb hz
  rw [ratio,← ofReal_pow b]
  congr 1
  rw [K,ofReal_div,ofReal_sub,ofReal_pow P.Λ]
  field_simp
  ring

theorem adjusted (hp : Physical P) (hb : floorMass P ≤ b^2)
    (ht : floorMass P ≤ P.m^2*T) (D : Ct) :
    Killed P (error P D) (adjust P b T) := by
  have h := agreement hp D
  have hi := affine hp.toRegulated h hb ht ((P.Λ^2-b^2)/b^2)
  refine (hi.scale h.toRule ((size P b)^2 * strength P)).same h.toRule ?_
  intro z hz
  rw [adjust,ratio_eq hp.toRegulated hb hz,signal,ofReal_mul,ofReal_pow]
  ring

theorem equality (hp : Physical P) (hb : floorMass P ≤ b^2)
    (ht : floorMass P ≤ P.m^2*T) (D : Ct) :
    reading P D (adjust P b T) = formula P (adjust P b T) := by
  have he := (adjusted hp hb ht D).2
  have hz : adjust P b T 0 = 0 := by simp [adjust,signal,simple]
  simpa only [error,Resolvent.normalize,hz,Complex.zero_re,zero_mul,sub_zero,sub_eq_zero] using he
end
end QED.ChainPilot.Twin.Ward.Host
end
