/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostRule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Products of two resolvents in either mass order, including equal masses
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

theorem product (hp : Regulated P) (hj : Resolvent.Vanishes P J) (ha : floorMass P ≤ a)
    (hb : floorMass P ≤ b) (r : ℕ) :
    Killed P J (fun z => K a z ^ r * K b z) := by
  by_cases hab : b = a
  · subst b
    simpa only [pow_succ] using power hp hj ha (r+1)
  induction r with
  | zero => simpa using kill hp hj hb
  | succ r ih =>
    have hd := power hp hj ha (r+1)
    have hs := (hd.scale hj.toRule b).sub hj.toRule (ih.scale hj.toRule a)
    refine (hs.scale hj.toRule (b-a)⁻¹).same hj.toRule ?_
    intro z hz
    have he := nz hp ha hz
    have hf := nz hp hb hz
    have hne : (b:ℂ)-a ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
    simp only [pow_succ,ofReal_inv,ofReal_sub]
    generalize K a z ^ r = q
    unfold K
    field_simp
    ring

theorem weighted (hp : Regulated P) (hj : Resolvent.Vanishes P J) (ha : floorMass P ≤ a)
    (hb : floorMass P ≤ b) (r : ℕ) :
    Killed P J (fun z => K a z ^ r * simple b z) := by
  have hh := (power hp hj ha r).sub hj.toRule (product hp hj ha hb r)
  refine hh.same hj.toRule ?_
  intro z hz
  generalize K a z ^ r = q
  have he := nz hp hb hz
  unfold K simple
  field_simp
  ring

theorem affine (hp : Regulated P) (hj : Resolvent.Vanishes P J) (ha : floorMass P ≤ a)
    (hb : floorMass P ≤ b) (c : ℝ) :
    Killed P J (fun z => (1 + (c:ℂ)*K a z)^2 * simple b z) := by
  have h := weighted hp hj ha hb
  have hs := ((h 0).add hj.toRule ((h 1).scale hj.toRule (2*c))).add hj.toRule
    ((h 2).scale hj.toRule (c^2))
  refine hs.same hj.toRule ?_
  intro z _
  push_cast
  ring
end
end QED.ChainPilot.Twin.Ward.Host
end
