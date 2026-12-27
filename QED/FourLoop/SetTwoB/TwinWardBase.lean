/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The twelve Ward placements on a common open electron line
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

variable {M : Type*} [Ring M]

/-- The probe `g` is in one of the three internal slots. Read `x y z w`
from incoming to outgoing. Lowercase electron factors precede the probe.
The two overlap factors are `c` and `C`. -/
def three (x y z w g a A b B c C : M) :=
  w*B*z*C*y*A*g*a*x + w*B*z*C*g*c*y*a*x + w*B*g*b*z*c*y*a*x

/-- First photon `x X`, second photon `y Y`. In a nested placement the
first photon stays on the electron line until the last vertex. -/
def six (x X y Y g a A b B c C : M) :=
  three x y Y X g a A a A c C + three x y X Y g a A b B c C

def twelve (x X y Y g a A b B c C : M) :=
  six x X y Y g a A b B c C + six y Y x X g b B a A c C

/-- Contract one longitudinal photon. The other two vertices can be
arbitrary. Keep the two end terms and the two linear terms explicit. -/
theorem collapse {L R K a A b B c C : M} (y z g : M)
    (hL : L*K*A = L) (hR : a*K*R = R)
    (ho : B*K*C = B-C) (ho' : C*K*B = B-C)
    (hi : b*K*c = b-c) (hi' : c*K*b = b-c) :
    L * twelve K K y z g a A b B c C * R =
      L * (z*B*g*b*y + z*B*y*A*g + g*a*z*b*y +
        z*B*K*B*g*b*y + z*B*g*b*K*b*y) * R := by
  have hr (u : M) : u*a*K*R = u*R := by
    simpa only [mul_assoc] using congrArg (fun v => u * v) hR
  have step {v w : M} (h : v*K*w = B-C) (u : M) :
      u*v*K*w = u*B-u*C := by rw [← mul_sub,← h]; simp only [mul_assoc]
  have step' {v w : M} (h : v*K*w = b-c) (u : M) :
      u*v*K*w = u*b-u*c := by rw [← mul_sub,← h]; simp only [mul_assoc]
  simp only [twelve,six,three,mul_add,add_mul,mul_sub,sub_mul,← mul_assoc,hL,hr,
    step ho,step ho',step' hi,step' hi']
  abel

/-- With both photons longitudinal, only a bare probe and four terms
linear in one free photon momentum remain. -/
theorem both {L R K H a A b B c C : M} (g : M)
    (hL : L*K*A = L) (hR : a*K*R = R)
    (hL' : L*H*B = L) (hR' : b*H*R = R)
    (ho : B*K*C = B-C) (ho' : C*K*B = B-C)
    (hi : b*K*c = b-c) (hi' : c*K*b = b-c) :
    L * twelve K K H H g a A b B c C * R =
      L * (g + (H*A + K*B)*g + g*(a*H + b*K)) * R := by
  rw [collapse H H g hL hR ho ho' hi hi']
  have hr (u : M) : u*b*H*R = u*R := by
    simpa only [mul_assoc] using congrArg (fun v => u * v) hR'
  simp only [mul_add,add_mul,← mul_assoc,hL',hr]
  abel
end
end QED.ChainPilot.Twin.Ward
end
