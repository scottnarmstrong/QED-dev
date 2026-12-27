/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A double-longitudinal identity on the actual complex propagators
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

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

/-- The three denominators on either side of the external probe. -/
structure Clear (m : ℝ) (p : Vec) (k l : CVec) : Prop where
  first : denC m 0 (cv p+k) ≠ 0
  second : denC m 0 (cv p+l) ≠ 0
  both : denC m 0 (cv p+l+k) ≠ 0

/-- Sum the two labellings of the six open words at fixed probe. -/
def common (m : ℝ) (p' p : Vec) (k l : CVec) (x X y Y g : Mat) :=
  twelve x X y Y g (S m (cv p+k)) (S m (cv p'+k)) (S m (cv p+l)) (S m (cv p'+l))
    (S m (cv p+l+k)) (S m (cv p'+l+k))

def long (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  common m p' p k l (slashC k) (slashC k) (slashC l) (slashC l) (gamma μ)

/-- Odd in the free momentum `k`. The shifted propagators depend only on `l`. -/
def free (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  slashC k * S m (cv p'+l) * gamma μ + gamma μ * (S m (cv p+l) * slashC k)

theorem projected (hm : m ≠ 0) (hp : QED.Minkowski.dot p p = -m^2)
    (hp' : QED.Minkowski.dot p' p' = -m^2)
    (hq : 0 < QED.Minkowski.dot (p'-p) (p'-p))
    (ha : Clear m p k l) (hb : Clear m p' k l) :
    pauliNum m p' p (long m p' p k l) =
      pauliNum m p' p (free m p' p k l) + pauliNum m p' p (free m p' p l k) := by
  have h := gap hb.second hb.both
  have j := gap ha.second ha.both
  have e : pauliNum m p' p (long m p' p k l) =
      pauliNum m p' p (fun μ => gamma μ + (free m p' p k l μ + free m p' p l k μ)) := by
    apply pauliNum_congr_sandwich
    intro μ
    unfold long common
    rw [both (gamma μ) (external hp' hb.first).1 (external hp ha.first).2
      (external hp' hb.second).1 (external hp ha.second).2 h.1 h.2 j.1 j.2]
    simp only [free,Matrix.add_mul,Matrix.mul_add]
    abel
  rw [e,PauliZeroLimit.pauliNum_add,pauliNum_gamma hm hp' hp hq,zero_add,
      PauliZeroLimit.pauliNum_add]
end
end QED.ChainPilot.Twin.Ward
end
