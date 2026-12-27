/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common reference mass in any order
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

theorem split (h : Regular R) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    locus R a t - locus R a b = locus R b t := by
  let u := min a (min b t)
  have hu : 0 < u := lt_min ha (lt_min hb ht)
  have ua : u ≤ a := min_le_left ..
  have ub : u ≤ b := le_trans (min_le_right ..) (min_le_left ..)
  have ut : u ≤ t := le_trans (min_le_right ..) (min_le_right ..)
  have hz {p q : ℝ} (hp : u ≤ p) (hq : u ≤ q) :=
    Height.locus_split OrderNine.unit h.decay.choose_spec hu hp hq
  rw [← hz ua ut,← hz ua ub,← hz ub ut]
  ring

theorem refl (h : Regular R) (ha : 0 < a) : locus R a a = 0 :=
  (split h ha ha ha).symm.trans (sub_self _)

theorem reverse (h : Regular R) (ha : 0 < a) (hb : 0 < b) :
    locus R a b = -locus R b a := by
  rw [← split h ha hb ha,refl h ha]
  ring

def width := 4 * |Height.allowance|

theorem width_nn : 0 ≤ width := by unfold width;positivity
end
end QED.ChainPilot.Twin.Line
end
