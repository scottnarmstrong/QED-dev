/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The simple-pole tests determine all higher powers
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

variable {F G J : Reader}


theorem mixed (hp : Regulated P) (hj : Vanishes P J) (ha : floorMass P ≤ a)
    (r : ℕ) : ∀ b, a < b → Killed P J (pair a b r) := by
  induction r with
  | zero =>
    intro b hab
    rw [show pair a b 0 = K b by funext z; simp [pair]]
    exact kill hp hj (ha.trans hab.le)
  | succ r ih =>
    intro b hab
    have hd := kill_diag hp hj.toRule ha ih
    have hs := (hd.scale hj.toRule b).sub hj.toRule
      ((ih b hab).scale hj.toRule a)
    exact (hs.scale hj.toRule (b-a)⁻¹).same hj.toRule fun _ =>
      partial_pair hp ha hab r

theorem power (hp : Regulated P) (hj : Vanishes P J) (ha : floorMass P ≤ a)
    (r : ℕ) : Killed P J (fun z => K a z ^ r) := by
  cases r with
  | zero => simpa using kill_one hj
  | succ r =>
    simp only [pow_succ]
    exact kill_diag hp hj.toRule ha (mixed hp hj ha r)

theorem times (hp : Regulated P) (hj : Vanishes P J) (ha : floorMass P ≤ a)
    (r : ℕ) : Killed P J (fun z => z * K a z ^ (r+1)) := by
  have hs := (power hp hj ha r).sub hj.toRule (power hp hj ha (r+1))
  refine (hs.scale hj.toRule a).same hj.toRule ?_
  intro z hz
  simp only [pow_succ]
  generalize K a z ^ r = q
  have := nz hp ha hz
  unfold K
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
