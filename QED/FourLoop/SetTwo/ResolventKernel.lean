/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniformly bounded normalized resolvents on the common complex domain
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


def K (a : ℝ) (z : ℂ) := (a:ℂ) / (z+a)

theorem pos (hp : Regulated P) (ha : floorMass P ≤ a) : 0 < a :=
  lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos (Tube.Second.threshold_pos hp))) ha

theorem nz (hp : Regulated P) (ha : floorMass P ≤ a)
    (hz : z ∈ zone P) : z+(a:ℂ) ≠ 0 :=
  norm_pos_iff.mp ((div_pos (pos hp ha) (by norm_num : (0:ℝ) < 4)).trans_le (away_add ha hz))

theorem bound (hp : Regulated P) (ha : floorMass P ≤ a)
    (hz : z ∈ zone P) : ‖K a z‖ ≤ 4 := by
  rw [K,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (pos hp ha)]
  exact (div_le_iff₀ (norm_pos_iff.mpr (nz hp ha hz))).mpr (by linarith [away_add ha hz])

theorem cont (hp : Regulated P) (ha : floorMass P ≤ a) : ContinuousOn (K a) (zone P) :=
  continuousOn_const.div (continuousOn_id.add continuousOn_const) fun _ => nz hp ha

theorem cont_mass (hp : Regulated P) (ha : floorMass P ≤ a)
    (hz : z ∈ zone P) : ContinuousAt (fun b => K b z) a :=
  continuous_ofReal.continuousAt.div (continuousAt_const.add continuous_ofReal.continuousAt)
    (nz hp ha hz)

theorem kill_one (hj : Vanishes P J) : Killed P J (fun _ => 1) :=
  ⟨Fits.constant P 1,hj.const⟩

theorem kill (hp : Regulated P) (hj : Vanishes P J) (ha : floorMass P ≤ a) :
    Killed P J (K a) := by
  have hs : Killed P J (simple a) := ⟨fit_pole hp ha,hj.poles a ha⟩
  refine ((kill_one hj).sub hj.toRule hs).same hj.toRule ?_
  intro z hz
  dsimp [K,simple]
  have := nz hp ha hz
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
