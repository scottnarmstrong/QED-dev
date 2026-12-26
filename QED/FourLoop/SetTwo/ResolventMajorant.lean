/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A mass-independent envelope for the discrete approximations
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


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {w u : Ω → ℝ} {j : ℕ}

theorem mono_norm (hp : Regulated P) (ha : floorMass P ≤ a) (hj : j ≤ 1)
    (r : ℕ) (hz : z ∈ zone P) : ‖z^j * K a z ^ r‖ ≤ (1+‖z‖)*4^r := by
  rw [norm_mul,norm_pow,norm_pow]
  have l : ‖z‖^j ≤ 1 + ‖z‖ := by
    interval_cases j
    · simp
    · simp
  exact mul_le_mul l (pow_le_pow_left₀ (norm_nonneg _) (bound hp ha hz) r) (by positivity)
    (by positivity)

theorem dom (hp : Regulated P) (hj : j ≤ 1) (r : ℕ)
    (hz : z ∈ zone P) (a b : ℝ) :
    ‖b • (z^j * K (max (floorMass P) a) z ^ r)‖ ≤ ‖b‖ * ((1+‖z‖)*4^r) := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (mono_norm hp (le_max_left _ _) hj r hz) (norm_nonneg _)

theorem test_mix (hp : Regulated P) (hj : j ≤ 1) (hw : Integrable w μ)
    (hc : ContinuousOn f (zone P)) (he : EqOn f (mix P μ w u r j) (zone P)) :
    Test P ((∫ t, ‖w t‖ ∂μ) * 4 ^ r) f := by
  refine ⟨mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity),hc,fun z hz => ?_⟩
  rw [he hz,mix]
  have h := norm_integral_le_of_norm_le (hw.norm.mul_const ((1+‖z‖)*4^r))
    (.of_forall fun t => dom hp hj r hz (u t) (w t))
  rw [integral_mul_const] at h
  exact h.trans_eq (by ring)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
