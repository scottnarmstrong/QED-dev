/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventMajorant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Approximation of arbitrary real spectral mixtures by finite ones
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

theorem measurable_section (hw : Integrable w μ) (hu : Measurable u) (P : Params)
    (r j : ℕ) (z : ℂ) :
    AEStronglyMeasurable
      (fun t => w t • (z^j * K (max (floorMass P) (u t)) z ^ r)) μ := by
  refine hw.aestronglyMeasurable.smul (Measurable.aestronglyMeasurable ?_)
  unfold K
  fun_prop

theorem approximate (hp : Regulated P) (hj : j ≤ 1)
    (hw : Integrable w μ) (hu : Measurable u) (r : ℕ) (hz : z ∈ zone P) :
    Tendsto (fun n => mix P μ w (hu.stronglyMeasurable.approx n) r j z)
      atTop (𝓝 (mix P μ w u r j z)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖w t‖ * ((1+‖z‖)*4^r))
    (fun n => measurable_section hw (hu.stronglyMeasurable.approx n).measurable P r j z)
    (hw.norm.mul_const _) (fun n => .of_forall fun t => dom hp hj r hz _ _) ?_
  refine .of_forall fun t => ?_
  have ht := (tendsto_const_nhds (x := floorMass P)).max
    (hu.stronglyMeasurable.tendsto_approx t)
  have hs := (cont_mass hp (le_max_left (floorMass P) (u t)) hz).tendsto.comp ht
  exact tendsto_const_nhds.smul (tendsto_const_nhds.mul (hs.pow r))

theorem kill_mixture (hp : Regulated P) (hj : Vanishes P J) (hj' : j ≤ 1)
    (hw : Integrable w μ) (hu : Measurable u) (hc : AnalyticOnNhd ℂ f (zone P))
    (he : EqOn f (mix P μ w u r j) (zone P)) : Killed P J f := by
  let q := hu.stronglyMeasurable.approx
  have h (n : ℕ) := kill_step hp hj hj' hw (q n) r
  refine kill_limit hj.toRule ⟨test_mix hp hj' hw hc.continuousOn he,?_,?_⟩ hc h
  · refine .of_forall fun n => ?_
    obtain ⟨b,hb⟩ := (h n).1.1
    exact test_mix hp hj' hw hb.cont (u := ⇑(q n)) (r := r) (fun _ _ => rfl)
  intro z hz
  rw [he hz]
  exact approximate hp hj' hw hu r hz
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
