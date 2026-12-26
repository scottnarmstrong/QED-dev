/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventAnalytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transform a spectral atom to its real resolvent weights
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

open QED.ChainPilot.Dispersion (Density)
open QED.ChainPilot.Dispersion.Continuation (atom term pole analytic zero_integrable section_int quarter)
open QED.ChainPilot.Spectral (b_pos)
variable {M y : ℝ} {c : ℂ}

def mass (d : Density m μ) (t : Ω) := d.M t ^ 2 / Spectral.B (d.x t)

def weight (d : Density m μ) (c : ℂ) (r : ℕ) (t : Ω) :=
  (c * d.w 0 t).re / (d.M t ^ 2)^r

theorem measurable_mass (d : Density m μ) : Measurable (mass d) := by
  have hm := d.mass
  have hx := d.arg
  unfold mass Spectral.B
  fun_prop

theorem admissible (hp : Regulated P) (hM : Tube.Second.threshold P ≤ M)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    floorMass P ≤ M^2 / Spectral.B x := by
  rw [le_div_iff₀ (b_pos hx),floorMass]
  have h := mul_le_mul_of_nonneg_left (quarter hx)
    (show 0 ≤ 4*Tube.Second.threshold P ^ 2 by positivity)
  linarith [pow_le_pow_left₀ (Tube.Second.threshold_pos hp).le hM 2]

theorem int_weight (hm : 0 < m) (d : Density m μ) (c : ℂ) (r : ℕ) :
    Integrable (weight d c r) μ := by
  have hr : Integrable (fun t => (c*d.w 0 t).re) μ := ((zero_integrable d).const_mul c).re
  refine (hr.norm.div_const ((m^2)^r)).mono' ?_ ?_
  · unfold weight
    simp only [div_eq_mul_inv]
    have := d.mass
    exact hr.aestronglyMeasurable.mul
      (show Measurable (fun t => ((d.M t ^ 2) ^ r)⁻¹) by fun_prop).aestronglyMeasurable
  filter_upwards [d.lo] with t ht
  have hh := hm.trans_le ht
  rw [weight,norm_div,Real.norm_of_nonneg (show 0 ≤ (d.M t ^ 2)^r by positivity)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hm.le ht 2) r)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
