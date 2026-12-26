/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventRealAxis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extract the real component of a spectral line with arbitrary complex scale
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

theorem projected (hp : Regulated P) (d : Density (Tube.Second.threshold P) μ)
    (c : ℂ) (r j : ℕ) (hy : 0 < y) :
    mix P μ (weight d c r) (mass d) r j y =
      (((c * ((y:ℂ)^j * Dispersion.Continuation.atom d r y)).re:ℝ):ℂ) := by
  have ht := Tube.Second.threshold_pos hp
  have hz : (y:ℂ) ∈ zone P :=
    Dispersion.Continuation.real ((neg_lt_zero.mpr (sq_pos_of_pos ht)).trans hy)
  let f (t : Ω) := c * ((y:ℂ)^j * Dispersion.Continuation.term d r y t)
  have hf : Integrable f μ :=
    ((section_int d r ht hz).const_mul _).const_mul _
  calc
    _ = ∫ t, ((f t).re:ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [d.lo,d.mem] with t hM hx
      exact re_atom hp d hM hx c r j y
    _ = (((∫ t, f t ∂μ).re:ℝ):ℂ) := by
      exact (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun t => (f t).re)).trans
        (congrArg Complex.ofReal (integral_re hf))
    _ = _ := by simp only [f,Dispersion.Continuation.atom,integral_const_mul]

def Projects (P : Params) (J : Reader) (f : ℂ → ℂ) :=
  ∀ c : ℂ, ∃ g, AnalyticOnNhd ℂ g (zone P) ∧ Killed P J g ∧
    ∀ s : ℝ, 0 < s → g s = (((c*f s).re:ℝ):ℂ)

theorem projects_line (hp : Regulated P) (hj : Vanishes P J)
    (d : Density (Tube.Second.threshold P) μ) (r : ℕ) (h : j ≤ 1) :
    Projects P J (fun z => z^j * Dispersion.Continuation.atom d r z) := by
  intro c
  have hw := int_weight (Tube.Second.threshold_pos hp) d c r
  have hu := measurable_mass d
  have ha := mix_analytic hp hw hu r j
  exact ⟨_,ha,kill_mixture hp hj h hw hu ha (r := r) (fun _ _ => rfl),
    fun _ hy => projected hp d c r j hy⟩
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
