/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventInfinity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Resolvent mixtures with finitely many masses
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

def mix (P : Params) (μ : Measure Ω) (w u : Ω → ℝ) (r j : ℕ) (z : ℂ) :=
  ∫ t, w t • (z^j * K (max (floorMass P) (u t)) z ^ r) ∂μ

theorem discretize (μ : Measure Ω) (q : SimpleFunc Ω ℝ) (g : ℝ → ℂ)
    (hw : Integrable w μ) :
    ∫ t, w t • g (q t) ∂μ =
      ∑ a ∈ q.range, (∫ t in q ⁻¹' {a}, w t ∂μ) • g a := by
  classical
  let U (a : ℝ) (t : Ω) := (q ⁻¹' {a}).indicator w t • g a
  have hint (a : ℝ) : Integrable (U a) μ :=
    (hw.indicator (q.measurableSet_fiber a)).smul_const _
  have hf (t : Ω) : w t • g (q t) = ∑ a ∈ q.range, U a t := by
    rw [Finset.sum_eq_single_of_mem (q t) (SimpleFunc.mem_range.mpr ⟨t,rfl⟩)]
    · simp [U]
    · intro a _ ha
      simp [U,Ne.symm ha]
  simp_rw [hf]
  rw [integral_finsetSum _ (fun a _ => hint a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold U
  rw [integral_smul_const,integral_indicator (q.measurableSet_fiber a)]

theorem kill_step (hp : Regulated P) (hj : Vanishes P J) (hj' : j ≤ 1)
    (hw : Integrable w μ) (q : SimpleFunc Ω ℝ) (r : ℕ) :
    Killed P J (mix P μ w q r j) := by
  let g (a : ℝ) (z : ℂ) := (↑(∫ t in q ⁻¹' {a}, w t ∂μ) : ℂ) *
    (z ^ j * K (max (floorMass P) a) z ^ r)
  have h : ∀ a ∈ q.range, Killed P J (g a) := fun a _ =>
    (monomial hp hj (le_max_left _ a) r hj').scale hj.toRule _
  refine (kill_sum hj.toRule q.range g h).same hj.toRule ?_
  intro z _
  simp only [mix]
  rw [discretize μ q (fun a => z^j * K (max (floorMass P) a) z ^ r) hw]
  simp only [g,Complex.real_smul]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
