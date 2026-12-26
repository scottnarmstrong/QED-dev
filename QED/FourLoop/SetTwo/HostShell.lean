/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stability of translated tails and the two shell integrals
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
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

variable {Z : ι → ℝ → ℝ}

structure Varies (A : ℝ) (l : Filter ι) (Z : ι → ℝ → ℝ) (R : ℝ → ℝ) : Prop where
  bounded : ∀ᶠ i in l, Envelope (Z i) A
  pointwise : ∀ x, 0 ≤ x → Tendsto (fun i => Z i x) l (𝓝 (R x))

theorem Converges.varies (h : Converges P B l Y f) (hp : Regulated P) :
    Varies (cap P B) l (fun i => radial P (Y i)) (radial P f) := by
  refine ⟨h.bounded.mono fun _ hi => hi.envelope hp,fun x _ => ?_⟩
  exact (((Tendsto.const_mul _ (Complex.continuous_re.continuousAt.tendsto.comp
    (h.pointwise _ (real_mem hp (le_max_right x 0))))).mul_const _).mul_const _)

variable [l.IsCountablyGenerated]

theorem Varies.tail (h : Varies A l Z R) (ha : 0 ≤ a) :
    Tendsto (fun i => photonTail (Z i) a) l (𝓝 (photonTail R a)) := by
  refine tendsto_integral_filter_of_dominated_convergence (major A) ?_ ?_
    (major_int A).integrableOn ?_
  · filter_upwards [h.bounded] with i hi
    exact (hi.tail ha).aestronglyMeasurable
  · filter_upwards [h.bounded] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hi.shift ha (le_of_lt hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h.pointwise _ (add_nonneg ha (le_of_lt hx))

theorem Varies.value (h : Varies A l Z R) (m : ℝ) :
    Tendsto (fun i => seShellVal (Z i) m) l (𝓝 (seShellVal R m)) := by
  simp only [seShellVal,intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => valCost A) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · filter_upwards [h.bounded] with i hi
    exact (hi.val_meas m).aestronglyMeasurable
  · filter_upwards [h.bounded] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hi.val_le m (Ioc_subset_Icc_self hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (h.tail (shellArg_nonneg m (Ioc_subset_Icc_self hx))).const_mul _

theorem Varies.slope (h : Varies A l Z R) (m : ℝ) :
    Tendsto (fun i => seShellSlope (Z i) m) l (𝓝 (seShellSlope R m)) := by
  simp only [seShellSlope,intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => slopeCost m A) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · filter_upwards [h.bounded] with i hi
    exact (hi.slope_meas m).aestronglyMeasurable
  · filter_upwards [h.bounded] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hi.slope_le m (Ioc_subset_Icc_self hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have ha := shellArg_nonneg m (Ioc_subset_Icc_self hx)
    exact ((h.pointwise _ ha).const_mul _).sub ((h.tail ha).const_mul _)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
