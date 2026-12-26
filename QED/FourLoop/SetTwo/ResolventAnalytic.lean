/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ResolventMixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Holomorphy of unrestricted spectral mixtures with integrable real weights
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

theorem mix_factor (P : Params) (μ : Measure Ω) (w u : Ω → ℝ) (r j : ℕ) :
    mix P μ w u r j = fun z => z^j * mix P μ w u r 0 z := by
  funext z
  rw [mix,mix,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun t => by simp only [pow_zero,one_mul,Complex.real_smul]; ring

theorem mix_analytic (hp : Regulated P) (hw : Integrable w μ) (hu : Measurable u)
    (r j : ℕ) : AnalyticOnNhd ℂ (mix P μ w u r j) (zone P) := by
  rw [mix_factor]
  refine (analyticOnNhd_id.pow j).mul ?_
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated
    (QED.ChainPilot.Dispersion.Continuation.opened _) (fun z _ => measurable_section hw hu P r 0 z)
    ?_ ?_
  · refine .of_forall fun t z hz => ?_
    simp only [pow_zero,one_mul,Complex.real_smul,K]
    exact analyticAt_const.mul ((analyticAt_const.div
      (analyticAt_id.add analyticAt_const) (nz hp (le_max_left _ _) hz)).pow r)
  intro z hz
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp
    ((QED.ChainPilot.Dispersion.Continuation.opened _).mem_nhds hz)
  refine ⟨a,ha,_,hw.norm.mul_const (4^r),fun ζ hζ => .of_forall fun t => ?_⟩
  rw [pow_zero,one_mul,norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (bound hp (le_max_left _ _) (hb hζ)) r) (norm_nonneg _)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
end
