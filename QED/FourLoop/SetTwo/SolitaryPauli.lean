/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryProject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Limit at zero momentum transfer with arbitrary uniform fermion coefficients
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.Cubic (charge)
open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open scoped Real

theorem pointwise (hp : Physical P) (_hd : Compatible P D) :
    ∀ᵐ v ∂μ, Tendsto (fun u => divided P (Spectator.offset P D) u v) (𝓝[≠] 0) (𝓝 (response P (Spectator.offset P D) v)) := by
  filter_upwards [inside] with v h
  exact (evaluate hp.toRegulated (Photon.spectral_mass hp.toRegulated h) (Spectator.offset P D)).const_mul _

theorem measurable (hp : Physical P) (hd : Compatible P D) :
    AEStronglyMeasurable (response P (Spectator.offset P D)) μ := by
  classical
  let f (u : ℝ) := if Integrable (divided P (Spectator.offset P D) u) μ then divided P (Spectator.offset P D) u else 0
  have h (u : ℝ) : AEStronglyMeasurable (f u) μ := by
    unfold f
    split
    · exact Integrable.aestronglyMeasurable (by assumption)
    · exact aestronglyMeasurable_zero
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) h ?_
  filter_upwards [pointwise hp hd] with v hv
  refine hv.congr' ?_
  filter_upwards [divide hp hd] with u hu
  simp only [f,ite_eq_left hu.1]

theorem pauli (hp : Physical P) (hd : Compatible P D) :
    Integrable (response P (Spectator.offset P D)) μ ∧
    PiecePauli P.m (result P (Spectator.offset P D)) (∫ v, response P (Spectator.offset P D) v ∂μ) := by
  obtain ⟨B,_,hb⟩ := bound hp.toRegulated (Spectator.offset P D)
  have hi := (weight_int hp.toRegulated).norm.mul_const B
  have h {u : ℝ} (hu : ∀ T, Photon.admits P T → ‖quotient P (Spectator.offset P D) u T‖ ≤ B)
      {v : ℝ} (hv : v ∈ J) :
      ‖divided P (Spectator.offset P D) u v‖ ≤ ‖Photon.Distinct.density P v‖ * B := by
    rw [divided,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hu _ (Photon.spectral_mass hp.toRegulated hv)) (norm_nonneg _)
  have hpw := pointwise hp hd
  have hdiv := divide hp hd
  constructor
  · refine hi.mono' (measurable hp hd) ?_
    filter_upwards [hpw,inside] with v h₁ hv
    exact le_of_tendsto h₁.norm (hb.mono fun _ hu => h hu hv)
  · have hl := tendsto_integral_filter_of_dominated_convergence _
      (hdiv.mono fun _ hu => hu.1.aestronglyMeasurable)
      (hb.mono fun _ hu => inside.mono fun _ hv => h hu hv) hi hpw
    exact hl.congr' (hdiv.mono fun _ hu => hu.2.symm)
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
