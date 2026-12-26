/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctProject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bring the symmetric zero-transfer limit inside the two spectral integrals
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB

open Metric
variable {v : ℝ × ℝ}

theorem pointwise (hp : Regulated P) (D : Ct) :
    ∀ᵐ v ∂square, Tendsto (fun u => divided P D u v) (𝓝[≠] 0) (𝓝 (response P D v)) := by
  filter_upwards [QFT.Corner.both] with v h
  exact (converge hp D (permit hp h)).const_mul _

theorem measurable (hp : Physical P) (hd : OrderNine.lower P D) :
    AEStronglyMeasurable (response P D) square := by
  classical
  let f (u : ℝ) := if Integrable (divided P D u) square then divided P D u else 0
  have h (u : ℝ) : AEStronglyMeasurable (f u) square := by
    unfold f
    split
    · exact Integrable.aestronglyMeasurable (by assumption)
    · exact aestronglyMeasurable_zero
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) h ?_
  filter_upwards [pointwise hp.toRegulated D] with v hv
  refine hv.congr' ?_
  filter_upwards [divide hp hd] with u hu
  simp only [f,ite_eq_left hu.1]

theorem pauli (hp : Physical P) (hd : OrderNine.lower P D) :
    Integrable (response P D) square ∧
    PiecePauli P.m (result P D) (∫ v, response P D v ∂square) := by
  obtain ⟨B,_,hb⟩ := bounded hp.toRegulated D
  have hi := (integrable hp.toRegulated).norm.mul_const B
  have h {u : ℝ} (hu : ∀ T, allowed P T → ‖quotient P D u T‖ ≤ B)
      {v : ℝ × ℝ} (hv : v.1 ∈ J ∧ v.2 ∈ J) :
      ‖divided P D u v‖ ≤ ‖weight P v‖ * B := by
    rw [divided,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hu _ (permit hp.toRegulated hv)) (norm_nonneg _)
  have hpw := pointwise hp.toRegulated D
  have hdiv := divide hp hd
  constructor
  · refine hi.mono' (measurable hp hd) ?_
    filter_upwards [hpw,QFT.Corner.both] with v h₁ hv
    exact le_of_tendsto h₁.norm (hb.mono fun _ hu => h hu hv)
  · have hl := tendsto_integral_filter_of_dominated_convergence _
      (hdiv.mono fun _ hu => hu.1.aestronglyMeasurable)
      (hb.mono fun _ hu => QFT.Corner.both.mono fun _ hv => h hu hv) hi hpw
    exact hl.congr' (hdiv.mono fun _ hu => hu.2.symm)
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end
