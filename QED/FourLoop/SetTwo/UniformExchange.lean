/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformProject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The II(c) vertex Pauli limit is an absolutely convergent spectral integral
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
variable {T : ℝ} {L : ℕ}
open Metric
open QFT.Corner (square J)
open QED.ChainPilot.Same.Folded (mass pull_null)
open QED.ChainProof.SetCRegDisp (ae_ne_heavy_spectral_mass)

theorem regular (hp : Regulated P) :
    ∀ᵐ v ∂square, Regular P (mass v.1) := by
  have ha := pull_null (ae_ne_heavy_spectral_mass P.m P.mγ)
  have hb := pull_null (ae_ne_heavy_spectral_mass P.m P.Λ)
  filter_upwards [QFT.Corner.both,Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_fst.ae hb] with v hv a b
  exact ⟨Photon.spectral_mass hp hv.1,a.symm,b.symm⟩

theorem pointwise (hp : Physical P) (hd : lower P D) :
    ∀ᵐ v ∂square, Tendsto (fun u => divided P D u v) (𝓝[≠] 0) (𝓝 (response P v)) := by
  filter_upwards [regular hp.toRegulated] with v h
  exact (converge hp hd h).const_mul _

theorem measurable (hp : Physical P) (hd : lower P D) :
    AEStronglyMeasurable (response P) square := by
  classical
  let f (u : ℝ) := if Integrable (divided P D u) square then divided P D u else 0
  have h (u : ℝ) : AEStronglyMeasurable (f u) square := by
    unfold f
    split
    · exact Integrable.aestronglyMeasurable (by assumption)
    · exact aestronglyMeasurable_zero
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) h ?_
  filter_upwards [pointwise hp hd] with v hv
  refine hv.congr' ?_
  filter_upwards [divide hp hd] with u hu
  simp only [f,ite_eq_left hu.1]

theorem exchange (hp : Physical P) (hd : lower P D) :
    Integrable (response P) square ∧
    PiecePauli P.m (result P D) (∫ v, response P v ∂square) := by
  obtain ⟨B,_,hb⟩ := bound hp.toRegulated D
  have hi := (Photon.adjusted_int hp.toRegulated).norm.mul_const B
  have h {u : ℝ} (hu : ∀ T, Photon.admits P T → ‖quotient P D u T‖ ≤ B)
      {v : ℝ × ℝ} (hv : v.1 ∈ J) :
      ‖divided P D u v‖ ≤ ‖Photon.adjusted P v‖ * B := by
    rw [divided,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hu _ (Photon.spectral_mass hp.toRegulated hv)) (norm_nonneg _)
  have hpw := pointwise hp hd
  have hdiv := divide hp hd
  constructor
  · refine hi.mono' (measurable hp hd) ?_
    filter_upwards [hpw,QFT.Corner.both] with v h₁ hv
    exact le_of_tendsto h₁.norm (hb.mono fun _ hu => h hu hv.1)
  · have hl := tendsto_integral_filter_of_dominated_convergence _
      (hdiv.mono fun _ hu => hu.1.aestronglyMeasurable)
      (hb.mono fun _ hu => QFT.Corner.both.mono fun _ hv => h hu hv.1) hi hpw
    exact hl.congr' (hdiv.mono fun _ hu => hu.2.symm)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
