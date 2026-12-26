/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlanePencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local contour change theorem with the exact complex Jacobian
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {F : Type} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {q : Line C → Vec} {A : ℂ → Mat}
variable (D g)
variable (α β : Wick.FermionVertex κ → Idx) (lor : Wick.PhotonSlot κ → Idx)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec)

theorem from_real {f : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 2)) (he : ∀ᶠ t : ℝ in 𝓝 0, f t = c) :
    f I = c := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0:ℝ):ℂ)) :=
    continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      fun _ h => ofReal_injective.ne h
  have hh : ∃ᶠ z in 𝓝[≠] ((0:ℝ):ℂ), f z = c :=
    ht.frequently (he.filter_mono nhdsWithin_le_nhds).frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq (g:=fun _ => c)
    (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected
    (by simp) hh (by simp [mem_ball])

variable {J : Mat → ℂ}

theorem Reparam.real (h : Reparam L J) (U : Mat) (hM : 0 < M.det) :
    (cm M).det^L * J (U * cm M) = J U := by
  rw [h U M hM.ne',det_cm,abs_of_pos hM,Complex.real_smul,ofReal_inv,ofReal_pow]
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (ofReal_ne_zero.mpr hM.ne')) _

theorem Reparam.change (h : Reparam L J) (hr : ∀ᶠ V in 𝓝 U, AnalyticLines J V) :
    ∀ᶠ W in 𝓝 (1:Mat), W.det^L * J (U * W) = J U := by
  filter_upwards [pencil_near hr,positive_near] with W hW hp
  let f (z : ℂ) := (pencil W z).det^L * J (U * pencil W z)
  have hf : AnalyticOnNhd ℂ f (ball 0 2) := by
    intro z hz
    have ha := hW z (ball_subset_closedBall hz)
    exact (((pencil_entire W).det.analyticAt z).pow _).mul
      (ha _ ((pencil_entire W).left U) z rfl)
  have he : ∀ᶠ t : ℝ in 𝓝 0, f t = J U := by
    filter_upwards [hp] with t ht
    unfold f
    rw [pencil_real]
    exact h.real U ht
  simpa only [f,pencil_end] using from_real hf he

theorem change [Fintype F] (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (ht : Good P Φ q U) (e : Pins nf na) :
    ∀ᶠ W in 𝓝 (1:Mat),
      W.det^(n C) * value P Φ D g pIn qIn q e (U * W) = value P Φ D g pIn qIn q e U := by
  apply (real_change D g pIn qIn P Φ q e).change
  exact ht.near.mono fun _ h => analytic_value D g pIn qIn hc hv h e

end
end QED.PowerCounting.Plane
end
