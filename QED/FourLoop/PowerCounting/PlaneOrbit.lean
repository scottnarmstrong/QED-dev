/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An arbitrary Lorentz frame gives the same integral near zero external momenta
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
variable {v : Vec}

theorem terminal {J : Mat → ℂ} (hj : Reparam L J) (h : IsSpinLift M S T)
    (hv : dot v v = -1) (hn : v 0 ≤ 0) (hm : v = M *ᵥ time ∨ v = -(M *ᵥ time)) :
    J (family v 1) = J (cm M * diag) := by
  let B := mirror v 1 * M
  have hb : Orth B := by
    intro p q
    rw [show B = mirror v 1 * M from rfl,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      mirror_orth hv hn,h.dot_mulVec]
  have hd : |B.det| = 1 := by
    rw [show B = mirror v 1 * M from rfl,Matrix.det_mul,abs_mul,mirror_det hv hn,abs_det h,one_mul]
  have he := commutes hb (mirror_time hv hn hm)
  rw [← real_invariant hj (family v 1) hd,family,Matrix.mul_assoc,← he,
    ← Matrix.mul_assoc,← cm_mul]
  unfold B
  rw [← Matrix.mul_assoc,mirror_sq hv hn,Matrix.one_mul]

theorem initial {J : Mat → ℂ} (hj : Reparam L J)
    (hv : dot v v = -1) (hn : v 0 ≤ 0) : J (family v 0) = J diag := by
  rw [family,commutes (mirror_orth hv hn 0) (.inr start)]
  exact real_invariant hj _ (mirror_det hv hn 0)

theorem same_frame {J : Mat → ℂ} (hj : Reparam L J) (h : IsSpinLift M S T)
    (hv : dot v v = -1) (hn : v 0 ≤ 0) (hm : v = M *ᵥ time ∨ v = -(M *ᵥ time))
    (hc : ∀ s, ∀ᶠ W in 𝓝 (1:Mat), W.det^L * J (family v s * W) = J (family v s)) :
    J (cm M * diag) = J diag := by
  rw [← terminal hj h hv hn hm,← initial hj hv hn]
  exact along_path (continuous_family hv hn) (family_ne hv hn)
    (fun s t => (family_sq hv hn s).trans (family_sq hv hn t).symm) hc 1 0

theorem orbit (hp : Regulated P) (hc : External C)
    (h : IsSpinLift M S T) {Q : ℝ → Line C → Vec}
    (hQ : ContinuousAt Q 0) (hz : Q 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (D : Ct) (g : Grading κ) (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (e : Pins nf na),
      value P (flavors P) D g pIn qIn (Q t) e (cm M * diag) =
      value P (flavors P) D g pIn qIn (Q t) e diag := by
  obtain ⟨v,hv,hn,hm⟩ := direction (spin_orth h)
  have hg (s) : Good P (flavors P) (Q 0) (family v s) := by
    rw [hz]
    exact good_frame P hp C (mirror_orth hv hn s)
  filter_upwards [along_compact (continuous_family hv hn) hQ hg] with t ht
  intro D g pIn qIn e
  apply same_frame (real_change _ _ _ _ _ _ _ _) h hv hn hm
  exact fun s => change D g pIn qIn hc (moments hp.ha hp.hb) (ht s) e

end
end QED.PowerCounting.Plane
end
