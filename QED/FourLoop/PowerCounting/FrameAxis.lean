/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameContinue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed real prescription with complex endpoint exactly zero
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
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
open QED.TwoLoop.Bridge
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : FermionVertex κ → Idx) (lor : PhotonSlot κ → Idx)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (w : Line C → CVec)

def axis (k : CVec) (t : ℝ) : Vec := fun i => (k i).re + t * (k i).im
def liftAxis (k : CVec) (z : ℂ) : CVec := fun i => (k i).re + z * (k i).im
def prescriptionAt (t : ℝ) := 1 + t^2

theorem prescription_pos (t : ℝ) : 0 < prescriptionAt t := by
  unfold prescriptionAt
  positivity

theorem diff_axis (k : CVec) : Differentiable ℂ (liftAxis k) := by
  apply differentiable_pi.mpr
  intro i
  exact (differentiable_const _).add (differentiable_id.mul_const _)

theorem axis_real (k : CVec) (t : ℝ) : liftAxis k t = cv (axis k t) := by
  ext i
  simp only [liftAxis,axis,cv,ofReal_add,ofReal_mul]

theorem axis_end (k : CVec) : liftAxis k I = k := by
  funext i
  exact (mul_comm I _ ▸ re_add_im (k i) : (↑(k i).re : ℂ) + I * ↑(k i).im = k i)

theorem axis_entire (k : CVec) {f : CVec → ℂ} (hf : Differentiable ℂ f) :
    Continues (fun t => f (cv (axis k t))) (f k) := by
  apply Continues.entire (hf.comp (diff_axis k))
  · intro t
    rw [Function.comp_apply,axis_real]
  · rw [Function.comp_apply,axis_end]

theorem axis_den (d : ℝ) (k : CVec) (m : ℝ) :
    Continues (fun t => denC m (d * prescriptionAt t) (cv (axis k t))) (denC m 0 k) := by
  let u := fun z => dotC (liftAxis k z) (liftAxis k z) + (m:ℂ)^2 - ((d:ℂ)*(1+z^2))*I
  have hu : Differentiable ℂ u :=
    ((differentiable_dotC.comp (diff_axis k)).add_const _).sub
      ((differentiable_const _).mul ((differentiable_const _).add (differentiable_id.pow 2)) |>.mul_const _)
  apply Continues.entire hu
  · intro t
    simp only [u,axis_real,denC,prescriptionAt,ofReal_add,ofReal_one,ofReal_pow,ofReal_mul]
  · simp [u,axis_end,I_sq,denC]

theorem axis_inv {d : ℝ} (hd : d ≠ 0) (k : CVec) {m : ℝ} (h : denC m 0 k ≠ 0) :
    Continues (fun t => (denC m (d * prescriptionAt t) (cv (axis k t)))⁻¹) (denC m 0 k)⁻¹ := by
  apply (axis_den d k m).inv _ h
  intro t
  rw [denC_cv]
  exact propDenom_ne_zero (mul_ne_zero hd (prescription_pos t).ne') _

theorem axis_list {d : ℝ} (hd : d ≠ 0) (k : CVec) {l : List ℝ} (h : ∀ m ∈ l, denC m 0 k ≠ 0) :
    Continues (fun t => dProd (d * prescriptionAt t) l (axis k t)) (dProdC 0 l k) := by
  simp_rw [← dProdC_cv]
  induction l with
  | nil => exact Continues.const _
  | cons m l ih =>
    exact (axis_inv hd k (h m (by simp))).mul (ih fun n hn => h n (by simp [hn]))

end
end QED.PowerCounting.Frame
end
