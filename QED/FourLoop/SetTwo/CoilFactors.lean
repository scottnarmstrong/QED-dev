/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedPack
public import QED.FourLoop.PowerCounting.DetourLimit
public import QED.FourLoop.PowerCounting.PolarLift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The continued electron, photon and counterterm factors
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil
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

open QED.PowerCounting.Polarization (kinetic slash_diff continue_sub)
open QED.TwoLoop.Bridge
variable (P : Params) (D : Ct) (f : Fields) (k : CVec) (i j : Id)

def electron (m : ℝ) (k : CVec) (i j : Id) := (1/I) * epC m 0 k i j

def wire (P : Params) (k : CVec) (i j : Id) := (1/I) * phC P.mγ P.Λ 0 k i j

def localCT (P : Params) (D : Ct) (g : ℕ) (k : CVec) (a : Duo) :=
  -(I/2) * (((P.e^(2*(g+1))*D.d₃ g : ℝ):ℂ) *
    (dotC k k * (Minkowski.metric a.1 a.2 : ℂ) - k a.1 * k a.2))

theorem kinetic_lift :
    Continues (fun z => -I * fermionCtMatrix (P.e^2 * D.d₂ f 0) (P.e^2 * D.dm f 0)
      ((flavors P).mass f) (Frame.axis k z) i j) (kinetic P D f k i j) := by
  have h : Differentiable ℂ (fun v : CVec => kinetic P D f v i j) := by
    simp only [kinetic,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact (differentiable_const _).mul (((differentiable_const _).mul (slash_diff i j)).add_const _)
  simpa only [kinetic,slashC_cv,fermionCtMatrix,Matrix.smul_apply,smul_eq_mul] using axis_entire k h

theorem ct_lift (g : ℕ) (a : Duo) :
    Continues (fun z => Mixed.ctTerm P D g (Frame.axis k z) a) (localCT P D g k a) := by
  have h : Differentiable ℂ (fun v : CVec => localCT P D g v a) := by
    have he (m : Id) : Differentiable ℂ (fun v : CVec => v m) := differentiable_apply _
    exact (differentiable_const _).mul ((differentiable_const _).mul
      ((differentiable_dotC.mul_const _).sub ((he a.1).mul (he a.2))))
  simpa only [localCT,Mixed.ctTerm,photonCtFactor,dotC_cv,ofReal_mul,ofReal_sub,cv] using axis_entire k h

theorem electron_lift {m : ℝ} (h : denC m 0 k ≠ 0) :
    Continues (fun z => (1/I) * electronPropagator m (1*prescriptionAt z) (Frame.axis k z) i j)
      (electron m k i j) := by
  simp_rw [← epC_cv]
  simp only [electron,epC,Matrix.smul_apply,smul_eq_mul]
  apply (Continues.const _).mul
  apply (axis_inv one_ne_zero k h).mul
  refine axis_entire k (f:=fun v => numC m v i j) ?_
  exact (differentiable_const _).sub (slash_diff i j)

def Free (P : Params) (k : CVec) := denC P.mγ 0 k ≠ 0 ∧ denC P.Λ 0 k ≠ 0

theorem wire_lift (h : Free P k) :
    Continues (fun z => Mixed.light {P with ε := 1*prescriptionAt z} (Frame.axis k z) i j)
      (wire P k i j) := by
  simp only [Mixed.light,← phC_cv]
  exact (Continues.const _).mul ((Continues.const _).mul
    (continue_sub (axis_inv one_ne_zero _ h.1) (axis_inv one_ne_zero _ h.2)))
end
end QED.ChainPilot.Marked.Coil
end
