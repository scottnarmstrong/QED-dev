/-
Released under Apache 2.0.
Proof uses the reflection calculations of QED/GradedProof/VP2TensorForm.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.Roster.SourceScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflection constraints at the origin and on the standard null direction
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Source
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
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.GradedProof QED.GradedProof.GEx2 QED.TwoLoop.ReflCovariance
variable {k : ℕ} {s a c b : ℝ}
open SE2 (nullVec dot_nullVec reflect_sub_self)
open VP2 (TCov rAct rAct_of_eq cov_fix)
variable {w : Vec → Idx → Idx → ℂ} {r : ℝ}

/-- If the transverse entry vanishes at this point, the little group forces
the longitudinal block to have four equal entries. No transversality
assumption off the light cone is being made. -/
theorem canonical (hw : TCov r w) (hc : -r^2 < dot p p)
    (h1 : p 0 = p 1) (h2 : p 2 = 0) (h3 : p 3 = 0) (h22 : w p 2 2 = 0) :
    w p = fun μ ν => w p 0 0 * ((nullVec μ * nullVec ν : ℝ):ℂ) := by
  have z : ∀ μ ν : Idx, ((μ = 2 ∧ ν ≠ 2) ∨ (μ ≠ 2 ∧ ν = 2)) ∨
      ((μ = 3 ∧ ν ≠ 3) ∨ (μ ≠ 3 ∧ ν = 3)) → w p μ ν = 0 := by
    intro μ ν h
    rcases h with h|h
    · exact VP2.eq_zero_of_flip hw 2 h2 hc h
    · exact VP2.eq_zero_of_flip hw 3 h3 hc h
  have h33 : w p 3 3 = 0 := by
    have hx := cov_fix hw (a:=![0,0,1,-1]) (by norm_num [dot_eq]) (by simp [dot_eq,h2,h3]) hc 3 3
    rw [rAct_of_eq VP2.rm_23] at hx
    simpa [Fin.sum_univ_four,h22] using hx
  have hh := cov_fix hw (a:=![1,1,1,0]) (by norm_num [dot_eq]) (by simp [dot_eq,h1,h2]) hc
  have xa := hh 2 0
  have xb := hh 0 2
  have xc := hh 2 2
  rw [rAct_of_eq VP2.rm_111] at xa xb xc
  simp [Fin.sum_univ_four,z,h22] at xa xb xc
  have ha : w p 1 0 = w p 0 0 := by linear_combination (xa - xc) / 2
  have hb : w p 0 1 = w p 0 0 := by linear_combination (xb - xc) / 2
  have hd : w p 1 1 = w p 0 0 := by linear_combination ha + hb - xc / 4
  funext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [nullVec,z,h22,h33,ha,hb,hd]

end
end QED.PowerCounting.Source
end
