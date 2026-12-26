/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalAxis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covariance data for the residual one-electron term
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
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
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}

def lines (d : Fin 2) : Fin 9 → LineKind :=
  ![if d = 0 then .inn else .out,.pho,.pho,.pho,.pho,.pho,.aux,.aux,.aux]

def labels (P : Params) (T : ℝ) : Fin 9 → ℝ :=
  ![P.m,P.mγ,P.Λ,P.mγ,P.Λ,Drive.mass P T,P.m,P.m,P.m]

def cloud (P : Params) (T : ℝ) (ε : ℝ) (k : Vec) :=
  phDen P ε k * (propDenom (Drive.mass P T) ε k)⁻¹

def light (P : Params) (T : ℝ) (d : Fin 2) (p' p : Vec) : Field :=
  fun ε k => (propDenom P.m ε (side d p' p + k))⁻¹ * cloud P T ε k

theorem electrons (P : Params) (T : ℝ) (d : Fin 2) (i : Fin 9)
    (h : lines d i ≠ .pho) : labels P T i ^ 2 = P.m ^ 2 := by
  fin_cases i <;> first | rfl | exact False.elim (h rfl)

theorem photons (hp : Regulated P) (ht : Photon.admits P T) (d : Fin 2) (i : Fin 9)
    (h : lines d i = .pho) : low P T ^ 2 ≤ labels P T i ^ 2 := by
  apply pow_le_pow_left₀ (low_pos hp ht).le
  fin_cases i
  · fin_cases d <;> contradiction
  · exact low_le P T 0
  · exact low_le P T 1
  · exact low_le P T 2
  · exact low_le P T 3
  · exact low_le P T 4
  all_goals contradiction

theorem crit (d : Fin 2) : QED.Integration.TwoLoop.IntNoSubdivergenceRefined 2
    {0,1,2,3} fun i => (lines d i).dir := by
  have he : (fun i => (lines d i).dir) = fun i => (kindsD3 i).dir := by
    funext i
    fin_cases d <;> fin_cases i <;> rfl
  rw [he]
  exact intNoSubdivergenceRefined_kindsD3

theorem useful (d : Fin 2) :
    ∀ e ∈ ({0,1,2,3} : Finset (Fin 9)), lines d e ≠ .aux := by
  fin_cases d <;> decide

theorem factor (P : Params) (T : ℝ) (d : Fin 2) (p p' : Vec) (ε : ℝ)
    (ℓ : Fin 2 → Vec) :
    ∏ i, (propDenom (labels P T i) ε ((lines d i).lineMom p p' ℓ))⁻¹ =
      light P T d p' p ε (ℓ 0) * ((propDenom P.m ε (ℓ 1))⁻¹)^3 := by
  fin_cases d <;>
    simp [Fin.prod_univ_succ,labels,lines,LineKind.lineMom,light,cloud,phDen,side] <;> ring

theorem light_int (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) (μ a b : Fin 4)
    (he : 0 < ε) : EFInt (fun k => light P T d p' p ε k * cubic d μ k a b) := by
  have h := jointEnergyFirstIntegrable_affPoly_prod ![side d p' p,0,0,0,0,0]
    ![P.m,P.mγ,P.Λ,P.mγ,P.Λ,Drive.mass P T] he (by simp) (cubic_poly d μ a b)
  apply efInt_of_joint_one
  refine (congrArg (jointEnergyFirstIntegrable 1) (funext fun ℓ => ?_)).mp h
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    zero_add,light,cloud,phDen,add_comm (ℓ 0)]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
