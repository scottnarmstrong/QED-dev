/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The cubic Ward remainder transforms as a vector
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

def cubic (d : Fin 2) (μ : Fin 4) (k : Vec) : M4 :=
  (Minkowski.dot k k : ℂ) • axis d k μ

theorem linear (d : Fin 2) (μ a b : Fin 4) :
    AffPoly 1 fun k => axis d k μ a b := by
  let c (ν : Fin 4) : ℂ :=
    (if d = 0 then gamma μ * gamma ν else gamma ν * gamma μ) a b
  have h := AffPoly.aff 0 (form c)
  refine (congrArg (AffPoly 1) (funext fun k => ?_)).mp h
  calc
    _ = affN 0 (form c) k := by simp only [affN,mul_comm]
    _ = _ := by
      rw [← lower_eq]
      unfold axis c slash
      split <;> simp_all only [Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,
        Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem cubic_poly (d : Fin 2) (μ a b : Fin 4) :
    AffPoly 4 fun k => cubic d μ k a b := by
  have hd := AffPoly.dot 1 0
  simp only [one_smul, add_zero] at hd
  exact (hd.mul (linear d μ a b)).mono (by decide)

theorem cubic_map {L : Matrix (Fin 4) (Fin 4) ℝ} {S U : M4}
    (h : IsSpinLift L S U) (d : Fin 2) (μ : Fin 4) (k : Vec) :
    S * cubic d μ (L.mulVec k) * U = vecAct L (fun ν => cubic d ν k) μ := by
  simp only [cubic, axis, h.dot_mulVec, Matrix.mul_smul,Matrix.smul_mul,vecAct]
  split <;> simp_all only [h.mul_mul_mul,h.mul_slash_mul,h.mul_gamma_mul,
    Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  all_goals exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
