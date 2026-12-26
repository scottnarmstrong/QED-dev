/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polynomial costs of electron, counterterm and transverse photon numerators
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

namespace Growth
variable {d : ℕ} {F G : CVec → ℂ}

theorem sub (h : Growth d F) (k : Growth d G) :
    Growth d (fun w => F w - G w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scalar (-1))

theorem sum {F : ι → CVec → ℂ} (h : ∀ i, Growth d (F i)) :
    Growth d (fun w => ∑ i, F i w) := by
  choose C hC hF using fun i => (h i).price
  refine ⟨Differentiable.fun_sum fun i _ => (h i).diff,
    ∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun w => ?_⟩
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hF i w))

theorem slash (a b : Id) : Growth 1 (fun w => slashC w a b) := by
  simp only [slashC,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine sum (F:=fun i w => (∑ j, (QED.Minkowski.metric i j:ℂ) * w j) * gamma i a b)
    (fun i => ?_)
  exact (sum (F:=fun j w => (QED.Minkowski.metric i j:ℂ) * w j)
    (fun j => (coord j).scalar _)).mul (const _)

theorem num (m : ℝ) (a b : Id) : Growth 1 (fun w => numC m w a b) := by
  simp only [numC,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((const _).up (by decide : 0 ≤ 1)).sub (slash a b)

theorem square : Growth 2 (fun w => dotC w w) := by
  refine ⟨differentiable_dotC,16,by norm_num,fun w => (dot_bound w w).trans ?_⟩
  rw [← pow_two]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) (by norm_num)

theorem trans (a b : Id) : Growth 2 (fun w => transverse w a b) := by
  exact (square.mul (const _)).sub (((coord a).scalar _).mul ((coord b).scalar _))

def fee : Rule r → ℕ
  | .kinetic => 1
  | _ => 0

theorem at_node (P : Params) (D : Ct) (l : Fin r → Id) (t : Ends) (R : Rule r) (a b : Id) :
    Growth (fee R) (fun w => node P D l t w R a b) := by
  cases R with
  | gauge i | current i =>
    simp only [node,Matrix.of_apply,event,fee]
    exact const _
  | kinetic =>
    simp only [node,Matrix.of_apply,event,fee,Polarization.kinetic,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact (((slash a b).scalar _).add ((const _).up (by decide : 0 ≤ 1))).scalar _
end Growth
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
