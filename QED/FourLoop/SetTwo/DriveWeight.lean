/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsPull
public import QED.FourLoop.PowerCounting.BendProduct
public import QED.FourLoop.PowerCounting.DiskProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Line products with independently scaled positive prescriptions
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
variable {a : ι → Row L} {q : ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

def weighted (N : ι → CVec → ℂ) (a : ι → Row L) (q : ι → Vec) (ms : Masses ι)
    (b : ι → ℝ) (ε : ℝ) (c : ℂ) (w : CLoops L) :=
  c * ∏ i, N i (lc (a i) (q i) w) * dProdC (b i * ε) (ms i) (lc (a i) (q i) w)

variable {N : ι → CVec → ℂ} {b : ι → ℝ} {w : CLoops L}

theorem bound (c : ℂ) (K u : ι → ℝ)
    (hb : ∀ i, ‖N i (lc (a i) (q i) w) * dProdC (b i * ε) (ms i) (lc (a i) (q i) w)‖ ≤
      K i * u i) :
    ‖weighted N a q ms b ε c w‖ ≤ (‖c‖ * ∏ i, K i) * ∏ i, u i := by
  unfold weighted
  rw [norm_mul,norm_prod,mul_assoc,← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => hb i) (norm_nonneg _)

theorem analytic_product (hN : ∀ i, Differentiable ℂ (N i)) (c : ℂ)
    (h : ∀ i, ∀ M ∈ ms i, denC M (b i * ε) (lc (a i) (q i) w) ≠ 0) :
    DifferentiableAt ℂ (weighted N a q ms b ε c) w := by
  unfold weighted
  refine DifferentiableAt.const_mul ?_ c
  have hi (i : ι) : DifferentiableAt ℂ
      (fun w => N i (lc (a i) (q i) w) * dProdC (b i * ε) (ms i) (lc (a i) (q i) w)) w :=
    (((hN i) _).comp w (differentiable_lc _ _ w)).mul
      ((diff_list _ (ms i) (h i)).comp w (differentiable_lc _ _ w))
  exact (HasFDerivAt.finsetProd fun i _ => (hi i).hasFDerivAt).differentiableAt

theorem prescription (N : ι → CVec → ℂ) (c : ℂ)
    (h : ∀ i, ∀ M ∈ ms i, denC M (b i * ε) (lc (a i) (q i) w) ≠ 0) :
    ContinuousAt (fun u : ℝ => weighted N a q ms b u c w) ε := by
  unfold weighted
  refine continuousAt_const.mul ?_
  unfold ContinuousAt
  apply tendsto_finsetProd
  intro i _
  exact (continuousAt_const.mul ((prescription_list (ms i) (h i)).comp (f:=fun u => b i * u)
    (continuousAt_const.mul continuousAt_id))).tendsto
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
