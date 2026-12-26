/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenNormalize

/-!
# Summing projected vertices with controlled derivatives
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}
open SetEFixed (VertexFun EntryLim)
open JointIntegralInvariance (matrixAct matrixAct_apply)

namespace Motion

def transfer (m : ℝ) (A : VertexFun) (a : Fin 3) (μ i j : Lor) (t : ℝ) :=
  A (restMomentum m + (t/2) • axis a) (restMomentum m - (t/2) • axis a) μ i j

def jet (m : ℝ) (A : VertexFun) : ProjIx → ℂ :=
  Sum.elim (fun k => A (restMomentum m) (restMomentum m) k.1 k.2.1 k.2.2)
    fun k => m * deriv (transfer m A k.1 k.2.1 k.2.2.1 k.2.2.2) 0

theorem project_jet (m : ℝ) (A : VertexFun) : linkProj m A = seLin (jet m A) :=
  linkProj_eq_seLin (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

variable {ι : Type} [Fintype ι] {A : ι → VertexFun} {m : ℝ}

theorem derivative_sum (ha : ∀ s, Differentiated m (A s)) (b : Fin 3) (μ i j : Lor) :
    HasDerivAt (transfer m (∑ s, A s) b μ i j)
      (∑ s, deriv (transfer m (A s) b μ i j) 0) 0 := by
  have h : transfer m (∑ s, A s) b μ i j =
      fun t => ∑ s, transfer m (A s) b μ i j t := by
    funext t
    simp only [transfer,Finset.sum_apply,Matrix.sum_apply]
  rw [h]
  exact HasDerivAt.fun_sum (fun s _ => (ha s b μ i j).hasDerivAt)

theorem project_sum (ha : ∀ s, Differentiated m (A s)) :
    linkProj m (∑ s, A s) = ∑ s, linkProj m (A s) := by
  simp only [project_jet,← map_sum]
  apply congrArg seLin
  funext k
  rcases k with ⟨μ,i,j⟩|⟨b,μ,i,j⟩
  · simp only [jet,Sum.elim_inl,Finset.sum_apply,Matrix.sum_apply]
  · simp only [jet,Sum.elim_inr,Finset.sum_apply,(derivative_sum ha b μ i j).deriv,Finset.mul_sum]

theorem limit_sum {X : ι → ℝ → VertexFun}
    (hA : ∀ s, ∀ᶠ x : Vec × Vec in 𝓝 (restMomentum m,restMomentum m),
      EntryLim (X s) x.1 x.2 (A s x.1 x.2)) :
    ∀ᶠ x : Vec × Vec in 𝓝 (restMomentum m,restMomentum m),
      EntryLim (fun ε => ∑ s, X s ε) x.1 x.2 ((∑ s, A s) x.1 x.2) := by
  filter_upwards [eventually_all.mpr hA] with x hx μ i j
  simp only [Finset.sum_apply,Matrix.sum_apply]
  exact tendsto_finsetSum _ fun s _ => hx s μ i j

end Motion

end
end QED.OpenCatalogue.Routing
end
