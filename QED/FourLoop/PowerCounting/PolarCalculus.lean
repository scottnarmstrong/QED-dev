/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product, trace and finite sum rules with the external charge included
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof
open scoped Matrix.Norms.Operator

def tr : Mat →L[ℝ] ℂ := (Matrix.traceLinearMap Idx ℝ ℂ).toContinuousLinearMap

namespace ProbeDeriv

variable {z : ℝ} {A B : ℝ → Mat} {M N : Mat} {h k : ℝ → ℂ} {v r : ℂ}

theorem const (P : Params) (M : Mat) (z : ℝ) : ProbeDeriv P (fun _ => M) 0 z :=
  ⟨_,hasDerivAt_const z M,smul_zero _⟩

theorem mul (ha : ProbeDeriv P A M z) (hb : ProbeDeriv P B N z) :
    ProbeDeriv P (fun t => A t * B t) (M * B z + A z * N) z := by
  obtain ⟨_,da,rfl⟩ := ha
  obtain ⟨_,db,rfl⟩ := hb
  exact ⟨_,da.fun_mul db,by rw [smul_add,Matrix.smul_mul,Matrix.mul_smul]⟩

theorem trace (ha : ProbeDeriv P A M z) :
    ProbeDeriv P (fun t => (A t).trace) M.trace z := by
  obtain ⟨m,dm,rfl⟩ := ha
  exact ⟨_,tr.hasFDerivAt.comp_hasDerivAt z dm,(Matrix.trace_smul _ m).symm⟩

theorem zero (P : Params) (z : ℝ) : ProbeDeriv P (fun _ => (0:ℂ)) 0 z :=
  ⟨_,hasDerivAt_const z _,smul_zero _⟩

theorem add (ha : ProbeDeriv P h v z) (hb : ProbeDeriv P k r z) :
    ProbeDeriv P (fun t => h t + k t) (v+r) z := by
  obtain ⟨_,da,rfl⟩ := ha
  obtain ⟨_,db,rfl⟩ := hb
  exact ⟨_,da.add db,smul_add _ _ _⟩

theorem scale (c : ℂ) (ha : ProbeDeriv P h v z) :
    ProbeDeriv P (fun t => c * h t) (c*v) z := by
  obtain ⟨a,da,rfl⟩ := ha
  exact ⟨_,da.const_mul c,mul_left_comm _ _ _⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℂ} {b : ι → ℂ}
    (ha : ∀ i, ProbeDeriv P (f i) (b i) z) :
    ProbeDeriv P (fun t => ∑ i, f i t) (∑ i, b i) z := by
  choose a h h' using ha
  refine ⟨_,HasDerivAt.fun_sum (fun i _ => h i),?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => h' i

theorem unpack (ha : ProbeDeriv P h v z) :
    HasDerivAt (fun t => -(P.e:ℂ) * h t) v z := by
  obtain ⟨_,da,rfl⟩ := ha
  exact da.const_mul _

end ProbeDeriv

end
end QED.PowerCounting.Polarization
end
