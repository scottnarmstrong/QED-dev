/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSoftSum

/-!
# The normalized sum of all bare open contributions at finite cutoffs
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

abbrev Slot := Fin Index.catalogue.length
def pick (s : Slot) := Index.catalogue.get s
theorem picked (s : Slot) : pick s ∈ Index.catalogue := List.get_mem ..

theorem list_eq_sum {ι M : Type} [AddCommMonoid M] (l : List ι) (g : ι → M) :
    (l.map g).sum = ∑ i, g (l.get i) := by
  conv => lhs; rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

/-- The external vertex factor 1/I is applied in `normalized`, once only. -/
def allInputs (Q : Params) (ε : ℝ) : VertexFun :=
  fun p' p μ => Matrix.of (bare {Q with ε:=ε} p' p μ)

def allAfter (Q : Params) : VertexFun := ∑ s : Slot, (pick s).after Q
def allRaw (g u : ℝ) (k : Fin 4 → Vec) := ∑ s : Slot, (pick s).raw g u k

theorem allInputs_sum (Q : Params) :
    allInputs Q = fun ε => ∑ s : Slot, (pick s).prescribed Q ε := by
  funext ε p' p μ
  ext i j
  simp only [allInputs,Index.prescribed,Finset.sum_apply,Matrix.sum_apply,Matrix.of_apply,bare]
  exact list_eq_sum ..

def bend (Q : Params) (_ : Fin 4) := -tilt Q 4 / Q.m

theorem bend_safe (Q : Params) (hm : 0 < Q.m) (hg : 0 < Q.mγ) (hu : 0 < Q.Λ) :
    Safe Q (fun j => Q.m * bend Q j) := by
  have hn := hm.ne'
  simp only [bend,mul_div_cancel₀ _ hn]
  exact tilt_safe Q hm hg hu 4

theorem shifted_bare (Q : Params) (he : Q.e ≠ 0) {β : Fin 4 → ℝ}
    (hb : Safe Q (fun j => Q.m * β j)) :
    (∀ᶠ x : Vec × Vec in 𝓝 (restMomentum Q.m,restMomentum Q.m),
      EntryLim (allInputs Q) x.1 x.2 (allAfter Q x.1 x.2)) ∧
    Motion.Differentiated Q.m (allAfter Q) ∧
    ContourValue β (allRaw (Q.mγ/Q.m) (Q.Λ/Q.m))
      (unit4 * normalized Q.e (linkProj Q.m (allAfter Q))) := by
  choose R m using fun s : Slot => parent_match (picked s)
  have ha (s : Slot) := (m s).along Q hb
  have hd (s : Slot) := (ha s).2.1
  refine ⟨?_,fun b μ i j => (Motion.derivative_sum hd b μ i j).differentiableAt,?_⟩
  · rw [allInputs_sum,allAfter]
    exact Motion.limit_sum (X:=fun s => (pick s).prescribed Q) (fun s => (ha s).1)
  · rw [allAfter,Motion.project_sum hd]
    simp only [normalized,Finset.mul_sum,Finset.sum_div]
    exact ContourValue.sum Finset.univ (R:=fun s => (pick s).raw (Q.mγ/Q.m) (Q.Λ/Q.m))
      (fun s _ => normalize_contour (picked s) Q he hb)

end
end QED.OpenCatalogue.Routing
end
