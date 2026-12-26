/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenDualPolynomial

/-!
# A concrete degree-24 polynomial for the full four-loop spin sum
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
open QED.Algebra.DiracTrace (dotV slashV)
open QED.TwoLoop.Insertion (photonScalar)
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}
open SetEFixed (VertexFun EntryLim)
open JointIntegralInvariance (matrixAct matrixAct_apply)

namespace Polynomial

def pauli {d : ℕ} {f : Fin 3 → Lor → Point L → SeCtDual}
    (p : ∀ b μ, Dual d (f b μ)) :
    Rep d (fun x => seCovPauliValue (fun μ => (f 0 μ x).fst) (fun b μ => (f b μ x).snd)) := by
  let F : ProjIx → Point L → ℂ := Sum.elim
    (fun k x => (f 0 k.1 x).fst k.2.1 k.2.2)
    (fun k x => (f k.1 k.2.1 x).snd k.2.2.1 k.2.2.2)
  let P : ∀ i, Rep d (F i) := Sum.rec
    (fun k => (p 0 k.1).val k.2.1 k.2.2)
    (fun k => (p k.1 k.2.1).dir k.2.2.1 k.2.2.2)
  exact (Rep.sum (fun i => (P i).right (seLin (Pi.single i 1)))).change
    fun x => (seLin_eq_sum (fun k => F k x)).symm

def leg (a : Index) (i : Fin 8) (μ : Lor) :
    Rep 1 (fun ℓ => a.v ℓ i μ) := Rep.linear (a.bit i.rev) restU μ

def spine (a : Index) (b : Fin 3) (μ : Lor) (r : Fin 4 → Lor) :
    Dual 24 (fun ℓ => a.product ℓ b μ r) :=
  Dual.line 8 (G:=a.vector μ r)
    (E:=fun ℓ i => clearedProp (a.ct i) (a.v ℓ i) b)
    (fun i => Dual.prop (a.ct i) (leg a i) b)

def contracted (a : Index) (b : Fin 3) (μ : Lor) :
    Dual 24 (fun ℓ => ∑ r : Fin 4 → Lor, (∏ c, sdTraceMetricSign (r c)) • a.product ℓ b μ r) :=
  Dual.sum fun r => (spine a b μ r).smul (∏ c, sdTraceMetricSign (r c))

def cleared (a : Index) : Rep 24 a.numerator := pauli (contracted a)

end Polynomial

def Index.P (a : Index) : MvPolynomial (Fin 4 × Lor) ℂ := (Polynomial.cleared a).poly

theorem Index.degree (a : Index) : a.P.totalDegree ≤ 24 := (Polynomial.cleared a).deg

theorem Index.eval_P (a : Index) (ℓ : Fin 4 → Vec) :
    MvPolynomial.eval (fun j => (ℓ j.1 j.2:ℂ)) a.P = a.numerator ℓ :=
  (Polynomial.cleared a).eval ℓ

end
end QED.OpenCatalogue.Routing
end
