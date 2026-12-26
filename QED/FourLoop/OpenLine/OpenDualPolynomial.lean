/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenPolynomial

/-!
# Polynomials for the value and derivative of an ordered spin product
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

def electron {v : Point L → (Fin 4 → ℂ)} (p : ∀ μ, Rep 1 (fun x => v x μ)) :
    Mat 1 (fun x => sdUnitNumerator (v x)) :=
  fun i j =>
    ((Rep.fixed ((1:Spin) i j)).add (Rep.neg
      (Rep.sum fun μ => (Rep.sum fun ν => (p ν).left (Minkowski.metric μ ν)).right
        (gamma μ i j)))).change fun x => by
        simp only [sdUnitNumerator,slashV,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
          smul_eq_mul,sub_eq_add_neg]

def quadratic {v : Point L → (Fin 4 → ℂ)} (p : ∀ μ, Rep 1 (fun x => v x μ)) :
    Rep 2 (fun x => dotV (v x) (v x) + 1) :=
  (Rep.sum fun μ => Rep.sum fun ν =>
    ((p μ).left (Minkowski.metric μ ν)).mul (p ν)).add (Rep.fixed 1)

structure Dual (d : ℕ) (f : Point L → SeCtDual) where
  val : Mat d (fun x => (f x).fst)
  dir : Mat d (fun x => (f x).snd)

namespace Dual
variable {d e : ℕ} {f g : Point L → SeCtDual}

def const (c : SeCtDual) : Dual (L:=L) d (fun _ => c) :=
  ⟨Mat.const c.fst,Mat.const c.snd⟩

def mul (p : Dual d f) (q : Dual e g) : Dual (d+e) (fun x => f x * g x) :=
  ⟨Mat.mul p.val q.val, Mat.add (Mat.mul p.val q.dir) (Mat.mul p.dir q.val)⟩

def smul (z : ℂ) (p : Dual d f) : Dual d (fun x => z • f x) :=
  ⟨Mat.fixed_smul z p.val,Mat.fixed_smul z p.dir⟩

def sum {ι : Type} [Fintype ι] {h : ι → Point L → SeCtDual} (p : ∀ i, Dual d (h i)) :
    Dual d (fun x => ∑ i, h i x) :=
  ⟨fun i j => (Mat.sum (fun k => (p k).val) i j).change fun x => by
     simp only [TrivSqZeroExt.fst_sum],
   fun i j => (Mat.sum (fun k => (p k).dir) i j).change fun x => by
     simp only [TrivSqZeroExt.snd_sum]⟩

def prop (c : ℂ) {v : Point L → (Fin 4 → ℂ)} (p : ∀ μ, Rep 1 (fun x => v x μ)) (b : Fin 3) :
    Dual 3 (fun x => clearedProp c (v x) b) :=
  ⟨Mat.scale (quadratic p) (electron p),
   Mat.inc (Mat.neg (Mat.fixed_smul c (Mat.mul
     (Mat.mul (electron p) (Mat.const (d:=0) (gamma b.succ))) (electron p)))) (by decide)⟩

def line : ∀ (n : ℕ) {G : Fin (n+1) → SeCtDual} {E : Point L → Fin n → SeCtDual},
    (∀ i, Dual 3 (fun x => E x i)) →
      Dual (3*n) (fun x => dualProd n G (E x))
  | 0,G,_,_ => const (G 0)
  | n+1,G,E,p => by
    rw [Nat.mul_succ]
    exact ((line n (G:=fun i => G i.succ) (E:=fun x i => E x i.succ)
      fun i => p i.succ).mul (p 0)).mul (const (d:=0) (G 0))

end Dual

end Polynomial

end
end QED.OpenCatalogue.Routing
end
