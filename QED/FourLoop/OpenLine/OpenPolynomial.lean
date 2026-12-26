/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenBare

/-!
# A polynomial with certified degree and evaluation for each momentum function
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
abbrev Point (L : ℕ) := Fin L → Vec
abbrev Ring (L : ℕ) := MvPolynomial (Fin L × Lor) ℂ

structure Rep (d : ℕ) (f : Point L → ℂ) where
  poly : Ring L
  deg : poly.totalDegree ≤ d
  eval (x : Point L) : MvPolynomial.eval (fun j => (x j.1 j.2:ℂ)) poly = f x

namespace Rep
open MvPolynomial
variable {d e : ℕ} {f g : Point L → ℂ}

def change (p : Rep d f) (h : ∀ x, f x = g x) : Rep d g :=
  ⟨p.poly,p.deg,fun x => (p.eval x).trans (h x)⟩

def inc (p : Rep d f) (le : d ≤ e) : Rep e f := ⟨p.poly,p.deg.trans le,p.eval⟩

def fixed (c : ℂ) : Rep (L:=L) d (fun _ => c) :=
  ⟨C c,by simp,by simp⟩

def add (p : Rep d f) (q : Rep d g) : Rep d (fun x => f x + g x) :=
  ⟨p.poly+q.poly,(totalDegree_add ..).trans (max_le p.deg q.deg),by simp [p.eval,q.eval]⟩

def neg (p : Rep d f) : Rep d (fun x => -f x) :=
  ⟨-p.poly,(totalDegree_neg ..).trans_le p.deg,by simp [p.eval]⟩

def mul (p : Rep d f) (q : Rep e g) : Rep (d+e) (fun x => f x * g x) :=
  ⟨p.poly*q.poly,(totalDegree_mul ..).trans (Nat.add_le_add p.deg q.deg),by simp [p.eval,q.eval]⟩

def left (c : ℂ) (p : Rep d f) : Rep d (fun x => c * f x) :=
  ((fixed (d:=0) c).mul p).inc (by simp)

def right (p : Rep d f) (c : ℂ) : Rep d (fun x => f x * c) :=
  p.mul (fixed (d:=0) c)

def sum {ι : Type} [Fintype ι] {h : ι → Point L → ℂ} (p : ∀ i, Rep d (h i)) :
    Rep d (fun x => ∑ i, h i x) :=
  ⟨∑ i, (p i).poly,totalDegree_finsetSum_le fun i _ => (p i).deg,
    fun x => by simp only [map_sum,fun i => (p i).eval x]⟩

def coord (i : Fin L) (μ : Lor) : Rep 1 (fun x : Point L => (x i μ:ℂ)) :=
  ⟨X (i,μ),by simp,by simp⟩

def linear (v : Fin L → ℤ) (r : Vec) (μ : Lor) :
    Rep 1 (fun x : Point L => cx (r + ∑ s, v s • x s) μ) :=
  ((fixed (r μ)).add (sum (fun s => left (v s) (coord s μ)))).change fun x => by
    simp [cx,Finset.sum_apply]

end Rep

abbrev Mat (d : ℕ) (f : Point L → Spin) :=
  ∀ i j, Rep d (fun x => f x i j)

namespace Mat
variable {d e : ℕ} {f g : Point L → Spin}

def const (A : Spin) : Mat (L:=L) d (fun _ => A) := fun i j => Rep.fixed (A i j)

def add (p : Mat d f) (q : Mat d g) : Mat d (fun x => f x + g x) :=
  fun i j => (p i j).add (q i j)

def neg (p : Mat d f) : Mat d (fun x => -f x) :=
  fun i j => (p i j).neg

def mul (p : Mat d f) (q : Mat e g) : Mat (d+e) (fun x => f x * g x) :=
  fun i j => Rep.sum (fun k => (p i k).mul (q k j))

def scale {h : Point L → ℂ} (p : Rep d h) (q : Mat e g) :
    Mat (d+e) (fun x => h x • g x) := fun i j => p.mul (q i j)

def fixed_smul (c : ℂ) (p : Mat d f) : Mat d (fun x => c • f x) :=
  fun i j => (p i j).left c

def inc (p : Mat d f) (le : d ≤ e) : Mat e f := fun i j => (p i j).inc le

def sum {ι : Type} [Fintype ι] {h : ι → Point L → Spin} (p : ∀ i, Mat d (h i)) :
    Mat d (fun x => ∑ i, h i x) :=
  fun i j => (Rep.sum fun k => p k i j).change fun _ => (Matrix.sum_apply ..).symm

end Mat
end Polynomial

end
end QED.OpenCatalogue.Routing
end
