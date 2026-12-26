/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixParity

/-!
# Holomorphic expressions for the closed-loop building blocks
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


abbrev Extra := Option (ℝ × ℝ)

def pairC (P : Params) (m : ℝ) (a : Id) (x : Mom) :=
  gamma a * epC m P.ε x

def extraC (P : Params) (m : ℝ) (y : Mom) : Extra → Mat
  | none => 1
  | some (a,b) => kinC a b m y * epC m P.ε y

def twoC (P : Params) (a : Duo) (c : Extra) (x y : Mom) :=
  pv P (fun m => Matrix.trace (pairC P m a.1 x * pairC P m a.2 y * extraC P m y c))

def fourC (P : Params) (a : Id → Id → Id → Id) (x : Id → Mom) (k : Mom) :=
  ∑ u : Id, ∑ v : Id, phC P.mγ P.Λ P.ε k u v * pv P (fun m =>
    Matrix.trace (pairC P m (a u v 0) (x 0) * pairC P m (a u v 1) (x 1) *
      pairC P m (a u v 2) (x 2) * pairC P m (a u v 3) (x 3)))

abbrev Clegs (d : ℕ) := Mom → (Fin d → Mom) → ℂ

def realPart (F : Clegs d) : Legs d := fun k q => F (cv k) (cv ∘ q)

def oneC (P : Params) (a : Duo) (c : Extra) (sign : Bool) : Clegs 1 :=
  fun k q => twoC P a c (q 0 + if sign then k else -k) (q 0)

inductive Diagram where
  | a | b | c

namespace Diagram
def labels (T : Diagram) (a : Duo) (u v : Id) : Id → Id :=
  match T with
  | .a => ![a.1,v,u,a.2]
  | .b => ![a.1,v,a.2,u]
  | .c => ![a.1,a.2,v,u]

def points {X : Type} [AddCommGroup X] (T : Diagram) (k : X) (q : Fin 2 → X) : Id → X :=
  match T with
  | .a => ![q 0,q 1,q 0,q 0-k]
  | .b => ![q 0,q 1+k,q 1,q 0-k]
  | .c => ![q 0,q 0-k,q 1,q 0-k]

def shift {X : Type} [AddCommGroup X] (T : Diagram) (k : X) :=
  match T with
  | .a => 0
  | .b | .c => k

def photon {X : Type} [AddCommGroup X] (T : Diagram) (k : X) (q : Fin 2 → X) :=
  q 0 - q 1 - T.shift k

def doubleC (T : Diagram) (P : Params) (a : Duo) : Clegs 2 :=
  fun k q => fourC P (T.labels a) (T.points k q) (T.photon k q)
end Diagram

def contactC (P : Params) (D : Ct) (g : ℕ) (a : Duo) : Clegs 0 := fun k _ =>
  (1/I) * (-(I/2) * ((P.e^(2*(g+1))*D.d₃ g:ℝ):ℂ) *
    (dotC k k * (Minkowski.metric a.1 a.2:ℂ) - k a.1*k a.2))

theorem kin_cv (a b m : ℝ) (p : Vec) : kinC a b m (cv p) = fermionCtMatrix a b m p := by
  rw [kinC,slashC_cv]
  rfl

theorem contact_real (P : Params) (D : Ct) (g : ℕ) (j : Fin 2) (a : Duo) :
    realLeg P D (.tree g j) a = realPart (contactC P D g a) := by
  funext k q
  simp only [realLeg,tree_eq,ctTerm,photonCtFactor,realPart,contactC,dotC_cv,
    ofReal_mul,ofReal_sub,cv]
  ring

theorem row_eq (P : Params) (D : Ct) (k : Vec) (q : Fin A.d → Vec) (a : Duo)
    (hn : A.n = 1) (hc : A.c = 0) :
    inner P D A k q a = -1 * (1/I) * norm A.d *
      ∑ f : Fin 3, (P.loopCoeff f:ℂ) * spins P D A k q a (.inl f) := by
  rw [inner_eq P D k q a hn hc,Fintype.sum_sum_type,
    show (Finset.univ : Finset (Fin 0 × Fin 3)) = ∅ by simp,Finset.sum_empty,add_zero]
  rfl

end

end QED.ChainPilot.Mixed
end
