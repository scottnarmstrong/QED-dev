/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointMirror
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Labels of spinor and photon slots, grouped by interaction vertex
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

abbrev Idx := Fin 4
abbrev Mat := Matrix Idx Idx ℂ
abbrev Index (κ : Fin N → VertexKind) :=
  (FermionVertex κ → Idx) × (FermionVertex κ → Idx) × (PhotonSlot κ → Idx)

def Local : VertexKind → Type
  | .gauge | .gaugeCt => Idx × Idx × Idx
  | .fermionCt | .photonCt => Idx × Idx

instance (k : VertexKind) : Fintype (Local k) := by
  cases k <;> simp only [Local] <;> infer_instance

def gather (k : VertexKind) (a b : k ≠ .photonCt → Idx)
    (c : Fin k.photonSlots → Idx) : Local k :=
  match k with
  | .gauge | .gaugeCt => (a (by decide),b (by decide), c ⟨0,by decide⟩)
  | .fermionCt => (a (by decide),b (by decide))
  | .photonCt => (c ⟨0,by decide⟩,c ⟨1,by decide⟩)

def row (k : VertexKind) (x : Local k) (h : k ≠ .photonCt) : Idx :=
  match k with
  | .gauge | .gaugeCt | .fermionCt => x.1
  | .photonCt => False.elim (h rfl)

def col (k : VertexKind) (x : Local k) (h : k ≠ .photonCt) : Idx :=
  match k with
  | .gauge | .gaugeCt => x.2.1
  | .fermionCt => x.2
  | .photonCt => False.elim (h rfl)

def vec (k : VertexKind) (x : Local k) : Fin k.photonSlots → Idx :=
  match k with
  | .gauge | .gaugeCt => fun _ => x.2.2
  | .fermionCt => Fin.elim0
  | .photonCt => ![x.1,x.2]

theorem gather_row (k : VertexKind) (a b : k ≠ .photonCt → Idx)
    (c : Fin k.photonSlots → Idx) (h : k ≠ .photonCt) : row k (gather k a b c) h = a h := by
  cases k <;> first | rfl | contradiction

theorem gather_col (k : VertexKind) (a b : k ≠ .photonCt → Idx)
    (c : Fin k.photonSlots → Idx) (h : k ≠ .photonCt) : col k (gather k a b c) h = b h := by
  cases k <;> first | rfl | contradiction

theorem gather_vec (k : VertexKind) (a b : k ≠ .photonCt → Idx)
    (c : Fin k.photonSlots → Idx) (j : Fin k.photonSlots) : vec k (gather k a b c) j = c j := by
  cases k <;> simp only [VertexKind.photonSlots] at j <;> fin_cases j <;> rfl

theorem gather_back (k : VertexKind) (x : Local k) :
    gather k (row k x) (col k x) (vec k x) = x := by
  cases k <;> rfl

def atVertex (x : Index κ) (t : Fin N) : Local (κ t) :=
  gather (κ t) (fun h => x.1 ⟨t,h⟩) (fun h => x.2.1 ⟨t,h⟩) (fun i => x.2.2 ⟨t,i⟩)

def vertices (κ : Fin N → VertexKind) : Index κ ≃ (∀ t, Local (κ t)) where
  toFun := atVertex
  invFun y := (fun t => row _ (y t.1) t.2,fun t => col _ (y t.1) t.2,
    fun a => vec _ (y a.1) a.2)
  left_inv x := by
    refine Prod.ext (funext fun t => ?_) (Prod.ext (funext fun t => ?_) (funext fun a => ?_))
    · exact gather_row _ _ _ _ _
    · exact gather_col _ _ _ _ _
    · exact gather_vec _ _ _ _ _
  right_inv y := funext fun t => gather_back (κ t) (y t)

end
end QED.PowerCounting.Frame
end
