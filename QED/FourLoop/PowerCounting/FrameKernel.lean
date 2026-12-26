/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tensor product action of a spin lift factors over the vertices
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
variable (M S T)

def kernel (x y : Index κ) :=
  (∏ t, T (x.1 t) (y.1 t)) * (∏ t, S (y.2.1 t) (x.2.1 t)) *
    ∏ a, (M (x.2.2 a) (y.2.2 a) : ℂ)

def unitKernel (k : VertexKind) (x y : Local k) :=
  (if h : k ≠ .photonCt then T (row k x h) (row k y h) * S (col k y h) (col k x h)
    else 1) * ∏ j, (M (vec k x j) (vec k y j) : ℂ)

theorem product_spin (u : FermionVertex κ → ℂ) :
    (∏ t : Fin N, if h : κ t ≠ .photonCt then u ⟨t,h⟩ else 1) = ∏ t, u t := by
  let f (t : Fin N) := if h : κ t ≠ .photonCt then u ⟨t,h⟩ else 1
  let v := Finset.univ.filter (fun t => κ t ≠ .photonCt)
  have hv (t) : t ∈ v ↔ κ t ≠ .photonCt := by simp [v]
  have hu : (∏ t, f t) = ∏ t ∈ v, f t := by
    refine (Finset.prod_subset (Finset.subset_univ v) ?_).symm
    intro t _ ht
    exact dite_eq_right (mt (hv t).mpr ht)
  change (∏ t, f t) = _
  rw [hu,Finset.prod_subtype v hv]
  exact Finset.prod_congr rfl fun t _ => dite_eq_left t.2

theorem over_vertices (x y : Index κ) :
    kernel M S T x y = ∏ t, unitKernel M S T (κ t) (atVertex x t) (atVertex y t) := by
  unfold kernel unitKernel
  simp only [atVertex,gather_row,gather_col,gather_vec,Finset.prod_mul_distrib]
  rw [Fintype.prod_sigma,← Finset.prod_mul_distrib]
  exact congrArg (· * _) (product_spin (fun t : FermionVertex κ =>
    T (x.1 t) (y.1 t) * S (y.2.1 t) (x.2.1 t))).symm

theorem action (x : Index κ) (V : ∀ t : Fin N, Local (κ t) → ℂ) :
    (∑ y : Index κ, kernel M S T x y * ∏ t, V t (atVertex y t)) =
      ∏ t, ∑ b, unitKernel M S T (κ t) (atVertex x t) b * V t b := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (vertices κ) _ _ fun y => ?_
  rw [over_vertices,← Finset.prod_mul_distrib]
  rfl

end
end QED.PowerCounting.Frame
end
