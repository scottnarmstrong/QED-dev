/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarLayout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integral cycle basis from conservation and one pivot per loop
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

variable {ι : Type} [Fintype ι] {X : ι ≃ Line C} {R : ι → Row L}

def realize (x : Loops L) : Row L →+ Vec where
  toFun r := ∑ j, r j • x j
  map_zero' := by simp
  map_add' r s := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem realize_read (x : Loops L) (r : Row L) :
    realize x r = reading r x := by
  unfold reading
  simp only [realize, AddMonoidHom.coe_mk, ZeroHom.coe_mk,Int.cast_smul_eq_zsmul]

theorem flows (h : Conserved (fun i => (X i).ends) R) (x : Loops L) :
    IsConserved C 0 0 0 (fun f => realize x (R (X.symm f))) := by
  intro v
  rw [vanish,add_zero,inflow,← X.sum_comp]
  have hz : (∑ i, ((if (X i).ends.2 = v then R i else 0) -
      (if (X i).ends.1 = v then R i else 0))) = 0 := by
    funext j
    simpa only [Finset.sum_apply,Pi.sub_apply,ite_apply,Pi.zero_apply] using h v j
  have hh := congrArg (realize x) hz
  simp only [map_sum,map_sub,apply_ite (realize x),map_zero] at hh
  simpa only [Equiv.symm_apply_apply] using hh

def chart (hn : n C = L) (X : ι ≃ Line C) (R : ι → Row L) : Matrix (Fin L) (Fin L) ℤ :=
  Matrix.of fun i => R (X.symm ((chordEquiv (C:=C)).symm (Fin.cast hn.symm i)).1)

theorem conserved_chart (hn : n C = L) (h : Conserved (fun i => (X i).ends) R)
    (x : Loops L) (f : Line C) :
    lineMomentum₂ C 0 0 0 (matAct (chart hn X R) x) f = realize x (R (X.symm f)) := by
  symm
  refine eq_lineMomentum₂_of_isConserved (flows h x) (fun g hg => ?_) _
  exact (chordMomentum_chordValues hn (fun f => realize x (R (X.symm f))) hg).symm

theorem use_chart {R : ι → Row (n C)} (h : Conserved (fun i => (X i).ends) R)
    (x : Loops (n C)) (f : Line C) :
    reading (coefficients C f) (matAct (chart rfl X R) x) = realize x (R (X.symm f)) := by
  rw [← conserved_chart rfl h x, momentum_eq,Plane.zero_parts]
  simp [momentum,reading]

theorem pivot {r : Row L} {i : Fin L} {u : Bool}
    (h : ∀ j, sense u (r j) = if i = j then (1:ℤ) else 0) (x : Loops L) :
    sense u (realize x r) = x i := by
  have hh : realize x (fun j => sense u (r j)) = x i := by
    simp [realize,h]
  cases u
  · exact hh
  · exact (map_neg (realize x) r).symm.trans hh

theorem unimodular (hn : n C = L) (h : Conserved (fun i => (X i).ends) R) (hp : Pivots R) :
    IsUnit (chart hn X R).det := by
  subst L
  choose p s hs using hp
  let U : Matrix (Fin (n C)) (Fin (n C)) ℤ :=
    Matrix.of fun i => sense (s i) (coefficients C (X (p i)))
  have he : U * chart rfl X R = 1 := by
    apply eq_one_of_matAct
    intro x
    rw [← matAct_matAct]
    funext i
    let y := matAct (chart rfl X R) x
    change realize y (sense (s i) (coefficients C (X (p i)))) = _
    have hu : ∀ r, realize y (sense (s i) r) = sense (s i) (realize y r) := by
      intro r
      cases s i
      · rfl
      · exact map_neg _ _
    rw [hu,realize_read,use_chart h,Equiv.symm_apply_apply]
    exact pivot (hs i) x
  have hdet : U.det * (chart rfl X R).det = 1 := by rw [← Matrix.det_mul,he,Matrix.det_one]
  exact ⟨⟨_,U.det,(mul_comm ..).trans hdet,hdet⟩,rfl⟩

end
end QED.PowerCounting.Polarization
end
