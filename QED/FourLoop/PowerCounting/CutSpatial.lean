/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spatial boundary of a cut is the net external momentum
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Network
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
variable {po pi : Fin nf → Vec} {q : Fin na → Vec} {S : Finset (Fin N)}

theorem in_sum (S : Finset (Fin N)) (f : Line C → Vec) :
    (∑ v ∈ S, inflow f v) = ∑ e, sign Line.ends S e • f e := by
  unfold inflow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq,sign,sub_smul]
  simp only [bit,ite_smul,one_smul,zero_smul]

theorem total_mom (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i) :
    ∑ v, externalMomentum C po pi q v = 0 := by
  rw [sum_externalMomentum hc.attached,hm,sub_self]

theorem crossing (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    (x : Loops (n C)) (S : Finset (Fin N)) :
    (∑ e, sign Line.ends S e • lineMomentum₂ C po pi q x e) = outward C po pi q S := by
  rw [← in_sum,outward,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v _ =>
    eq_neg_of_add_eq_zero_left (isConserved_lineMomentum₂ hc.connected (total_mom hc hm) x v)

def spaceAt (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (v : Spaces (n C)) (i : Line C) :=
  reading (coefficients C i) v + Fin.tail (extPart C po pi q i)

theorem spatial_sum (hc : External C) (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i)
    (v : Spaces (n C)) (S : Finset (Fin N)) :
    (∑ e, sign Line.ends S e • spaceAt C po pi q v e) = Fin.tail (outward C po pi q S) := by
  rw [← crossing hc hm (fun i => Fin.cons 0 (v i))]
  funext j
  simp only [Fin.tail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spaceAt,reading,
    momentum_eq,momentum,Pi.add_apply,Fin.cons_succ]

theorem continuous_spaceAt (C : Contraction nf na κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (i : Line C) : Continuous (fun v => spaceAt C po pi q v i) := by
  unfold spaceAt reading
  fun_prop

theorem continuous_energy (m : ℝ) : Continuous (energy m) := by
  unfold energy sq3
  fun_prop

theorem compatible_spatial (h : Below P C po pi q) (hc : External C)
    (hm : ∑ i, po i = ∑ i, pi i + ∑ i, q i) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ v,
      feasible Line.ends (fun x => -externalMomentum C po pi q x 0)
        (fun i => t * energy (threshold P i) (spaceAt C po pi q v i)) Finset.univ := by
  obtain ⟨t,ht,hl,hu⟩ := h.uniform
  refine ⟨t,ht,hl,fun v S => ?_⟩
  have hv := energy_cut P C S (spaceAt C po pi q v)
  rw [spatial_sum hc hm] at hv
  have hz : (∑ x ∈ S, -externalMomentum C po pi q x 0) = outward C po pi q S 0 := by
    simp [outward,Finset.sum_apply]
  rw [hz]
  refine (le_abs_self _).trans ((hu S).trans ((mul_le_mul_of_nonneg_left hv ht.le).trans ?_))
  unfold capacity
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_of_eq (mul_left_comm _ _ _)

end
end QED.PowerCounting.Network
end
