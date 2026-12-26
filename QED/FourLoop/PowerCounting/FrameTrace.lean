/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuing numerator, propagator, and flavor factors to any regular complex point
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
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.TwoLoop.Bridge
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : FermionVertex κ → Idx) (lor : PhotonSlot κ → Idx)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (w : Line C → CVec)

def Safe (w : Line C → CVec) :=
  ∀ i m, occurs P Φ i m → denC m 0 (w i) ≠ 0

def sliced (w : Line C → CVec) (t : ℝ) := fun i => axis (w i) t

theorem axis_number (i : Line C) :
    Continues (fun t => numerators P Φ D g α β lor C i (axis (w i) t))
      (lifted P Φ D g α β lor i (w i)) := by
  have h := axis_entire (w i) (f:=lifted P Φ D g α β lor i)
    (extension_spec (polynomial P Φ D g α β lor i)).2.1
  simpa only [lifted_real] using h

theorem axis_skeleton {d : ℝ} (hd : d ≠ 0) (hw : Safe P Φ w) :
    Continues (fun t => skeleton {P with ε := d * prescriptionAt t} Φ D g α β lor (sliced w t))
      (reduced P Φ D g α β lor w 0) := by
  unfold skeleton reduced
  apply Continues.mul
  · refine Continues.prod _ (fun f _ => ?_)
    exact axis_number P Φ D g α β lor w (.inl f)
  · refine Continues.prod _ (fun u _ => ?_)
    apply (axis_number P Φ D g α β lor w (.inr u)).mul
    refine axis_list hd (w (.inr u)) (l:=[P.mγ,P.Λ]) ?_
    intro m hm
    apply hw
    simpa only [occurs,Sum.elim_inr,List.mem_cons,List.not_mem_nil,or_false] using hm

variable [Fintype F]

theorem axis_pool {d : ℝ} (hd : d ≠ 0) (hw : Safe P Φ w) (e : FermionLine C → ℕ) :
    Continues (fun t => PowerCounting.weighted Φ (d * prescriptionAt t) e
        (fun f => sliced w t (.inl f)))
      (pool Φ e (kernels Φ 0 (fun f => w (.inl f)))) := by
  simp only [weighted_real,pool,labelFactor,kernels]
  refine Continues.sum _ fun φ _ => (Continues.const _).mul ?_
  refine Continues.prod _ fun f _ => (Continues.const _).mul ?_
  exact axis_inv hd _ (hw (.inl f) _ ⟨φ f.1,rfl⟩)

theorem axis_term {d : ℝ} (hd : d ≠ 0) (hw : Safe P Φ w) :
    Continues (fun t => term {P with ε := d * prescriptionAt t} Φ D g α β lor (sliced w t))
      (complexTerm P Φ D g α β lor w 0) := by
  by_cases h : Permitted α β C
  · rw [complexTerm,ite_eq_left h]
    exact (axis_skeleton P Φ D g α β lor w hd hw).mul (axis_pool P Φ w hd hw _)
  · rw [complexTerm,ite_eq_right h]
    have hz (t : ℝ) :
        term {P with ε := d * prescriptionAt t} Φ D g α β lor (sliced w t) = 0 := by
      unfold term skeleton
      rw [forbidden {P with ε := d * prescriptionAt t} Φ D g α β lor h (fun f => sliced w t (.inl f)),zero_mul,zero_mul]
    simp only [hz]
    exact Continues.const _

end
end QED.PowerCounting.Frame
end
