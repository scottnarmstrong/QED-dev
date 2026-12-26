/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameMinkowski
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same Lorentz identity for the full complex density away from the poles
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

variable [Fintype F] [DecidableEq F]

def amplitude (e : Pins nf na) :=
  ∑ a, ∑ b, ∑ l, boundary P Φ D g a b l pIn qIn
    e.1 e.2.1 e.2.2 C * complexTerm P Φ D g a b l w 0

theorem axis_amplitude {d : ℝ} (hd : d ≠ 0) (hs : Shared Φ D g C) (hw : Safe P Φ w) (e : Pins nf na) :
    Continues (fun t => weighted {P with ε := d * prescriptionAt t} Φ D g pIn qIn (sliced w t) e)
      (amplitude P Φ D g pIn qIn w e) := by
  unfold weighted amplitude
  have he (t : ℝ) := combine {P with ε := d * prescriptionAt t} Φ D g pIn qIn (sliced w t)
    e.1 e.2.1 e.2.2 hs (mul_ne_zero hd (prescription_pos t).ne')
  simp_rw [he]
  refine Continues.sum _ fun a _ => Continues.sum _ fun b _ => Continues.sum _ fun l _ => ?_
  exact (Continues.const (boundary P Φ D g a b l pIn qIn e.1
    e.2.1 e.2.2 C)).mul (axis_term P Φ D g a b l w hd hw)

theorem complex_law (hc : ExternalsAttached C) (hs : Shared Φ D g C)
    (hw : Safe P Φ w) (h : IsSpinLift M S T) (e : Pins nf na) :
    amplitude P Φ D g (act M pIn) (act M qIn) (fun i => cm M *ᵥ w i) e =
      ∑ p, outer M S T e p * amplitude P Φ D g pIn qIn w p := by
  refine (axis_amplitude P Φ D g _ _ _ one_ne_zero hs (hw.mul (spin_orth h)) e).unique
    (Continues.sum Finset.univ (fun p _ =>
      (Continues.const (outer M S T e p)).mul (axis_amplitude P Φ D g _ _ _ one_ne_zero hs hw p))) ?_
  intro t
  have ha : sliced (fun i => cm M *ᵥ w i) t = act M (sliced w t) :=
    funext fun i => axis_mul M (w i) t
  rw [ha]
  exact real_law _ Φ D g pIn qIn _ hc h e

omit [Fintype F] [DecidableEq F] in
theorem safe_along {po : Fin nf → Vec} {θ : Shift (n C)}
    (ht : Clear P Φ po pIn qIn C θ) (x : Loops (n C)) :
    Safe P Φ (along po pIn qIn C θ x) := by
  intro i m hm
  obtain ⟨_,_,hg,hl⟩ := ht.allowance i
  exact hg.final_ne (hl _ hm) le_rfl _

end
end QED.PowerCounting.Frame
end
