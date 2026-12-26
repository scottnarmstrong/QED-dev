/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneOpen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control after summing the Pauli–Villars flavors, before loop integration
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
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
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {F : Type} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {q : Line C → Vec} {A : ℂ → Mat}
variable (D g)
variable (α β : Wick.FermionVertex κ → Idx) (lor : Wick.PhotonSlot κ → Idx)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec)

theorem piece (hc : External C) (ha : Permitted α β C) (hA : Entire A)
    (ht : Good P Φ q (A 0)) {Z : Labels (FermionLine C) F}
    (h : paid (massCount α β) Z) (c : ℂ) :
    Controlled (fun z x =>
      c * (reduced P Φ D g α β lor (lines q (A z) x) 0 *
        listed Z (kernels Φ 0 (fun f => lines q (A z) x (.inl f))))) := by
  obtain ⟨_,h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose b hb hg using ht
  have hl (i : Line C) (m : ℝ) (hm : m ∈ full P (particle Φ Z) i) :
      Lower (A 0) (coefficients C i) (q i) m (b i) :=
    hg i m (allowed P Φ Z i m hm)
  have hh := product (N:=lifted (C:=C) P Φ D g α β lor) hA hb hl
    (proper P α β ha (paid_map Φ h)) h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c
  exact congr_control hh (Eventually.of_forall fun z => funext fun x => by
    dsimp only
    rw [reduced_piece]; rfl)

variable [Fintype F]

theorem term (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (hA : Entire A) (ht : Good P Φ q (A 0)) :
    Controlled (fun z x => complexTerm P Φ D g α β lor (lines q (A z) x) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed Φ hv (massCount (C:=C) α β) (parity α β)
    have hh := sum_control (L:=n C) Finset.univ _ fun j _ =>
      piece D g α β lor hc ha hA ht (W.pass j) (W.weight j)
    apply congr_control hh
    filter_upwards [(hA.cont.tendsto 0).eventually ht.near] with z hz
    funext x
    rw [complexTerm,ite_eq_left ha,W.value _ (hz.valid x),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · simp only [complexTerm,ite_eq_right ha]
    exact zero_control

def evalOn (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
    (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (q : Line C → Vec) (e : Pins nf na) (U : Mat) (x : Loops (n C)) :=
  amplitude P Φ D g pIn qIn (lines q U x) e

theorem eval_control (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (hA : Entire A) (ht : Good P Φ q (A 0)) (e : Pins nf na) :
    Controlled (fun z => evalOn P Φ D g pIn qIn q e (A z)) := by
  unfold evalOn amplitude
  refine sum_control Finset.univ _ fun a _ =>
    sum_control Finset.univ _ fun b _ => sum_control Finset.univ _ fun l _ => ?_
  exact scale_control _ (term D g a b l hc hv hA ht)

end
end QED.PowerCounting.Plane
end
