/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarRouting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral and integrability in a certified chart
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

theorem unit_action {M : Matrix (Fin L) (Fin L) ℤ} (h : IsUnit M.det) :
    |LinearMap.det (matrixAct Vec M)| = 1 := by
  rw [det_matrixAct_pi 4,abs_pow,abs_intCast_det_eq_one h,one_pow]

theorem preserves {M : Matrix (Fin L) (Fin L) ℤ} (h : IsUnit M.det) :
    MeasurePreserving (matrixAct Vec M) volume volume := by
  have hf := unit_action h
  have h0 : LinearMap.det (matrixAct Vec M) ≠ 0 := fun e =>
    by rw [e,abs_zero] at hf; exact zero_ne_one hf
  refine ⟨(matrixAct Vec M).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ h0, abs_inv, hf, inv_one,
    ENNReal.ofReal_one, one_smul]

def rotate (x : Vec) := RealForm.plane 0 *ᵥ cv x

def active : Pins 0 2 := (0,0,fun _ => 2)

def raw (P : Params) (D : Ct) (C : Contraction 0 2 κ) (g : Grading κ)
    (k : Line C → CVec) := Frame.amplitude P (flavors P) D g 0 0 k active

variable {ι : Type} [Fintype ι] {X : ι ≃ Line C} {R : ι → Row L}

def paths (X : ι ≃ Line C) (R : ι → Row L) (x : Loops L) (i : Line C) :=
  rotate (realize x (R (X.symm i)))

theorem routed_entry (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (hn : n C = L) (h : Conserved (fun i => (X i).ends) R) (hpiv : Pivots R)
    (f : Loops L → ℂ) (he : ∀ x, raw P D C g (paths X R x) = f x) :
    Integrable f ∧ Plane.entry P D C g 0 0 0 active = RealForm.wick L * ∫ x, f x := by
  subst L
  have hu := unimodular rfl h hpiv
  let M := matrixAct Vec (chart rfl X R)
  let F := Plane.evalOn P (flavors P) D g 0 0 (0 : Line C → Vec) active (RealForm.plane 0)
  have hf : f = F ∘ M := by
    funext x
    rw [← he x]
    unfold Function.comp F Plane.evalOn raw
    congr 1
    funext i
    change rotate (realize x (R (X.symm i))) =
      Plane.point _ 0 (reading (coefficients C i) (matAct (chart rfl X R) x))
    rw [use_chart h]
    simp [Plane.point,rotate]
    funext j
    exact ofReal_zero
  rw [hf]
  constructor
  · have hi : Integrable F := Plane.integrable D g 0 0 hc (moments hp.ha hp.hb)
      (RealForm.allowed 0 hp C) active
    exact ((preserves hu).integrable_comp hi.aestronglyMeasurable).mpr hi
  · rw [RealForm.entry_eq hp hc hd (Plane.straight hp (Plane.zero_parts C))
      (by rw [Plane.zero_parts]; exact fun s => RealForm.allowed s hp C),Plane.zero_parts]
    exact congrArg (RealForm.wick (n C) * ·)
      (integral_comp_linearMap_of_abs_det_eq_one volume M (unit_action hu) F).symm

end
end QED.PowerCounting.Polarization
end
