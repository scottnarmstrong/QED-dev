/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DetourShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Strict energy bounds give a common prescription limit in the new coordinates
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Detour
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.Graded QED.OrderNine QED.ChainProof.SetANest QED.PowerCounting.Frame
variable {L N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {P : Params} {D : Ct} {g : Grading κ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

variable {M : ZMat L} {b : Times L} {r : Loops L}

theorem shift_volume (h : IsUnit M.det) (r : Loops L) {F : Loops L → ℂ} (hf : Integrable F) :
    Integrable (F ∘ change M r) ∧ (∫ x, F (change M r x)) = ∫ x, F x := by
  let s : Loops L := fun i => normal (r i)
  have hs := hf.comp_add_right s
  refine ⟨((Polarization.preserves h).integrable_comp hs.aestronglyMeasurable).mpr hs,?_⟩
  exact (integral_comp_linearMap_of_abs_det_eq_one volume _ (Polarization.unit_action h)
    (fun x => F (x + s))).trans (integral_add_right_eq_self F s)

def Room (P : Params) (k : Line C → Vec) :=
  ∀ i, |k i 0| < threshold P i

theorem room {v : Loops (n C)} (hp : Regulated P)
    (hs : Room P (lineMomentum₂ C po pi q v)) :
    Clear P (flavors P) po pi q C (fun _ => times v) := by
  refine ⟨continuous_const, fun i => ?_⟩
  let a := coefficients C i
  let w := extPart C po pi q i
  let d := lineMomentum₂ C po pi q v i 0
  have h₁ : d^2 < (1-sq3 0) * threshold P i ^ 2 := by
    have h := pow_lt_pow_left₀ (hs i) (abs_nonneg _) (show 2 ≠ 0 by decide)
    simpa [sq3,sq_abs,d] using h
  have h₂ (z : Spaces (n C)) :
      PowerCounting.offset a w (fun _ => times v) z =
        project 0 (reading a z + Fin.tail w) + d := by
    simp [PowerCounting.offset,project,d,momentum_eq,reading,momentum,Finset.sum_apply,times,a,w]
  obtain ⟨δ,hδ⟩ := give_gap (threshold_pos hp i) h₁ h₂
  exact ⟨_,_,hδ,fun _ hm => threshold_le hp hm⟩

def tested (P : Params) (D : Ct) (g : Grading κ) (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (e : Pins nf na) (C : Contraction nf na κ) (M : ZMat (n C)) (r : Loops (n C))
    (b : Times (n C)) (x : Loops (n C)) : ℝ → ℂ :=
  fun t => routedIntegrand {P with ε := 1 * prescriptionAt t} (flavors P) D C g (n C)
    pi q (lineMomentum₂ C po pi q (matrixAct Vec M (path b x t) + r)) e.1 e.2.1 e.2.2

theorem evaluation (e : Pins nf na) {M : ZMat (n C)} {b : Times (n C)} {r : Loops (n C)}
    (hs : Shared (flavors P) D g C)
    (ht : Clear P (flavors P) po pi q C (fun _ => head M r b)) (x : Loops (n C)) :
    Continues (tested P D g po pi q e C M r b x)
      (deformed P (flavors P) D g po pi q e.1 e.2.1 e.2.2 C (fun _ => head M r b)
        0 (change M r x)) := by
  have h := axis_amplitude P (flavors P) D g pi q _ one_ne_zero hs
    (safe_along _ _ _ _ ht (change M r x)) e
  simp only [sliced_along] at h
  exact (Continues.const _).mul h
end
end QED.PowerCounting.Detour
end
