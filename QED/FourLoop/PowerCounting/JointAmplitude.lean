/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All external variations in a single dominated contour
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

variable {r : ℕ}

open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)}


theorem disk_piece (hc : External C) (ha : Permitted α β C)
    (ht : Clear P Φ (po 0) (pi 0) (q 0) C θ) {A : Labels (FermionLine C) F}
    (h : paid (massCount α β) A) (c : ℂ) (hu : ExternalChart po pi q) :
    LocalLift (fun t x =>
      c * (reduced P Φ D g α β lor (along (po t) (pi t) (q t) C θ x) 0 *
        listed A (kernels Φ 0 (fun f => along (po t) (pi t) (q t) C θ x (.inl f))))) := by
  obtain ⟨_,h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i)^2 ≤ M^2 :=
    hm i M (allowed P Φ A i M hM)
  have hh := on_product (N:=lifted (C:=C) P Φ D g α β lor)
    (q:=fun t => extPart C (po t) (pi t) (q t)) ht.cont hl hg
    (proper P α β ha (paid_map Φ h)) h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c (fun i => hu.line i)
  exact hh.congr fun t x => by rw [reduced_piece]; rfl

variable [Fintype F]

theorem disk_term (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (ht : Clear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalChart po pi q) :
    LocalLift (fun t x => complexTerm P Φ D g α β lor (along (po t) (pi t) (q t) C θ x) 0) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed Φ hv (massCount (C:=C) α β) (parity α β)
    have hh := LocalLift.sum (L:=n C) Finset.univ _ fun j _ =>
      disk_piece P Φ D g α β lor hc ha ht (W.pass j) (W.weight j) hu
    apply hh.near
    filter_upwards [open_chart ht hu] with t hx
    intro x
    rw [complexTerm,ite_eq_left ha,W.value _ (hx.valid x le_rfl),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · exact LocalLift.zero.congr fun t x => by rw [complexTerm,ite_eq_right ha]

theorem disk_density (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (ht : Clear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalChart po pi q) :
    LocalLift (fun t x => deformed P Φ D g (po t) (pi t) (q t) a b μ C θ 0 x) := by
  unfold deformed
  refine LocalLift.scale _ (LocalLift.sum Finset.univ _ fun s _ =>
    LocalLift.sum Finset.univ _ fun r _ => LocalLift.sum Finset.univ _ fun l _ => ?_)
  exact LocalLift.mul (boundary_lift P Φ D g s r l a b μ C hu)
    (disk_term P Φ D g s r l hc hv ht hu)

end
end QED.PowerCounting.Joint
end
