/-
Released under Apache 2.0.
Portions adapted from QED/Frozen/Graded/ContractionValue.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.BendWeight
public import QED.FourLoop.PowerCounting.FlowPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A contour formula for the prescribed contraction, with the prescription removed
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)}

variable [Fintype F] [DecidableEq F]

def deformed (C : Contraction nf na κ) (θ : Shift (n C)) : Family (n C) := fun ε x =>
  (((2 * Real.pi) ^ (4 * n C) : ℝ) : ℂ)⁻¹ *
    ∑ s, ∑ t, ∑ l, boundary P Φ D g s t l pi q a b μ C *
      complexTerm P Φ D g s t l (along po pi q C θ x) ε

theorem full_passage (hc : External C) (hd : Shared Φ D g C) (hv : PV Φ.mass Φ.coeff)
    (ht : Clear P Φ po pi q C θ) :
    Passage (L:=n C)
      (fun ε => OrderNine.VertexReduction.density {P with ε} Φ D C g po pi q a b μ)
      (deformed P Φ D g po pi q a b μ C θ) := by
  have hh := Passage.sum (L:=n C) Finset.univ _ _ fun s _ =>
    Passage.sum Finset.univ _ _ fun t _ => Passage.sum Finset.univ _ _ fun l _ =>
      Passage.scale (boundary P Φ D g s t l pi q a b μ C)
        (index_passage P Φ D g s t l po pi q hc hv ht)
  apply Passage.scale
  exact hh.congr (fun ε hε x => combine {P with ε} Φ D g pi q _ a b μ hd hε.ne')
    (fun _ _ _ => rfl)

def response (C : Contraction nf na κ) (θ : Shift (n C)) :=
  integralAtZero (deformed P Φ D g po pi q a b μ C θ)

theorem prescription (hc : External C) (hd : Shared Φ D g C) (hv : PV Φ.mass Φ.coeff)
    (ht : Clear P Φ po pi q C θ) :
    Integrable (deformed P Φ D g po pi q a b μ C θ 0) ∧
    Tendsto (fun ε => Graded.contractionValue {P with ε} Φ D C g po pi q a b μ)
      (𝓝[>] 0) (𝓝 (response P Φ D g po pi q a b μ C θ)) := by
  have h := full_passage P Φ D g po pi q a b μ hc hd hv ht
  exact ⟨h.integrable le_rfl,h.limit⟩

theorem independent (hc : External C) (hd : Shared Φ D g C) (hv : PV Φ.mass Φ.coeff)
    {θ' : Shift (n C)} (ht : Clear P Φ po pi q C θ) (ht' : Clear P Φ po pi q C θ') :
    response P Φ D g po pi q a b μ C θ = response P Φ D g po pi q a b μ C θ' :=
  tendsto_nhds_unique (prescription P Φ D g po pi q a b μ hc hd hv ht).2
    (prescription P Φ D g po pi q a b μ hc hd hv ht').2

end
end QED.PowerCounting
end
