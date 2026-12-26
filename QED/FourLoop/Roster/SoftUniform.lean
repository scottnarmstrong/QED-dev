/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftPhysical

/-!
# On-shell evaluation under arbitrary flavor-uniform changes through level one

The prescription limit, covariance, reflection and reality arguments only use
agreement of the first two orders across flavors. This weaker premise is useful
when testing a genuine subtraction in an auxiliary scheme.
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

theorem family_uniform (hp : Regulated P) (hd : QED.PowerCounting.Uniform (OrderNine.flavors P) D 2)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (hs : VertexRegion P p' p) :
    IsFamilyVertexLimit P (OrderNine.flavors P) D Sel K p' p (vertex0 P D Sel K p' p) := by
  intro μ i j
  unfold familyVertex vertex0
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (selected_pass Sel ?_)
  intro N κ C g hg hc
  have h := hh C g hg hc
  exact (chosen_passage _ _ _ hp (.of_one h (by decide))
    (sufficient _ D hd h (.inl ⟨by decide,by omega⟩)) (hs.clear hp h)).limit
end
end QED.PowerCounting.Network

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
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
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi q : Fin 1 → Vec}
open Network

theorem selected_uniform (hp : Regulated P) (hd : QED.PowerCounting.Uniform (OrderNine.flavors P) D 2) (Sel : Selector)
    {K : ℕ} (hk : K ≤ 9)
    (hs : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (h : IsSpinLift M S T) (hr : VertexRegion P p' p) (μ : Idx) :
    S * vertex0 P D Sel K (M *ᵥ p') (M *ᵥ p) μ * T =
      vecAct M (vertex0 P D Sel K p' p) μ := by
  refine sandwich Sel h (chosen_sum Sel ?_) μ
  intro N κ C g hg hc
  have hi := hs C g hg hc
  exact contraction hp hi (sufficient _ D hd hi (.inl ⟨by decide,by omega⟩)) h hr
end
end QED.PowerCounting.Plane

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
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
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.GradedProof.SE2Real
open scoped ComplexConjugate
open Source (spinPair lightPair spin_action light_action self_admits light_admits)
variable {k : ℕ}

theorem vertex_fixed_uniform (hp : Regulated P) (hd : QED.PowerCounting.Uniform (OrderNine.flavors P) D 2)
    (Sel : Plane.Selector) {k : ℕ} (hk : k ≤ 9)
    (hs : ∀ {N : ℕ} {κ : Fin N → VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = k → Sel C g → IsOnePI C)
    (hr : Network.VertexRegion P p' p) (μ : Idx) :
    sharp (vertex0 P D Sel k p' p μ) = vertex0 P D Sel k p' p μ := by
  have hx : Fixed (chosenEntries P D Sel k
      (fun _ => p') (fun _ => p) (fun _ => p'-p)) := by
    apply selected
    intro N κ C g hg hc
    have hi := hs C g hg hc
    exact conjugate hp (.of_one hi (by decide)) (sufficient _ D hd hi (.inl ⟨by decide,by omega⟩))
      (vertex_admits hp hi hr)
  refine Matrix.ext fun i j => ?_
  have he := hx (embed (i,j,μ))
  unfold transform mirror at he
  rw [← embed.sum_comp] at he
  simp only [Fintype.sum_prod_type,embed_action] at he
  exact (vertex_sum (vertex0 P D Sel k p' p) μ i j).symm.trans he
end
end QED.PowerCounting.RealForm

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.Conj QED.TwoLoop.Relabel QED.GradedProof.VP2
namespace QED.OrderNine.Campaign.Soft
noncomputable section
open Ledger
variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D : Ct} {p' p : Momentum}
open QED.PowerCounting QED.ChainProof.SetEFixed QED.Dirac QED.Graded
open QED.ChainProof.SetCMainB QED.ChainProof.SetCPauli QED.OneLoop
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.LimitCovariance
open Matrix QED.ChainProof.RepsIntBB
variable {Y : Amplitude} {Z : ℂ}

theorem law_uniform (hp : Regulated P) (hd : QED.PowerCounting.Uniform (OrderNine.flavors P) D 2) (sel : Selection)
    (hc : ∀ {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      sel C g → sel (ccC C) g)
    (hi : ∀ {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      sel C g → IsOnePI C) : Law (selected sel) P D := by
  have vr {p' p} (hs : IsPairQ P.m p' p) := Network.spacelike hp hs.1 hs.2.1 hs.2.2.2.2.le
  have ev {p' p} (hs : IsPairQ P.m p' p) :
      relation (selected sel) P D p' p (vertex0 P D sel 9 p' p) :=
    Network.family_uniform hp hd sel le_rfl (fun C g _ h => hi C g h) (vr hs)
  refine ⟨⟨hp.hm,fun _ _ hs => ⟨_,ev hs⟩,fun _ _ _ _ _ h k => unique h k,?_⟩,?_,?_⟩
  · intro M S T hM p' p hs ho hi' V W hv hw μ
    rw [unique hv (ev hs),unique hw (ev (Joint.lift_pair hM hs ho hi'))]
    exact Plane.selected_uniform hp hd sel le_rfl (fun C g _ h => hi C g h) hM (vr hs) μ
  · intro p' p _ V W hv hw μ
    refine chargeConj_lim_eq_of_eventually
      (X:=fun ε => selected sel P D p' p ε μ) (Y:=fun ε => selected sel P D p p' ε μ)
      (hv μ) (hw μ) (.of_forall fun ε => ?_)
    exact GradedMirror.chargeConj_familyVertex {P with ε} (OrderNine.flavors P) D sel hc hi 9 p' p μ
  · intro p' p hs V hv μ
    rw [unique hv (ev hs)]
    exact RealForm.vertex_fixed_uniform hp hd sel le_rfl (fun C g _ h => hi C g h) (vr hs) μ
end
end QED.OrderNine.Campaign.Soft

end
