/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.MirrorBase
public import QED.FourLoop.PowerCounting.PlaneLaw
public import QED.FourLoop.PowerCounting.SharpTwo
public import QED.FourLoop.SetTwo.UniformExchange
public import QED.FourLoop.PowerCounting.JointSoft
public import QED.ChainProof.SetCPauliSumReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Physical form factors for any conjugation-closed set of order-nine rows
-/

@[expose] public section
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

def relation (Y : Amplitude) (P : Params) (D : Ct) (p' p : Momentum) :=
  Approaches (Y P D p' p)

structure Law (Y : Amplitude) (P : Params) (D : Ct) : Prop where
  cov : CovFamily P.m (relation Y P D)
  mirror : IsMirrorRel P.m (relation Y P D)
  fixed : ∀ p' p, IsPairQ P.m p' p → ∀ V, relation Y P D p' p V →
    ∀ μ, QED.GradedProof.SE2Real.sharp (V μ) = V μ

theorem unique {V W : OrderNine.Vertex} {f : ℝ → OrderNine.Vertex} (hv : Approaches f V)
    (hw : Approaches f W) : V = W :=
  funext fun μ => Matrix.ext fun i j => tendsto_nhds_unique (hv μ i j) (hw μ i j)

theorem Law.factors (h : Law Y P D) (hp : Regulated P) (hs : IsPairQ P.m p' p)
    {V} (hv : relation Y P D p' p V) :
    ∃! F, IsFormFactorPair P.e P.m p' p V F :=
  existsUnique_isFormFactorPair_of_mirror hp.he hp.hm.ne' hs.1 hs.2.1
    hs.2.2.2.2 (h.cov.isLittleGroupCovariant hs hv)
    (h.cov.isMirrorSymmetric_of_mirrorRel h.mirror hs hv)

theorem law (hp : Regulated P) (hd : OrderNine.lower P D) (sel : Selection)
    (hc : ∀ {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      sel C g → sel (ccC C) g)
    (hi : ∀ {N} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      sel C g → IsOnePI C) : Law (selected sel) P D := by
  have vr {p' p} (hs : IsPairQ P.m p' p) := Network.spacelike hp hs.1 hs.2.1 hs.2.2.2.2.le
  have ev {p' p} (hs : IsPairQ P.m p' p) :
      relation (selected sel) P D p' p (vertex0 P D sel 9 p' p) :=
    Network.family hp hd sel le_rfl (fun C g _ h => hi C g h) (vr hs)
  refine ⟨⟨hp.hm,fun _ _ hs => ⟨_,ev hs⟩,fun _ _ _ _ _ h k => unique h k,?_⟩,?_,?_⟩
  · intro M S T hM p' p hs ho hi' V W hv hw μ
    rw [unique hv (ev hs),unique hw (ev (Joint.lift_pair hM hs ho hi'))]
    exact Plane.selected hp hd sel le_rfl (fun C g _ h => hi C g h) hM (vr hs) μ
  · intro p' p _ V W hv hw μ
    refine chargeConj_lim_eq_of_eventually
      (X:=fun ε => selected sel P D p' p ε μ) (Y:=fun ε => selected sel P D p p' ε μ)
      (hv μ) (hw μ) (.of_forall fun ε => ?_)
    exact GradedMirror.chargeConj_familyVertex {P with ε} (OrderNine.flavors P) D sel hc hi 9 p' p μ
  · intro p' p hs V hv μ
    rw [unique hv (ev hs)]
    exact RealForm.vertex_fixed hp hd sel le_rfl (fun C g _ h => hi C g h) (vr hs) μ
end
end QED.OrderNine.Campaign.Soft
end
