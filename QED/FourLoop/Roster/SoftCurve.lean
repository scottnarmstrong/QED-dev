/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From a local even quotient to the on-shell Pauli limit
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
open QED.ChainPilot.Marked.Coil.Panel.Ports

def value (Y : Amplitude) (P : Params) (D : Ct) (p' p : Momentum) : OrderNine.Vertex := by
  classical
  exact if h : ∃ V, relation Y P D p' p V then h.choose else 0

theorem value_eq {V} (h : relation Y P D p' p V) : value Y P D p' p = V := by
  have e : ∃ V, relation Y P D p' p V := ⟨_,h⟩
  rw [value,dite_eq_left e]
  exact unique e.choose_spec h

theorem Law.has (h : Law Y P D) (hs : IsPairQ P.m p' p) :
    relation Y P D p' p (value Y P D p' p) := by
  obtain ⟨V,hv⟩ := h.cov.exists' _ _ hs
  rw [value_eq hv]
  exact hv

def along (Y : Amplitude) (P : Params) (D : Ct) (u : ℝ) :=
  pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
    (value Y P D (curveMomentum P.m u) (restMomentum P.m))

theorem Law.reflect (H : Law Y P D) (u : ℝ) (hu : u ∈ Set.Ioo (-1:ℝ) 1) :
    along Y P D (-u) = along Y P D u := by
  by_cases hu0 : u = 0
  · rw [hu0,neg_zero]
  have hm := H.cov.pos
  have h := QED.TwoLoop.ReflCovariance.isSpinLift_reflect (K := axisOne)
    (by rw [dot_axisOne]; exact one_ne_zero)
  have hs := isPairQ_curve hm hu hu0
  have ho : 0 < (reflectMatrix axisOne *ᵥ curveMomentum P.m u) 0 := by
    rw [reflectMatrix_curveMomentum]
    exact curveMomentum_pos hm (neg_mem_Ioo_one hu)
  have hi : 0 < (reflectMatrix axisOne *ᵥ restMomentum P.m) 0 := by
    rw [reflectMatrix_restMomentum]
    exact restMomentum_pos hm
  have hcov := H.cov.cov _ _ _ h _ _ hs ho hi _ _ (H.has hs) (H.has (Joint.lift_pair h hs ho hi))
  have e := pauliNum_map h P.m (curveMomentum P.m u) (restMomentum P.m) hcov
  rw [reflectMatrix_curveMomentum,reflectMatrix_restMomentum] at e
  exact e

def projected (Y : Amplitude) (P : Params) (D : Ct) :=
  CovFamily.pauliAtCanonical (relation Y P D) P.e P.m

theorem Law.projection (H : Law Y P D) (h : PiecePauli P.m (value Y P D) Z) :
    Tendsto (projected Y P D) (𝓝[>] 0) (𝓝 (Z / Unity.divisor P)) := by
  have hl := SetCUnit.tendsto_formFactorProj₂_of H.cov.pos P.e
    (fun p' => value Y P D p' (restMomentum P.m))
    (tendsto_div_of_evenQuot H.reflect h)
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Q (hQ : 0 < Q)
  rw [value_eq (H.cov.lim_canonicalLimit hQ)]
  rfl
end
end QED.OrderNine.Campaign.Soft
end
